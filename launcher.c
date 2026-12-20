/* rgos-launcher: the RG OS frontend. Draws four rounded square buttons (Games, Settings,
 * Restart, Power off) on the framebuffer, is driven by a serial gamepad, starts RetroArch and
 * shows the in-game menu. It is started (and restarted) by /init, which also owns the watchdog,
 * the mounts and the first-boot SD card job. Restart / Power off are requested by exiting with
 * RGOS_EXIT_REBOOT / RGOS_EXIT_POWEROFF (see rgos.h). */
#include <ctype.h>
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <math.h>
#include <fcntl.h>
#include <linux/fb.h>
#include <linux/input.h>
#include <linux/uinput.h>
#include <strings.h>
#include <linux/kd.h>
#include <linux/watchdog.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <net/if.h>
#include <sys/klog.h>
#include <sys/syscall.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#include "rgos.h"
#include "device.h"

/* ------------------------------------------------------------------------
 * Input configuration
 *
 * Device input paths are intentionally profile-specific:
 * - TrimUI Smart Pro (A133): UART MCU frames, using the known ttyS ports and GPIO setup.
 * - TrimUI Smart Pro S (A523): evdev gamepad is preferred; the legacy ttyAS MCU parser is
 *   available only when explicitly enabled with rgos.padl=ttyAS7 and rgos.padr=ttyAS5 overrides.
 * - RG35XX H, RG34XX-SP: Linux evdev gamepad (the SP also closes/opens its lid through an EV_SW SW_LID switch).
 *
 * The optional UART frame format is 8 bytes, 8N1:
 *      FF  ??  BTN  xH xL  yH yL  FE
 * The Smart Pro's left MCU (ttyS4) and right MCU (ttyS3) button maps are retained below.
 *
 * GPIOs are only driven when the active device profile explicitly lists them. The Smart Pro S
 * profile deliberately has no default GPIO list because the earlier PK15 assignment was not
 * confirmed on hardware. A baud fallback is used only on profiles that define one.
 *
 * CON_DEV is the debug UART console: type on any serial terminal:
 *            a/d or arrows = left/right, Enter or Space = A (select),
 *            b, q or Backspace = B (back).
 * ------------------------------------------------------------------------ */
#define CON_DEV  "/dev/ttyS0"
#define CON_DEV2 "/dev/ttyAS0"      /* Allwinner BSP naming */
/* pad MCU ports and baud rate: device.h defaults, overridable from the kernel command line */
static char pad_dev[2][24] = {"/dev/" DEV_PADL, "/dev/" DEV_PADR};   /* [0] left MCU, [1] right MCU */
static speed_t pad_baud = DEV_PAD_BAUD, pad_baud_alt = DEV_PAD_BAUD_ALT;
#define MAX_PWR 8
static int pwr_num[MAX_PWR], pwr_val[MAX_PWR], npwr;     /* GPIOs set before the pad UARTs open; val < 0 = input */
#define PAD_START 0xFF         /* first byte of every frame */
#define PAD_END   0xFE         /* last byte of every frame */
#define PAD_LEN   8            /* bytes per frame, start and end bytes included */
#define PAD_BTN   2            /* index of the button byte inside a frame */

enum { K_NONE, K_LEFT, K_RIGHT, K_UP, K_DOWN, K_A, K_B, K_FAV };   /* K_FAV = X: favorite / unfavorite */

static const struct { int bit; int key; } PADL_MAP[] = {
    {2, K_UP}, {3, K_LEFT}, {4, K_RIGHT}, {5, K_DOWN},
};
static const struct { int bit; int key; } PADR_MAP[] = {
    {4, K_A}, {7, K_A}, {5, K_B},          /* A, START = select; B = back */
    {2, K_FAV},                            /* X = add / remove favorite */
};
#define MAP_N(m) ((int)(sizeof(m) / sizeof((m)[0])))

/* User-calibrated physical controls, ordered like PADBTN below.  H700 stores evdev key
 * codes; the original Smart Pro stores (UART side, bit).  Defaults preserve known layouts. */
static int evmap[14] = {BTN_SOUTH, BTN_EAST, BTN_NORTH, BTN_WEST, BTN_TL, BTN_TR,
                        BTN_TL2, BTN_TR2, BTN_SELECT, BTN_START,
                        BTN_DPAD_UP, BTN_DPAD_DOWN, BTN_DPAD_LEFT, BTN_DPAD_RIGHT};
static int ev_menu_key = BTN_MODE;                  /* evdev code of the MENU button (first-boot mapper step; BTN_MODE until set) */
static int ev_axis_map[4] = {ABS_X, ABS_Y, ABS_RX, ABS_RY};
static int ev_axis_sign[4] = {1, 1, 1, 1};
static int uart_role_map[14] = {3,3,3,3,2,3,2,3,3,3,2,2,2,2};
static int uart_bit_map[14] = {5,4,2,3,0,0,1,1,6,7,2,5,3,4};
/* Smart Pro MCU stick sources: logical LX, LY, RX, RY -> UART role, frame axis, polarity. */
static int uart_axis_role[4] = {2, 2, 3, 3};
static int uart_axis_index[4] = {0, 1, 0, 1};
static int uart_axis_sign[4] = {1, 1, 1, 1};
static int mapper_done, mapper_active, mapper_step;
static int mapper_gave_up;                          /* wizard timed out with no input at all: do not retry this session */
static long mapper_step_ms;                         /* when the wizard last made progress (timeout base) */
#define MAPPER_IDLE_MS 45000                        /* no wizard progress for this long: stop waiting, never hang the boot */
static int mapper_uart_wait_neutral; /* block UART capture until both pad MCUs are released */
/* Do not accept the next wizard item until the control just captured is released.
 * Several kernels emit duplicate/late events (or multiple events in one read batch),
 * which otherwise make one press advance more than one step. */
#if defined(RGOS_EVDEV_PAD)
static int mapper_wait_release, mapper_wait_dev, mapper_wait_type, mapper_wait_code;
#endif
static char mapper_text[128];
/* Step order: 14 buttons, then (evdev targets only) the MENU button, then the stick axes. */
static const char *const mapper_labels[19] = {"B button","A button","X button","Y button",
    "L1 shoulder","R1 shoulder","L2 trigger","R2 trigger","Select","Start",
    "D-pad Up","D-pad Down","D-pad Left","D-pad Right",
    "MENU button (B = skip)",
    "Move LEFT stick LEFT","Move LEFT stick UP","Move RIGHT stick LEFT","Move RIGHT stick UP"};
#if !defined(RGOS_EVDEV_PAD)
static const char *const uart_mapper_labels[18] = {"B button","A button","X button","Y button",
    "L1 shoulder","R1 shoulder","L2 trigger","R2 trigger","Select","Start",
    "D-pad Up","D-pad Down","D-pad Left","D-pad Right",
    "Move LEFT stick LEFT","Move LEFT stick UP","Move RIGHT stick LEFT","Move RIGHT stick UP"};
#endif
#if defined(RGOS_EVDEV_PAD)
#define MAPPER_MENU_STEP 14
#define MAPPER_AXIS0 15                             /* first stick step */
#if DEV_HAS_STICKS
#define MAPPER_STEPS 19
#else
#define MAPPER_STEPS 15
#endif
#else
#if DEV_HAS_STICKS
#define MAPPER_AXIS0 14
#define MAPPER_STEPS 18
#else
#define MAPPER_AXIS0 14
#define MAPPER_STEPS 14
#endif
#endif
static void input_mapper_start(void);
static void mapper_capture_uart(int role, unsigned char edge);
#if !defined(RGOS_EVDEV_PAD) && DEV_HAS_STICKS
struct port;
static void mapper_capture_uart_axis(struct port *p);
#endif

/* ---- key queue + parsers (no hardware access, testable on the host) ---- */
static int kq[64], kq_r, kq_w;

static void kpush(int k)
{
    if (k == K_NONE || ((kq_w + 1) & 63) == kq_r) return;
    kq[kq_w] = k;
    kq_w = (kq_w + 1) & 63;
}

static int kpop(void)
{
    if (kq_r == kq_w) return K_NONE;
    int k = kq[kq_r];
    kq_r = (kq_r + 1) & 63;
    return k;
}

/* Hold-to-scroll: the input sources only report press edges, so a held direction is tracked here and
 * re-pushed on a timer (the menus then scroll like a held key on a keyboard). Only the most recently
 * pressed direction repeats; releasing it stops the repeat. Repeats are only queued when the queue is
 * empty, so a slow redraw can never build up a backlog of moves. */
#define KREP_DELAY_MS 400                      /* hold this long before it starts scrolling */
#define KREP_RATE_MS  80                       /* then one move per interval */
static long now_ms(void);
static int khold_key;                          /* direction currently held (K_LEFT..K_DOWN), or 0 */
static long khold_next;                        /* when the next repeat is due */

static int kis_dir(int k) { return k == K_LEFT || k == K_RIGHT || k == K_UP || k == K_DOWN; }

static void khold(int k, int down)
{
    if (!kis_dir(k)) return;
    if (down) { khold_key = k; khold_next = now_ms() + KREP_DELAY_MS; }
    else if (khold_key == k) khold_key = 0;
}

static void khold_clear(void) { khold_key = 0; }

static void krepeat_tick(void)
{
    if (!khold_key) return;
    long t = now_ms();
    if (t < khold_next) return;
    if (kq_r == kq_w) kpush(khold_key);
    khold_next = t + KREP_RATE_MS;
}

static int con_state;                        /* 0 idle, 1 got ESC, 2 got ESC [ */

static void console_feed(unsigned char c)
{
    if (con_state == 1) { con_state = (c == '[' || c == 'O') ? 2 : 0; return; }
    if (con_state == 2) {
        con_state = 0;
        kpush(c == 'A' ? K_UP : c == 'B' ? K_DOWN : c == 'C' ? K_RIGHT : c == 'D' ? K_LEFT : K_NONE);
        return;
    }
    switch (c) {
    case 0x1b: con_state = 1; break;
    case 'a': case 'A': case 'h': kpush(K_LEFT); break;
    case 'd': case 'D': case 'l': kpush(K_RIGHT); break;
    case 'w': case 'W': case 'k': kpush(K_UP); break;
    case 's': case 'S': case 'j': kpush(K_DOWN); break;
    case '\r': case '\n': case ' ': case 'e': kpush(K_A); break;
    case 'b': case 'q': case 0x7f: case 0x08: kpush(K_B); break;
    case 'f': case 'x': kpush(K_FAV); break;
    }
}

/* ---- analog sticks ----
 * Each pad MCU frame carries one stick (the left MCU the left stick, the right MCU the right stick) in
 * bytes 3..6 (xH xL yH yL). The value format and range are not documented for either device, so they are
 * learned: the first STICK_CAL frames after boot are averaged as the centre (do not touch the sticks while
 * the splash is shown), the half range starts at the centre value and grows with the largest deflection
 * seen, and the result is scaled to -32767..32767 with a 12.5 % dead zone. If the guess about the byte
 * layout is wrong, rgos.stick= picks another one; rgos.stickinv= flips axes (see config_load). */
enum { SF_BE16, SF_LE16, SF_HI8, SF_LO8, SF_OFF };       /* be16: x = b3<<8|b4, y = b5<<8|b6 (default) */
static int stick_fmt = SF_BE16;
static unsigned stick_inv = DEV_STICK_INV;               /* bit 0 LX, 1 LY, 2 RX, 3 RY inverted (device.h default) */
static int clock12;                                      /* Settings > General: 12 hour clock (1) or 24 hour (0) */
static int flip_x, flip_y;                               /* Settings > Controller: flip X / Y of both sticks (on top of stick_inv) */
static int theme;                                        /* Settings > Customizability: colour scheme index into THEMES[] (0 = Midnight, the default) */
/* Settings > Customizability > Joystick LEDs (Smart Pro): solid colour of the stick LED rings, written as RRGGBB */
static const struct { const char *name, *hex; } LEDS[] = {
    {"White", "FFFFFF"}, {"Red", "FF0000"}, {"Orange", "FF8000"}, {"Yellow", "FFFF00"}, {"Green", "00FF00"},
    {"Cyan", "00FFFF"}, {"Blue", "0000FF"}, {"Purple", "8000FF"}, {"Pink", "FF40A0"}, {"Off", "000000"},
};
#define NLEDS ((int)(sizeof LEDS / sizeof LEDS[0]))
static int led_color;                                    /* index into LEDS[], 0 = White (the default, not stored) */
static int led_split, led_color_r;                       /* split: led_color drives the left ring, led_color_r the right */
static int led_follow;                                   /* the rings follow the colours on screen */
static int led_shown[2] = {-1, -1};                      /* follow mode: RRGGBB now on the left / right ring, -1 = none */
static int led_dirty;                                    /* a colour was loaded or changed: the main loop writes it to the LEDs */
__attribute__((unused)) static const char *led_dir = "/sys/class/led_anim";      /* TrimUI LED animation driver; test hook */
static int bright;                                       /* Settings > General: screen brightness in percent (10..100), 0 = never set: leave the panel alone */
#define BRIGHT_STEP 10
static const char *bl_dir = "/sys/class/backlight";      /* test hook */

/* Backlight backends:
 *  1. /sys/class/backlight/<x>/{brightness,max_brightness} when the kernel provides one;
 *  2. the Allwinner display driver (/dev/disp, DISP_LCD_{SET,GET}_BRIGHTNESS, 0..255), which is what the
 *     TrimUI kernels use: they register no backlight class at all (see "/sys/class/backlight" in boot.log). */
#define DISP_LCD_SET_BRIGHTNESS 0x102
#define DISP_LCD_GET_BRIGHTNESS 0x103
#define DISP_MAX 255
static const char *disp_dev = "/dev/disp";               /* test hook */
static int disp_fd = -2;                                 /* -2 = not probed yet, -1 = unusable */

static int disp_get(void)                                /* current raw level 0..255, -1 on error */
{
    unsigned long a[4] = {0, 0, 0, 0};
    if (disp_fd < 0) return -1;
    int r = ioctl(disp_fd, DISP_LCD_GET_BRIGHTNESS, a);
    return r < 0 || r > DISP_MAX ? -1 : r;
}

static int disp_set(int v)
{
    unsigned long a[4] = {0, (unsigned long)v, 0, 0};
    if (disp_fd < 0) return -1;
    return ioctl(disp_fd, DISP_LCD_SET_BRIGHTNESS, a) < 0 ? -1 : 0;
}

static int disp_ok(void)                                 /* 1 when /dev/disp answers a brightness query */
{
    if (disp_fd == -2) {
        disp_fd = open(disp_dev, O_RDWR | O_CLOEXEC);
        if (disp_fd >= 0 && disp_get() < 0) { close(disp_fd); disp_fd = -1; }
    }
    return disp_fd >= 0;
}

/* The first backlight that reports max_brightness. Returns its max (>0) and fills `path` with its brightness file,
 * 0 if none. With no sysfs backlight but a working /dev/disp it returns DISP_MAX and an empty `path`. */
static int bl_find(char *path, size_t n)
{
    if (n) path[0] = 0;
    DIR *d = opendir(bl_dir);
    int max = 0;
    if (d) {
        struct dirent *e;
        while (!max && (e = readdir(d))) {
            if (e->d_name[0] == '.') continue;
            char p[320], b[32];
            snprintf(p, sizeof p, "%s/%s/max_brightness", bl_dir, e->d_name);
            int fd = open(p, O_RDONLY);
            if (fd < 0) continue;
            ssize_t r = read(fd, b, sizeof b - 1);
            close(fd);
            if (r <= 0) continue;
            b[r] = 0;
            max = atoi(b);
            if (max > 0) snprintf(path, n, "%s/%s/brightness", bl_dir, e->d_name);
        }
        closedir(d);
    }
    if (max > 0) return max;
    return disp_ok() ? DISP_MAX : 0;
}

static int bl_get_raw(const char *path)                  /* current raw level, -1 if unknown */
{
    if (!path[0]) return disp_get();
    char b[32];
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    ssize_t r = read(fd, b, sizeof b - 1);
    close(fd);
    if (r <= 0) return -1;
    b[r] = 0;
    return atoi(b);
}

static int bl_set_raw(const char *path, int v)           /* 0 = done, -1 = failed */
{
    if (!path[0]) return disp_set(v);
    char s[16];
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -1;
    int len = snprintf(s, sizeof s, "%d\n", v);
    int ok = write(fd, s, (size_t)len) == len;
    close(fd);
    return ok ? 0 : -1;
}

static int bl_apply(void)                                /* write `bright` to the panel; 0 = done, -1 = no backlight or write failed */
{
    char path[352];
    int max = bl_find(path, sizeof path);
    if (!max || bright < BRIGHT_STEP) return -1;
    int val = (int)((long)max * bright / 100);
    if (val < 1) val = 1;                                /* never switch the screen off from here */
    return bl_set_raw(path, val);
}


#define STICK_CAL 8
#define STICK_MAX 32767
struct axis { int n, c, half; long sum; };

static int axis_raw(const unsigned char *win, int fmt, int axis)
{
    const unsigned char *b = win + 3 + 2 * axis;
    switch (fmt) {
    case SF_BE16: return b[0] << 8 | b[1];
    case SF_LE16: return b[1] << 8 | b[0];
    case SF_HI8:  return b[0];
    case SF_LO8:  return b[1];
    }
    return 0;
}

static int axis_norm(struct axis *a, int v)
{
    if (a->n < STICK_CAL) {                              /* still measuring the resting position */
        a->sum += v; a->n++;
        a->c = (int)(a->sum / a->n);
        a->half = a->c >= 64 ? a->c : 127;
        return 0;
    }
    int d = v - a->c, m = d < 0 ? -d : d;
    if (m > a->half) a->half = m;                        /* the range grows with what the stick really does */
    int dz = a->half / 8;
    if (m <= dz) return 0;
    long o = (long)(m - dz) * STICK_MAX / (a->half - dz);
    if (o > STICK_MAX) o = STICK_MAX;
    return d < 0 ? -(int)o : (int)o;
}

/* menu navigation with a stick: one key press per push past 50 % (joydev convention: y < 0 is up) */
static void stick_nav(int nav[2], int x, int y)
{
    int d[2] = {x < -16384 ? -1 : x > 16384 ? 1 : 0, y < -16384 ? -1 : y > 16384 ? 1 : 0};
    for (int a = 0; a < 2; a++) {
        if (d[a] == nav[a]) continue;
        int was = a == 0 ? (nav[a] < 0 ? K_LEFT : K_RIGHT) : (nav[a] < 0 ? K_UP : K_DOWN);
        int now = a == 0 ? (d[a] < 0 ? K_LEFT : K_RIGHT) : (d[a] < 0 ? K_UP : K_DOWN);
        if (nav[a]) khold(was, 0);
        if (d[a]) { kpush(now); khold(now, 1); }
    }
    nav[0] = d[0]; nav[1] = d[1];
}

/* every serial port we managed to open, plus every input device */
#define MAX_PORT 16
#define MAX_EV 16
enum { R_MON, R_CON, R_PADL, R_PADR };      /* monitor only / ASCII console keys / left pad MCU / right pad MCU */
struct port {
    char name[16];
    int fd, role;
    unsigned long rx;
    unsigned char last[8];
    int nlast;
    unsigned char win[PAD_LEN];              /* sliding frame window (pad MCUs) */
    int nwin;
    unsigned char prev;                      /* previous button byte, for press edges */
    unsigned long frames;                    /* valid pad frames seen (pad MCUs) */
    unsigned long probe_rx;                  /* rx count when the baud rate was last (re)checked */
    int baud_alt;                            /* 1 = running at the fallback baud rate */
    struct axis ax[2];                       /* stick calibration (x, y) */
    int sx, sy, nav[2];                      /* stick position -32767..32767, menu-navigation state */
};
static struct port ports[MAX_PORT];
static int nports;
static char cfg_note[64];                  /* set when kernel command line overrides are active */
static char fb_note[80];                   /* display geometry, for the diagnostics screen */
static char fb_env[48];                    /* "WxH:STRIDE:ROT", handed to RetroArch as RGOS_FB */
static unsigned long ev_total __attribute__((unused));   /* evdev key presses seen */
static int ev_lastcode __attribute__((unused));
static volatile sig_atomic_t suspend_requested;
static long resume_quiet_until;                          /* now_ms() until which power/lid events are ignored (set on resume) */
static int ev_fd[MAX_EV];
static int ev_is_pad[MAX_EV];
static unsigned char ev_skip[MAX_EV];                    /* event node is the launcher's own uinput pad: never read it back */
static int uin_fd = -1;
static char ev_name[MAX_EV][40];
static unsigned long ev_cnt[MAX_EV];
static int ev_abs_min[MAX_EV][ABS_CNT], ev_abs_max[MAX_EV][ABS_CNT], ev_abs_center[MAX_EV][ABS_CNT], ev_abs_flat[MAX_EV][ABS_CNT], ev_abs_valid[MAX_EV][ABS_CNT];
#if defined(RGOS_EVDEV_PAD)
static unsigned char mapper_key_down[MAX_EV][KEY_MAX + 1];
#endif

#ifdef RGOS_SELFTEST
static void mapper_capture_uart(int role, unsigned char edge) { (void)role; (void)edge; }
#endif

/* Feed one byte from a pad MCU. A frame is any 8 consecutive bytes that start with
 * 0xFF and end with 0xFE; the window slides one byte at a time so we re-sync by
 * ourselves after noise or a start-up in the middle of a frame. Acts on press edges. */
static void pad_feed(struct port *p, unsigned char c)
{
    if (p->nwin == PAD_LEN) { memmove(p->win, p->win + 1, PAD_LEN - 1); p->win[PAD_LEN - 1] = c; }
    else p->win[p->nwin++] = c;
    if (p->nwin < PAD_LEN || p->win[0] != PAD_START || p->win[PAD_LEN - 1] != PAD_END) return;
    p->nwin = 0;                                     /* frame consumed */
    p->frames++;

    unsigned char now = p->win[PAD_BTN], edge = now & (unsigned char)~p->prev, rel = p->prev & (unsigned char)~now;
    p->prev = now;
    if (mapper_active) {
        if (mapper_uart_wait_neutral) {
            int held = 0;
            for (int i = 0; i < nports; i++)
                if ((ports[i].role == R_PADL || ports[i].role == R_PADR) &&
                    (ports[i].prev || abs(ports[i].sx) > 7000 || abs(ports[i].sy) > 7000)) held = 1;
            if (!held) mapper_uart_wait_neutral = 0;
        }
        if (!mapper_uart_wait_neutral) {
            mapper_capture_uart(p->role, edge);
            if (edge) mapper_uart_wait_neutral = 1;
        }
    } else {
        for (int i = 0; i < 14; i++) if (uart_role_map[i] == p->role && (edge & (1u << uart_bit_map[i]))) {
            if (i == 1 || i == 9) kpush(K_A); else if (i == 0) kpush(K_B); else if (i == 2) kpush(K_FAV);
            else if (i == 10) { kpush(K_UP); khold(K_UP, 1); } else if (i == 11) { kpush(K_DOWN); khold(K_DOWN, 1); }
            else if (i == 12) { kpush(K_LEFT); khold(K_LEFT, 1); } else if (i == 13) { kpush(K_RIGHT); khold(K_RIGHT, 1); }
        }
        for (int i = 10; i < 14; i++) if (uart_role_map[i] == p->role && (rel & (1u << uart_bit_map[i])))
            khold(i == 10 ? K_UP : i == 11 ? K_DOWN : i == 12 ? K_LEFT : K_RIGHT, 0);
    }
    if (mapper_active) khold_clear();
    if (stick_fmt != SF_OFF) {
        int x = axis_norm(&p->ax[0], axis_raw(p->win, stick_fmt, 0));
        int y = axis_norm(&p->ax[1], axis_raw(p->win, stick_fmt, 1));
        unsigned inv = p->role == R_PADL ? stick_inv & 3 : (stick_inv >> 2) & 3;
        if (inv & 1) x = -x;
        if (inv & 2) y = -y;
        if (flip_x) x = -x;
        if (flip_y) y = -y;
        p->sx = x; p->sy = y;
        stick_nav(p->nav, x, y);
#if !defined(RGOS_EVDEV_PAD) && DEV_HAS_STICKS
        if (mapper_active && mapper_step >= MAPPER_AXIS0) mapper_capture_uart_axis(p);
#endif
    }
}

/* ---- framebuffer ---- */
struct fbi {
    unsigned char *p;
    int w, h, bpp, stride;
    int ro, rl, go, gl, bo, bl;          /* colour channel offset / length */
};

typedef struct { int r, g, b; } rgb;
#define RGB(R, G, B) ((rgb){(R), (G), (B)})

static struct fbi *CV;
static int ROT, LW, LH;                  /* LW x LH = logical (rotated) size */
static int GX;                           /* horizontal offset of everything drawn (screen transitions) */
static int CXL = 0, CXR = 1 << 20;       /* only drawn text pixels CXL <= x < CXR (marquee), after the GX shift */
static int CL0 = 0, CL1 = 1 << 20;       /* only logical rows CL0 <= y < CL1 are drawn (scrolling lists) */

static uint32_t pack(int r, int g, int b)
{
    uint32_t c = ((uint32_t)(r >> (8 - CV->rl)) << CV->ro) |
                 ((uint32_t)(g >> (8 - CV->gl)) << CV->go) |
                 ((uint32_t)(b >> (8 - CV->bl)) << CV->bo);
    if (CV->bpp == 32) {      /* alpha/padding bits fully on: the display engine treats alpha 0 as transparent */
        uint32_t m = (((1u << CV->rl) - 1) << CV->ro) | (((1u << CV->gl) - 1) << CV->go) |
                     (((1u << CV->bl) - 1) << CV->bo);
        c |= ~m;
    }
    return c;
}

static void put(int px, int py, uint32_t c)
{
    if (px < 0 || py < 0 || px >= CV->w || py >= CV->h) return;
    unsigned char *q = CV->p + (size_t)py * CV->stride + (size_t)px * (CV->bpp / 8);
    for (int i = 0; i < CV->bpp / 8; i++) q[i] = (c >> (8 * i)) & 0xFF;
}

/* logical (rotated) coordinates -> physical pixel */
static void lput(int x, int y, uint32_t c)
{
    x += GX;
    if (y < CL0 || y >= CL1 || x < CXL || x >= CXR) return;
    switch (ROT) {
    case 90:  put(CV->w - 1 - y, x, c); break;
    case 180: put(CV->w - 1 - x, CV->h - 1 - y, c); break;
    case 270: put(y, CV->h - 1 - x, c); break;
    default:  put(x, y, c);
    }
}

static void begin_frame(struct fbi *f, int rot)
{
    CV = f;
    ROT = rot;
    LW = (rot == 90 || rot == 270) ? f->h : f->w;
    LH = (rot == 90 || rot == 270) ? f->w : f->h;
}

static rgb mixc(rgb a, rgb b, float t)   /* t = how much of a */
{
    return RGB(b.r + (int)((a.r - b.r) * t + 0.5f), b.g + (int)((a.g - b.g) * t + 0.5f),
               b.b + (int)((a.b - b.b) * t + 0.5f));
}

static void fill_rect(int x, int y, int w, int h, rgb c)
{
    x += GX;
    if (x < CXL) { w -= CXL - x; x = CXL; }
    if (x + w > CXR) w = CXR - x;
    if (y < CL0) { h -= CL0 - y; y = CL0; }
    if (y + h > CL1) h = CL1 - y;
    if (w <= 0 || h <= 0) return;
    int px, py, pw, ph;                      /* logical rect -> physical rect */
    switch (ROT) {
    case 90:  px = CV->w - (y + h); py = x; pw = h; ph = w; break;
    case 180: px = CV->w - (x + w); py = CV->h - (y + h); pw = w; ph = h; break;
    case 270: px = y; py = CV->h - (x + w); pw = h; ph = w; break;
    default:  px = x; py = y; pw = w; ph = h;
    }
    if (px < 0) { pw += px; px = 0; }
    if (py < 0) { ph += py; py = 0; }
    if (px + pw > CV->w) pw = CV->w - px;
    if (py + ph > CV->h) ph = CV->h - py;
    if (pw <= 0 || ph <= 0) return;

    uint32_t v = pack(c.r, c.g, c.b);
    int bp = CV->bpp / 8;
    for (int j = 0; j < ph; j++) {
        unsigned char *row = CV->p + (size_t)(py + j) * CV->stride + (size_t)px * bp;
        if (bp == 4) { uint32_t *d = (uint32_t *)row; for (int i = 0; i < pw; i++) d[i] = v; }
        else if (bp == 2) { uint16_t *d = (uint16_t *)row; for (int i = 0; i < pw; i++) d[i] = (uint16_t)v; }
        else for (int i = 0; i < pw; i++)
            for (int k = 0; k < bp; k++) row[i * bp + k] = (v >> (8 * k)) & 0xFF;
    }
}

/* one anti-aliased pixel of a rounded rectangle, blended over a known flat background */
static void rr_px(int px, int py, int x, int y, int w, int h, int r, rgb c, rgb bg)
{
    float cx = px + 0.5f, cy = py + 0.5f;
    float dx = x + r - cx, t = cx - (x + w - r);
    if (t > dx) dx = t;
    float dy = y + r - cy;
    t = cy - (y + h - r);
    if (t > dy) dy = t;
    if (dx < 0) dx = 0;
    if (dy < 0) dy = 0;
    float cov = 0.5f - (sqrtf(dx * dx + dy * dy) - r);
    if (cov <= 0) return;
    if (cov > 1) cov = 1;
    rgb m = mixc(c, bg, cov);
    lput(px, py, pack(m.r, m.g, m.b));
}

/* everything outside the four r x r corner squares is fully covered: fill it as solid rects */
static void rrect(int x, int y, int w, int h, int r, rgb c, rgb bg)
{
    if (r < 0 || w <= 2 * r || h <= 2 * r) {
        for (int py = y; py < y + h; py++)
            for (int px = x; px < x + w; px++) rr_px(px, py, x, y, w, h, r, c, bg);
        return;
    }
    fill_rect(x + r, y, w - 2 * r, h, c);
    fill_rect(x, y + r, r, h - 2 * r, c);
    fill_rect(x + w - r, y + r, r, h - 2 * r, c);
    for (int j = 0; j < r; j++)
        for (int i = 0; i < r; i++) {
            rr_px(x + i, y + j, x, y, w, h, r, c, bg);
            rr_px(x + w - r + i, y + j, x, y, w, h, r, c, bg);
            rr_px(x + i, y + h - r + j, x, y, w, h, r, c, bg);
            rr_px(x + w - r + i, y + h - r + j, x, y, w, h, r, c, bg);
        }
}

/* ---- 5x7 font ---- */
static const char FCHARS[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789:/.-<>()',!_&%*";
static const uint8_t FROWS[][7] = {
    {0x0E,0x11,0x11,0x1F,0x11,0x11,0x11}, {0x1E,0x11,0x11,0x1E,0x11,0x11,0x1E},
    {0x0E,0x11,0x10,0x10,0x10,0x11,0x0E}, {0x1E,0x11,0x11,0x11,0x11,0x11,0x1E},
    {0x1F,0x10,0x10,0x1E,0x10,0x10,0x1F}, {0x1F,0x10,0x10,0x1E,0x10,0x10,0x10},
    {0x0E,0x11,0x10,0x17,0x11,0x11,0x0E}, {0x11,0x11,0x11,0x1F,0x11,0x11,0x11},
    {0x0E,0x04,0x04,0x04,0x04,0x04,0x0E}, {0x07,0x02,0x02,0x02,0x02,0x12,0x0C},
    {0x11,0x12,0x14,0x18,0x14,0x12,0x11}, {0x10,0x10,0x10,0x10,0x10,0x10,0x1F},
    {0x11,0x1B,0x15,0x15,0x11,0x11,0x11}, {0x11,0x19,0x15,0x13,0x11,0x11,0x11},
    {0x0E,0x11,0x11,0x11,0x11,0x11,0x0E}, {0x1E,0x11,0x11,0x1E,0x10,0x10,0x10},
    {0x0E,0x11,0x11,0x11,0x15,0x12,0x0D}, {0x1E,0x11,0x11,0x1E,0x14,0x12,0x11},
    {0x0F,0x10,0x10,0x0E,0x01,0x01,0x1E}, {0x1F,0x04,0x04,0x04,0x04,0x04,0x04},
    {0x11,0x11,0x11,0x11,0x11,0x11,0x0E}, {0x11,0x11,0x11,0x11,0x11,0x0A,0x04},
    {0x11,0x11,0x11,0x15,0x15,0x15,0x0A}, {0x11,0x11,0x0A,0x04,0x0A,0x11,0x11},
    {0x11,0x11,0x0A,0x04,0x04,0x04,0x04}, {0x1F,0x01,0x02,0x04,0x08,0x10,0x1F},
    /* 0-9 */
    {0x0E,0x11,0x13,0x15,0x19,0x11,0x0E}, {0x04,0x0C,0x04,0x04,0x04,0x04,0x0E},
    {0x0E,0x11,0x01,0x02,0x04,0x08,0x1F}, {0x1F,0x02,0x04,0x02,0x01,0x11,0x0E},
    {0x02,0x06,0x0A,0x12,0x1F,0x02,0x02}, {0x1F,0x10,0x1E,0x01,0x01,0x11,0x0E},
    {0x06,0x08,0x10,0x1E,0x11,0x11,0x0E}, {0x1F,0x01,0x02,0x04,0x08,0x08,0x08},
    {0x0E,0x11,0x11,0x0E,0x11,0x11,0x0E}, {0x0E,0x11,0x11,0x0F,0x01,0x02,0x0C},
    /* : / . - < > */
    {0x00,0x0C,0x0C,0x00,0x0C,0x0C,0x00}, {0x01,0x01,0x02,0x04,0x08,0x10,0x10},
    {0x00,0x00,0x00,0x00,0x00,0x0C,0x0C}, {0x00,0x00,0x00,0x1F,0x00,0x00,0x00},
    {0x01,0x02,0x04,0x08,0x04,0x02,0x01}, {0x10,0x08,0x04,0x02,0x04,0x08,0x10},
    /* ( ) ' , ! _ & (then %) */
    {0x02,0x04,0x08,0x08,0x08,0x04,0x02}, {0x08,0x04,0x02,0x02,0x02,0x04,0x08},
    {0x0C,0x04,0x08,0x00,0x00,0x00,0x00}, {0x00,0x00,0x00,0x00,0x0C,0x04,0x08},
    {0x04,0x04,0x04,0x04,0x04,0x00,0x04}, {0x00,0x00,0x00,0x00,0x00,0x00,0x1F},
    {0x0C,0x12,0x14,0x08,0x15,0x12,0x0D},
    /* % * */
    {0x19,0x19,0x02,0x04,0x08,0x13,0x13}, {0x00,0x15,0x0E,0x1F,0x0E,0x15,0x00},
};
_Static_assert(sizeof FROWS / 7 == sizeof FCHARS - 1, "font table size mismatch");

static int text_w(const char *s, int sc)
{
    int n = (int)strlen(s);
    return n ? (n * 6 - 1) * sc : 0;
}

static void text(int x, int y, int sc, const char *s, rgb c)
{
    for (; *s; s++, x += 6 * sc) {
        int ch = toupper((unsigned char)*s);
        const char *p = ch ? strchr(FCHARS, ch) : NULL;
        if (!p) continue;
        const uint8_t *g = FROWS[p - FCHARS];
        for (int r = 0; r < 7; r++)
            for (int k = 0; k < 5; k++)
                if ((g[r] >> (4 - k)) & 1) fill_rect(x + k * sc, y + r * sc, sc, sc, c);
    }
}

__attribute__((unused)) static void text_c(int cx, int y, int sc, const char *s, rgb c)
{
    text(cx - text_w(s, sc) / 2, y, sc, s, c);
}

/* ---- smooth text ----
 * font.h (tools/gen_font.py) holds Inter as 8-bit coverage bitmaps at a few sizes. A glyph is blended
 * over the colour it is drawn on, so callers pass that background. Sizes are given for a 720 px high
 * screen and scale with LH; the nearest generated size of the same face is used. The old 5x7 font
 * above is only left for the diagnostics block. */
#include "font.h"
enum { FT_SMALL, FT_BODY, FT_LABEL, FT_TITLE, FT_MARK, NFT };
static const struct { int face, px; } FT_SPEC[NFT] = {{0, 20}, {0, 28}, {1, 26}, {1, 44}, {1, 84}};

static const struct fdef *ft_get(int ft)
{
    int want = FT_SPEC[ft].px * (LH > 0 ? LH : 720) / 720, best = 0, bd = 1 << 30;
    for (int i = 0; i < (int)(sizeof FONTS / sizeof FONTS[0]); i++) {
        if (FONTS[i].face != FT_SPEC[ft].face || (FONTS[i].px >= 80) != (ft == FT_MARK)) continue;   /* 84 px = wordmark letters only */
        int d = abs(FONTS[i].px - want);
        if (d < bd) { bd = d; best = i; }
    }
    return &FONTS[best];
}

static int fcap(int ft) { return ft_get(ft)->cap; }

static int ftext_w(int ft, const char *s)
{
    const struct fdef *f = ft_get(ft);
    int a = 0;
    for (; *s; s++) {
        unsigned c = (unsigned char)*s;
        if (c >= 32 && c <= 126) a += f->g[c - 32].adv;
    }
    return (a + 8) / 16;
}

static void ftext(int ft, int x, int base, const char *s, rgb fg, rgb bg)   /* x = left edge, base = baseline */
{
    const struct fdef *f = ft_get(ft);
    uint32_t solid = pack(fg.r, fg.g, fg.b);
    int acc = 0;
    for (; *s; s++) {
        unsigned c = (unsigned char)*s;
        if (c < 32 || c > 126) continue;
        const struct fglyph *g = &f->g[c - 32];
        int gx = x + (acc + 8) / 16 + g->xo, gy = base - g->yo;
        acc += g->adv;
        if (!g->w || g->off == 0xFFFFFFFFu) continue;
        const uint8_t *b = FBITS + g->off;
        for (int j = 0; j < g->h; j++)
            for (int i = 0; i < g->w; i++) {
                int a = *b++;
                if (!a) continue;
                if (a >= 250) { lput(gx + i, gy + j, solid); continue; }
                lput(gx + i, gy + j, pack(bg.r + (fg.r - bg.r) * a / 255, bg.g + (fg.g - bg.g) * a / 255,
                                           bg.b + (fg.b - bg.b) * a / 255));
            }
    }
}

/* cy = middle of the capital letters */
static void ftext_l(int ft, int x, int cy, const char *s, rgb fg, rgb bg) { ftext(ft, x, cy + fcap(ft) / 2, s, fg, bg); }
static void ftext_c(int ft, int cx, int cy, const char *s, rgb fg, rgb bg) { ftext_l(ft, cx - ftext_w(ft, s) / 2, cy, s, fg, bg); }
static void ftext_r(int ft, int xr, int cy, const char *s, rgb fg, rgb bg) { ftext_l(ft, xr - ftext_w(ft, s), cy, s, fg, bg); }

/* shorten s (in a buffer of cap bytes) with "..." until it is at most maxw pixels wide */
static void fit_text(char *s, size_t cap, int ft, int maxw)
{
    if (ftext_w(ft, s) <= maxw) return;
    char t[160];
    for (size_t n = strlen(s); n > 0; n--) {
        snprintf(t, sizeof t, "%.*s...", (int)n - 1, s);
        if (ftext_w(ft, t) <= maxw || n == 1) { snprintf(s, cap, "%s", t); return; }
    }
}

/* ---- icons: boolean shapes in a unit box (u,v in -0.5..0.5, v down), 3x3 supersampled ---- */
enum { I_GAMES, I_SETTINGS, I_RESTART, I_POWER, I_STAR, I_CLOCK, NICON };

static int in_tri(float px, float py, float ax, float ay, float bx, float by, float cx, float cy)
{
    float d1 = (px - bx) * (ay - by) - (ax - bx) * (py - by);
    float d2 = (px - cx) * (by - cy) - (bx - cx) * (py - cy);
    float d3 = (px - ax) * (cy - ay) - (cx - ax) * (py - ay);
    int neg = d1 < 0 || d2 < 0 || d3 < 0, pos = d1 > 0 || d2 > 0 || d3 > 0;
    return !(neg && pos);
}

static int in_ring(float u, float v, float r, float t)
{
    float d2 = u * u + v * v, lo = r - t / 2, hi = r + t / 2;
    return d2 >= lo * lo && d2 <= hi * hi;
}

static int in_poly(float u, float v, const float *px, const float *py, int n)   /* even-odd rule */
{
    int in = 0;
    for (int i = 0, j = n - 1; i < n; j = i++)
        if (((py[i] > v) != (py[j] > v)) && (u < (px[j] - px[i]) * (v - py[i]) / (py[j] - py[i]) + px[i])) in = !in;
    return in;
}

static int icon_in(int kind, float u, float v)
{
    switch (kind) {
    case I_GAMES: {
        float au = u < 0 ? -u : u, av = v < 0 ? -v : v;
        float dx = au - (0.50f - 0.22f), dy = av - (0.28f - 0.22f);
        if (dx < 0) dx = 0;
        if (dy < 0) dy = 0;
        if (dx * dx + dy * dy > 0.22f * 0.22f) return 0;            /* pad body */
        float du = u + 0.24f;                                       /* d-pad cut-out */
        if ((du > -0.13f && du < 0.13f && v > -0.04f && v < 0.04f) ||
            (du > -0.04f && du < 0.04f && v > -0.13f && v < 0.13f)) return 0;
        float a = u - 0.15f, b = v - 0.06f, c = u - 0.28f, d = v + 0.06f;   /* face buttons */
        if (a * a + b * b < 0.065f * 0.065f || c * c + d * d < 0.065f * 0.065f) return 0;
        return 1;
    }
    case I_SETTINGS: {
        float d2 = u * u + v * v;
        if (d2 < 0.13f * 0.13f) return 0;                           /* hole */
        if (d2 <= 0.33f * 0.33f) return 1;                          /* body */
        static const float C[4] = {1.0f, 0.7071f, 0.0f, -0.7071f};
        static const float S[4] = {0.0f, 0.7071f, 1.0f, 0.7071f};
        for (int k = 0; k < 4; k++) {                               /* 8 teeth */
            float ru = u * C[k] + v * S[k], rv = -u * S[k] + v * C[k];
            if (ru > -0.46f && ru < 0.46f && rv > -0.09f && rv < 0.09f) return 1;
        }
        return 0;
    }
    case I_RESTART: {
        if (u > 0 && v < 0 && -v < u * 0.9f) goto arrow;            /* gap in the ring */
        if (in_ring(u, v, 0.32f, 0.11f)) return 1;
    arrow: {
            const float px = 0.2378f, py = -0.2141f;                /* ring point at ~42 deg */
            const float tx = 0.669f, ty = 0.743f, rx = 0.743f, ry = -0.669f;
            return in_tri(u, v, px + tx * 0.16f, py + ty * 0.16f,
                          px + rx * 0.16f, py + ry * 0.16f, px - rx * 0.16f, py - ry * 0.16f);
        }
    }
    case I_POWER:
        if (u > -0.055f && u < 0.055f && v > -0.42f && v < -0.04f) return 1;   /* bar */
        if (u > -0.14f && u < 0.14f && v < 0) return 0;                          /* gap */
        return in_ring(u, v, 0.30f, 0.11f);
    case I_STAR: {                                                  /* 5 pointed star, alternating outer/inner vertices */
        static const float D[10][2] = {{0.0f, -1.0f}, {0.5878f, -0.8090f}, {0.9511f, -0.3090f}, {0.9511f, 0.3090f},
                                       {0.5878f, 0.8090f}, {0.0f, 1.0f}, {-0.5878f, 0.8090f}, {-0.9511f, 0.3090f},
                                       {-0.9511f, -0.3090f}, {-0.5878f, -0.8090f}};
        float px[10], py[10];
        for (int k = 0; k < 10; k++) {
            float r = (k & 1) ? 0.19f : 0.48f;
            px[k] = D[k][0] * r;
            py[k] = D[k][1] * r + 0.03f;
        }
        return in_poly(u, v, px, py, 10);
    }
    case I_CLOCK:                                                   /* ring with two hands */
        if (in_ring(u, v, 0.37f, 0.10f)) return 1;
        if (u > -0.05f && u < 0.05f && v > -0.26f && v < 0.05f) return 1;
        return v > -0.05f && v < 0.05f && u > -0.05f && u < 0.21f;
    }
    return 0;
}

static int icon_hit(int kind, int px, int py, int sz)
{
    int hit = 0;
    for (int sy = 0; sy < 3; sy++)
        for (int sx = 0; sx < 3; sx++)
            hit += icon_in(kind, (px + (sx + 0.5f) / 3) / sz - 0.5f, (py + (sy + 0.5f) / 3) / sz - 0.5f);
    return hit;
}

static unsigned char *icon_tab[NICON];       /* coverage (0..9) per pixel, computed once per icon and size */
static int icon_tab_sz[NICON];

static void icon(int kind, int cx, int cy, int sz, rgb fg, rgb bg)
{
    unsigned char *tab = icon_tab_sz[kind] == sz ? icon_tab[kind] : NULL;
    if (!tab) {
        free(icon_tab[kind]);
        icon_tab[kind] = tab = malloc((size_t)sz * sz);
        icon_tab_sz[kind] = tab ? sz : 0;
        if (tab)
            for (int py = 0; py < sz; py++)
                for (int px = 0; px < sz; px++) tab[py * sz + px] = (unsigned char)icon_hit(kind, px, py, sz);
    }
    for (int py = 0; py < sz; py++)
        for (int px = 0; px < sz; px++) {
            int hit = tab ? tab[py * sz + px] : icon_hit(kind, px, py, sz);
            if (hit) {
                rgb m = mixc(fg, bg, hit / 9.0f);
                lput(cx - sz / 2 + px, cy - sz / 2 + py, pack(m.r, m.g, m.b));
            }
        }
}

/* ---- launcher UI ---- */
enum { SC_HOME, SC_GAMES, SC_SETTINGS, SC_ROMS, SC_SPLASH, SC_GENERAL, SC_TZ, SC_FAV, SC_HIST, SC_CONTROLLER, SC_CUSTOM, SC_HOMELAYOUT, SC_CONN, SC_WIFI, SC_PASS, SC_SCRAPER };
enum { HB_GAMES, HB_FAV, HB_HIST, HB_SETTINGS, HB_RESTART, HB_POWER, NBTN };   /* home buttons, row by row */
static const char *const BTN_LABEL[NBTN] = {"Games", "Favorites", "History", "Settings", "Restart", "Power off"};
static const char *const BTN_DESC[NBTN] = {"Browse your library by system", "Your starred games", "Recently played games",
                                            "System, controller and display options", "Restart the device", "Shut the device down"};
static const int BTN_ICON[NBTN] = {I_GAMES, I_STAR, I_CLOCK, I_SETTINGS, I_RESTART, I_POWER};

/* Home layout (Settings > Customizability > Home layout): which buttons show, in which order, and how many per row.
 * home_order is a permutation of the button ids, home_hidden a bit mask by button id (Settings can never be hidden),
 * hv[0..hv_n) the visible buttons in order: the home selection is a position in hv[]. */
#define HOME_COLS_MIN 2
#define HOME_COLS_MAX 4
#define HOME_COLS_DEF 3
static int home_order[NBTN] = {HB_GAMES, HB_FAV, HB_HIST, HB_SETTINGS, HB_RESTART, HB_POWER};
static unsigned home_hidden;
static int home_cols = HOME_COLS_DEF;
static int home_classic = 1;                              /* layout style: 1 = Original (default, every button a tile), 0 = Dock (Settings / Restart / Power off in the footer) */
static int hv[NBTN], hv_n, hv_tiles;
/* Settings, Restart and Power off are small buttons in the footer; everything else is a big tile. */
static int home_is_sys(int b) { return b == HB_SETTINGS || b == HB_RESTART || b == HB_POWER; }

static void home_rebuild(void)
{
    hv_n = 0;
    for (int sys = 0; sys < 2; sys++) {                   /* tiles first, then the footer buttons */
        for (int i = 0; i < NBTN; i++)
            if ((!home_classic && home_is_sys(home_order[i])) == sys && !(home_hidden >> home_order[i] & 1u)) hv[hv_n++] = home_order[i];
        if (!sys) hv_tiles = hv_n;
    }
}
/* Up / Down: the tile rows, then the footer as one more row, wrapping around. dir = +1 down, -1 up. */
static int home_vmove(int sel, int dir)
{
    int cols = home_cols, rows = (hv_tiles + cols - 1) / cols, foot = hv_n - hv_tiles;
    int row = sel < hv_tiles ? sel / cols : rows, col = sel < hv_tiles ? sel % cols : sel - hv_tiles;
    int total = rows + (foot > 0);
    row = (row + dir + total) % total;
    int first = row < rows ? row * cols : hv_tiles;
    int len = row < rows ? (hv_tiles - first < cols ? hv_tiles - first : cols) : foot;
    return first + (col < len ? col : len - 1);
}
static int home_pos(int b)                                /* position of button b on the home screen (0 if not shown) */
{
    for (int i = 0; i < hv_n; i++) if (hv[i] == b) return i;
    return 0;
}
static void home_reset(void)
{
    static const int def[NBTN] = {HB_GAMES, HB_FAV, HB_HIST, HB_SETTINGS, HB_RESTART, HB_POWER};
    memcpy(home_order, def, sizeof home_order);
    home_hidden = 0;
    home_cols = HOME_COLS_DEF;
    home_classic = 1;                                     /* the default style is Original */
    home_rebuild();
}
__attribute__((constructor)) static void home_init(void) { home_reset(); }

/* Colour scheme. The C_* names are the live colours every screen draws with; theme_apply() copies one
 * THEMES[] entry into them. THEMES[0] (Midnight) is the original look and the default. */
static rgb C_BG, C_BTN, C_BTN_FG, C_SEL, C_SEL_FG, C_RING, C_DIM, C_TITLE, C_CARD, C_BG_TOP, C_BG_BOT,
           C_TRACK_BAR, C_SEL_DIM, C_TRACK, C_TRACK_HI;

/* Xenon-style schemes: the art is authored in crimson on near-black; every other scheme turns the hue of those
 * reds while keeping each colour's brightness, so text stays as readable as in the original. Mono drops the colour. */
extern rgb C_LINE, C_PANEL, C_ACC_L, C_MUTE, C_STRIPE;
struct theme { const char *name; int hue; float sat; int fixed; rgb c[15]; };   /* fixed: palette in c[] (BG BTN BTN_FG SEL SEL_FG RING DIM TITLE CARD BG_TOP BG_BOT TRACK_BAR SEL_DIM TRACK TRACK_HI) */
static const struct theme THEMES[] = {
    {"Midnight", 0, 0.0f, 1, {{10, 11, 16}, {34, 37, 50}, {214, 220, 235}, {238, 242, 252}, {16, 20, 36}, {88, 166, 255}, {112, 118, 140}, {255, 255, 255}, {23, 26, 38}, {18, 21, 32}, {8, 9, 13}, {36, 40, 56}, {96, 104, 130}, {64, 70, 92}, {150, 158, 182}}},
    {"Daylight", 0, 0.0f, 1, {{235, 238, 245}, {255, 255, 255}, {40, 46, 64}, {30, 36, 56}, {245, 247, 252}, {40, 110, 230}, {120, 128, 150}, {20, 24, 40}, {248, 249, 252}, {244, 246, 251}, {222, 226, 236}, {210, 215, 228}, {150, 158, 180}, {190, 196, 212}, {90, 98, 124}}},
    {"Forest", 0, 0.0f, 1, {{9, 15, 11}, {28, 44, 34}, {208, 230, 214}, {232, 247, 236}, {12, 30, 18}, {80, 200, 120}, {108, 134, 116}, {255, 255, 255}, {19, 30, 23}, {16, 28, 20}, {7, 12, 9}, {32, 48, 38}, {92, 122, 102}, {58, 84, 68}, {140, 176, 152}}},
    {"Sunset", 0, 0.0f, 1, {{16, 10, 10}, {50, 32, 32}, {240, 218, 208}, {255, 240, 230}, {44, 18, 12}, {255, 138, 76}, {150, 118, 110}, {255, 255, 255}, {36, 23, 23}, {34, 18, 20}, {14, 8, 9}, {56, 38, 38}, {136, 104, 96}, {92, 66, 62}, {190, 156, 146}}},
    {"Violet", 0, 0.0f, 1, {{12, 9, 18}, {40, 32, 58}, {224, 214, 242}, {244, 238, 255}, {28, 18, 52}, {176, 118, 255}, {128, 116, 156}, {255, 255, 255}, {27, 22, 40}, {26, 19, 40}, {10, 7, 15}, {44, 36, 64}, {112, 98, 142}, {76, 64, 104}, {166, 152, 198}}},
    {"Mono", 0, 0.0f, 1, {{10, 10, 10}, {38, 38, 38}, {220, 220, 220}, {240, 240, 240}, {16, 16, 16}, {200, 200, 200}, {120, 120, 120}, {255, 255, 255}, {24, 24, 24}, {20, 20, 20}, {8, 8, 8}, {40, 40, 40}, {100, 100, 100}, {70, 70, 70}, {160, 160, 160}}},
    {"Red", 0, 0.0f, 1, {{0, 0, 0}, {40, 0, 0}, {255, 0, 0}, {255, 0, 0}, {0, 0, 0}, {255, 0, 0}, {150, 0, 0}, {255, 0, 0}, {22, 0, 0}, {0, 0, 0}, {0, 0, 0}, {48, 0, 0}, {90, 0, 0}, {80, 0, 0}, {204, 0, 0}}},
    {"Crimson", 0, 1.0f, 0, {{0}}}, {"Orange", 28, 1.0f, 0, {{0}}}, {"Gold", 48, 1.0f, 0, {{0}}}, {"Green", 135, 0.85f, 0, {{0}}},
    {"Teal", 182, 0.9f, 0, {{0}}}, {"Blue", 223, 0.9f, 0, {{0}}}, {"Purple", 275, 0.85f, 0, {{0}}}, {"Pink", 330, 0.85f, 0, {{0}}},
    {"Xenon Mono", 0, 0.0f, 0, {{0}}},
};
#define NTHEMES ((int)(sizeof THEMES / sizeof THEMES[0]))

rgb C_LINE, C_PANEL, C_ACC_L, C_MUTE, C_STRIPE;

static rgb tint_rgb(rgb c, int t)
{
    if (!t || !THEMES[t].sat) {
        if (t && !THEMES[t].sat) { int y = (int)(.299f * c.r + .587f * c.g + .114f * c.b + .5f); return RGB(y, y, y); }
        return c;
    }
    float r = c.r, g = c.g, b = c.b, v[3];
    float hi = fmaxf(r, fmaxf(g, b)), lo = fminf(r, fminf(g, b)), d = hi - lo;
    float h = d <= 0 ? 0 : hi == r ? 60 * (g - b) / d : hi == g ? 120 + 60 * (b - r) / d : 240 + 60 * (r - g) / d;
    float want = .299f * r + .587f * g + .114f * b;
    h = fmodf(h + THEMES[t].hue + 720, 360);
    d *= THEMES[t].sat;
    for (int i = 0; i < 3; i++) {
        float k = fmodf((i == 0 ? 5 : i == 1 ? 3 : 1) + h / 60, 6), m = fminf(k, 4 - k);
        v[i] = hi - d * (m < 0 ? 0 : m > 1 ? 1 : m);
    }
    float got = .299f * v[0] + .587f * v[1] + .114f * v[2];
    for (int i = 0; i < 3; i++) {
        if (got > want) v[i] *= want / got;
        else if (got < 255) v[i] += (255 - v[i]) * (want - got) / (255 - got);
        if (v[i] < 0) v[i] = 0;
        if (v[i] > 255) v[i] = 255;
    }
    return RGB((int)(v[0] + .5f), (int)(v[1] + .5f), (int)(v[2] + .5f));
}

static void theme_apply(int t)
{
    if (t < 0 || t >= NTHEMES) t = 0;
    theme = t;
    if (THEMES[t].fixed) {                              /* original gray/blue palettes */
        const rgb *c = THEMES[t].c;
        C_BG = c[0]; C_BTN = c[1]; C_BTN_FG = c[2]; C_SEL = c[3]; C_SEL_FG = c[4]; C_RING = c[5]; C_TITLE = c[7];
        C_CARD = c[8]; C_BG_TOP = c[9]; C_BG_BOT = c[10]; C_TRACK_BAR = c[11]; C_SEL_DIM = c[12]; C_TRACK = c[13]; C_TRACK_HI = c[14];
        C_DIM = c[2]; C_MUTE = c[6];
        C_LINE = c[11]; C_PANEL = c[1]; C_ACC_L = c[5]; C_STRIPE = c[8];
        return;
    }
    rgb black = tint_rgb(RGB(8, 0, 3), t), shade = tint_rgb(RGB(24, 0, 6), t), white = tint_rgb(RGB(255, 244, 244), t);
    rgb dim = tint_rgb(RGB(216, 168, 172), t), mute = tint_rgb(RGB(150, 84, 92), t), red = tint_rgb(RGB(232, 40, 52), t);
    rgb redl = tint_rgb(RGB(255, 112, 120), t), redm = tint_rgb(RGB(150, 18, 32), t), redd = tint_rgb(RGB(74, 8, 18), t);
    rgb panel = tint_rgb(RGB(44, 6, 14), t);
    C_BG = black; C_BG_TOP = shade; C_BG_BOT = black;
    C_BTN = panel; C_BTN_FG = dim; C_SEL = red; C_SEL_FG = white; C_RING = redl; C_DIM = dim; C_TITLE = white;
    C_CARD = tint_rgb(RGB(30, 3, 9), t); C_TRACK_BAR = redd; C_SEL_DIM = tint_rgb(RGB(255, 206, 210), t);
    C_TRACK = redm; C_TRACK_HI = redl;
    C_LINE = redm; C_PANEL = panel; C_ACC_L = redl; C_MUTE = mute; C_STRIPE = tint_rgb(RGB(20, 2, 6), t);
}

__attribute__((constructor)) static void theme_init(void) { theme_apply(0); }   /* the colours are variables: set the default before anything draws */

#define HDR_H (LH * 100 / 1000)                           /* header bar height */
#define FTR_Y (LH * 865 / 1000)                           /* top of the footer bar */
#define FOOT_CY ((FTR_Y + LH) / 2)                        /* footer centre line (key hints, counters) */
#define STATUS_CY (HDR_H / 2)                             /* header centre line (clock, title, wifi, battery, toast) */
#define STATUS_X (LW * 3 / 100)

/* ---- animation ----
 * Nothing runs on a timer: the main loop sets ui_dt (seconds since the previous frame) and every
 * animated value is moved towards its target while it is drawn. ui_busy is set while anything is
 * still moving, which keeps the loop drawing frames; once all values have arrived it drops back to
 * redrawing only on input. ui_snap jumps straight to the targets (host tests, screenshots). */
static float ui_dt;
static int ui_snap, ui_busy;

static float follow(float cur, float tgt, float k)       /* exponential approach, k = speed (1/s) */
{
    if (ui_snap) return tgt;
    float d = tgt - cur;
    if (d > -0.004f && d < 0.004f) return tgt;
    ui_busy = 1;
    return cur + d * (1.0f - expf(-k * ui_dt));
}

static double anim_time(void)                            /* seconds, for looping effects (a fixed instant for screenshots) */
{
    if (ui_snap) return 1000.35;
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + ts.tv_nsec / 1e9;
}
static double ui_enter_t;                                /* when the current screen was entered (entrance animations) */
static float clamp01(float v) { return v < 0 ? 0 : v > 1 ? 1 : v; }
static float ease_out(float p) { p = 1.0f - clamp01(p); return 1.0f - p * p * p; }

static float tr_x;                                       /* screen slide-in: 1 -> 0 */
static int tr_dir = 1;                                   /* +1 = new screen comes in from the right */
static float hp[8];                                      /* home buttons: 0 = idle, 1 = selected */
static int hp_init;
static float splash_prog;                                /* 0..1, the bar on the splash screen */

static rgb bg_at(int y)                                  /* vertical background gradient */
{
    if (LH < 2) return C_BG;
    if (y < 0) y = 0;
    if (y > LH - 1) y = LH - 1;
    return mixc(C_BG_TOP, C_BG_BOT, 1.0f - (float)y / (float)(LH - 1));
}

static void draw_bg(void)
{
    for (int y = 0; y < LH; y++) fill_rect(0, y, LW, 1, bg_at(y));
}

/* Background particles: soft glowing motes that drift upwards and sway, drawn over the gradient and under the bars and
 * screen content. Stateless (every position is a function of the clock and the particle's index), so it needs no
 * per-frame bookkeeping, costs a few small rounded rects and holds still for screenshots (ui_snap). It keeps the loop
 * drawing frames; RGOS_PARTICLES=0 turns it off. */
#define NPART 26
static int particles_on = -1;

static float part_rand(int i, int k)                     /* deterministic 0..1 per particle and attribute */
{
    unsigned h = (unsigned)i * 2654435761u + (unsigned)k * 40503u + 0x9E3779B9u;
    h ^= h >> 15; h *= 2246822519u; h ^= h >> 13; h *= 3266489917u; h ^= h >> 16;
    return (float)(h & 0xFFFF) / 65535.0f;
}

static void draw_particles(void)
{
    if (particles_on < 0) { const char *e = getenv("RGOS_PARTICLES"); particles_on = !(e && e[0] == '0'); }
    if (!particles_on || LH < 64) return;
    float t = (float)fmod(anim_time(), 3600.0);
    float u = (float)LH / 720.0f;                         /* sizes are designed for a 720 px high screen */
    for (int i = 0; i < NPART; i++) {
        float depth = part_rand(i, 0);                    /* 0 = far (small, slow, faint) .. 1 = near */
        float sz = (2.0f + 5.0f * depth) * u;
        float speed = (10.0f + 26.0f * depth) * u;        /* px per second */
        float span = (float)LH + 4.0f * sz;
        float y = (float)LH + 2.0f * sz - fmodf(t * speed + part_rand(i, 1) * span, span);
        float x = part_rand(i, 2) * (float)LW + sinf(t * (0.25f + 0.5f * part_rand(i, 3)) + part_rand(i, 4) * 6.2832f) * 18.0f * u;
        float life = (y + 2.0f * sz) / span;              /* 1 at the bottom .. 0 at the top: fade in and out */
        float edge = life < 0.12f ? life / 0.12f : life > 0.88f ? (1.0f - life) / 0.12f : 1.0f;
        float tw = 0.75f + 0.25f * sinf(t * (0.9f + 1.6f * part_rand(i, 5)) + part_rand(i, 6) * 6.2832f);
        float a = (0.16f + 0.30f * depth) * clamp01(edge) * tw;
        if (a < 0.02f) continue;
        int d = (int)(sz + 0.5f), cx = (int)x, cy = (int)y;
        if (d < 2) d = 2;
        rgb col = (i & 1) ? C_RING : mixc(C_RING, C_TITLE, 0.5f);
        rgb bg = bg_at(cy);
        int h = d * 3;                                    /* faint halo, then the brighter core */
        rrect(cx - h / 2, cy - h / 2, h, h, h / 2, mixc(col, bg, a * 0.35f), bg);
        rrect(cx - d / 2, cy - d / 2, d, d, d / 2, mixc(col, bg, a * 1.6f > 0.7f ? 0.7f : a * 1.6f), mixc(col, bg, a * 0.35f));
    }
    if (!ui_snap) ui_busy = 1;
}

/* Xenon-style bars: a darker header band with an accent rule under it, a footer band with an accent rule above it */
static void draw_chrome(int splash)
{
    if (splash) return;
    int px = LH >= 600 ? 2 : 1;
    rgb hb = mixc(C_BG, C_BG_TOP, 0.55f), fb = mixc(C_BG, C_BG_TOP, 0.35f);
    fill_rect(0, 0, LW, HDR_H, hb);
    fill_rect(0, HDR_H - px - 1, LW, px, C_LINE);
    fill_rect(0, HDR_H - 1, LW, 1, C_BG);
    {   /* a soft highlight sweeps along the header rule */
        float ph = fmodf((float)anim_time() * 0.22f, 1.5f) - 0.2f;
        int sx = (int)(ph * LW), sw = LW * 22 / 100;
        for (int k = 0; k < 4; k++) {
            int w = sw * (4 - k) / 4;
            fill_rect(sx + (sw - w) / 2, HDR_H - px - 1, w, px, mixc(C_RING, C_LINE, 0.25f + 0.2f * k));
        }
    }
    fill_rect(0, FTR_Y, LW, LH - FTR_Y, fb);
    fill_rect(0, FTR_Y, LW, px, C_LINE);
}

static char status_msg[64];

/* screen title, centred in the header (hidden while a toast takes its place) */
static void draw_title(const char *t)
{
    if (status_msg[0]) return;
    ftext_c(FT_LABEL, LW / 2, STATUS_CY, t, C_TITLE, mixc(C_BG, C_BG_TOP, 0.55f));
}

/* chevron "> " or "< " in a sz x sz box, supersampled; fg over bg */
static void chev(int cx, int cy, int sz, int dir, rgb fg, rgb bg)
{
    for (int py = 0; py < sz; py++)
        for (int px = 0; px < sz; px++) {
            int hit = 0;
            for (int sy = 0; sy < 3; sy++)
                for (int sx = 0; sx < 3; sx++) {
                    float u = (px + (sx + 0.5f) / 3) / sz, v = (py + (sy + 0.5f) / 3) / sz;
                    if (dir < 0) u = 1.0f - u;
                    /* two strokes: (0.25,0.1)-(0.75,0.5) and (0.75,0.5)-(0.25,0.9), half width 0.12 */
                    float d1, d2;
                    {
                        float ax = 0.25f, ay = 0.1f, bx = 0.75f, by = 0.5f;
                        float t = ((u - ax) * (bx - ax) + (v - ay) * (by - ay)) / ((bx - ax) * (bx - ax) + (by - ay) * (by - ay));
                        t = t < 0 ? 0 : t > 1 ? 1 : t;
                        float qx = ax + t * (bx - ax) - u, qy = ay + t * (by - ay) - v;
                        d1 = qx * qx + qy * qy;
                        ax = 0.75f; ay = 0.5f; bx = 0.25f; by = 0.9f;
                        t = ((u - ax) * (bx - ax) + (v - ay) * (by - ay)) / ((bx - ax) * (bx - ax) + (by - ay) * (by - ay));
                        t = t < 0 ? 0 : t > 1 ? 1 : t;
                        qx = ax + t * (bx - ax) - u; qy = ay + t * (by - ay) - v;
                        d2 = qx * qx + qy * qy;
                    }
                    if (d1 < 0.12f * 0.12f || d2 < 0.12f * 0.12f) hit++;
                }
            if (hit) {
                rgb m = mixc(fg, bg, hit / 9.0f);
                lput(cx - sz / 2 + px, cy - sz / 2 + py, pack(m.r, m.g, m.b));
            }
        }
}

/* on/off switch; knob = 0..1 position (also fades the track colour) */
static void draw_switch(int x, int cy, int w, int h, float knob, rgb off, rgb bg)
{
    int y = cy - h / 2;
    rrect(x, y, w, h, h / 2, mixc(C_RING, off, knob), bg);
    int d = h - 6, kx = x + 3 + (int)(knob * (w - h) + 0.5f);
    rrect(kx, y + 3, d, d, d / 2, C_TITLE, mixc(C_RING, off, knob));
}

/* key hints: "A=Select,B=Back"; "<>" draws left/right arrows. Left-aligned from x (Xenon footer): white keycap, dark glyph. */
static void draw_hints(int x, int cy, const char *spec)
{
    int ph = fcap(FT_SMALL) + LH * 20 / 720, gi = LH * 11 / 720, go = LH * 30 / 720;
    char key[8][4], lab[8][32];
    int kw[8], n = 0;
    for (const char *p = spec; *p && n < 8;) {
        const char *e = strchr(p, ',');
        size_t len = e ? (size_t)(e - p) : strlen(p);
        const char *eq = memchr(p, '=', len);
        if (eq) {
            snprintf(key[n], sizeof key[n], "%.*s", (int)(eq - p) > 3 ? 3 : (int)(eq - p), p);
            snprintf(lab[n], sizeof lab[n], "%.*s", (int)(p + len - eq - 1) > 31 ? 31 : (int)(p + len - eq - 1), eq + 1);
            int kwid = ftext_w(FT_SMALL, key[n]) + ph * 6 / 10;
            kw[n] = !strcmp(key[n], "<>") ? ph * 17 / 10 : kwid > ph ? kwid : ph;
            n++;
        }
        p = e ? e + 1 : p + len;
    }
    rgb bg = bg_at(cy), cap = C_TITLE, lip = mixc(C_TITLE, C_DIM, 0.4f);
    int lh = ph / 9 > 2 ? ph / 9 : 2;
    for (int i = 0; i < n; i++) {
        rrect(x, cy - ph / 2, kw[i], ph, ph / 4, lip, bg);                   /* bottom lip */
        rrect(x, cy - ph / 2, kw[i], ph - lh, ph / 4, cap, lip);
        if (!strcmp(key[i], "<>")) {
            int cs = ph * 42 / 100;
            chev(x + kw[i] / 4 + 1, cy - lh / 2, cs, -1, C_LINE, cap);
            chev(x + kw[i] * 3 / 4 - 1, cy - lh / 2, cs, 1, C_LINE, cap);
        } else {
            ftext_c(FT_SMALL, x + kw[i] / 2, cy - lh / 2, key[i], C_LINE, cap);
        }
        x += kw[i] + gi;
        ftext_l(FT_SMALL, x, cy, lab[i], C_TITLE, bg);
        x += ftext_w(FT_SMALL, lab[i]) + go;
    }
}

/* toast line above the hints: the last status message */
static void draw_toast(int cy, const char *msg)
{
    int w = ftext_w(FT_SMALL, msg) + LH * 44 / 720, h = fcap(FT_SMALL) + LH * 22 / 720;
    rgb bg = mixc(C_BG, C_BG_TOP, 0.55f);
    rrect(LW / 2 - w / 2, cy - h / 2, w, h, h / 5, C_RING, bg);
    rrect(LW / 2 - w / 2 + 2, cy - h / 2 + 2, w - 4, h - 4, h / 5, C_LINE, C_RING);
    ftext_c(FT_SMALL, LW / 2, cy, msg, C_TITLE, C_LINE);
}

/* ---- systems and game lists (Games menu) ----
 * ROMs live on the exFAT "SHARE" partition, mounted at /share: /share/roms/<dir>/<file>. */
struct sysdef { const char *name, *dir, *core, *exts, *aspect; };
static const struct sysdef SYSTEMS[] = {
    /* name, rom folder, libretro core file (preinstalled into <SHARE>/cores), extensions, display aspect ratio */
    {"NES", "nes", "fceumm_libretro.so", ".nes .fds .unf .unif .zip", "1.3333"},
    {"Atari 2600", "atari2600", "stella2014_libretro.so", ".a26 .bin .zip", "1.3333"},
    {"Atari 5200", "atari5200", "a5200_libretro.so", ".a52 .bin .car .zip", "1.3333"},
    {"Atari 7800", "atari7800", "prosystem_libretro.so", ".a78 .bin .zip", "1.3333"},
    {"Atari Lynx", "lynx", "handy_libretro.so", ".lnx .lyx .zip", "1.5686"},
    {"Game Boy", "gb", "gambatte_libretro.so", ".gb .dmg .zip", "1.1111"},          /* 160x144, square pixels */
    {"Game Boy Color", "gbc", "gambatte_libretro.so", ".gbc .zip", "1.1111"},
    {"Game Boy Advance", "gba", "mgba_libretro.so", ".gba .agb .zip", "1.5"},   /* 240x160 */
    {"Commodore 64", "c64", "vice_x64_libretro.so", ".d64 .d71 .d81 .g64 .x64 .t64 .tap .prg .p00 .crt .m3u .zip", "1.3333"}, /* PAL 384x272, 4:3; joystick port 2 */
    {"ColecoVision", "colecovision", "gearcoleco_libretro.so", ".col .cv .bin .rom .zip", "1.3333"}, /* 256x192, needs bios/colecovision.rom */
    {"Game Gear", "gamegear", "genesis_plus_gx_libretro.so", ".gg .bin .zip", "1.1111"}, /* 160x144 */
    {"Sega Master System", "mastersystem", "genesis_plus_gx_libretro.so", ".sms .bin .zip", "1.3333"}, /* 256x192, 4:3 */
    {"Sega Genesis", "genesis", "genesis_plus_gx_libretro.so", ".md .mdx .gen .smd .bin .zip", "1.3333"}, /* Mega Drive, 4:3 */
    {"Super Nintendo", "snes", "snes9x_libretro.so", ".sfc .smc .swc .fig .bs .zip", "1.3333"}, /* 256x224, 4:3 */
    {"WonderSwan", "wswan", "mednafen_wswan_libretro.so", ".ws .zip", "1.5556"}, /* 224x144 */
    {"WonderSwan Color", "wswanc", "mednafen_wswan_libretro.so", ".wsc .pc2 .zip", "1.5556"}, /* 224x144 */
    {"Capcom CPS1", "cps1", "fbalpha2012_cps1_libretro.so", ".zip", "1.3333"},
    {"Capcom CPS2", "cps2", "fbalpha2012_cps2_libretro.so", ".zip", "1.3333"},
    {"Capcom CPS3", "cps3", "fbalpha2012_cps3_libretro.so", ".zip", "1.3333"},
    {"FBNeo", "fbneo", "fbneo_libretro.so", ".zip .7z", "1.3333"},
    {"MAME", "mame", "mame2003_plus_libretro.so", ".zip .7z", "1.3333"},
    {"MAME 2003-Plus", "mame2003plus", "mame2003_plus_libretro.so", ".zip .7z", "1.3333"},
    {"Neo Geo", "neogeo", "geolith_libretro.so", ".neo .cue .chd", "1.3333"},
    {"Neo Geo Pocket", "ngp", "mednafen_ngp_libretro.so", ".ngp .ngc .zip .7z", "1.0526"},
    {"Neo Geo Pocket Color", "ngpc", "mednafen_ngp_libretro.so", ".ngp .ngc .zip .7z", "1.0526"},
    {"PC Engine", "pce", "mednafen_pce_fast_libretro.so", ".pce .cue .ccd .chd .iso .img .bin", "1.3333"},
    {"PICO-8", "pico8", "retro8_libretro.so", ".p8 .png", "1.0"},
    {"PlayStation", "psx", "pcsx_rearmed_libretro.so", ".cue .chd .pbp .iso .bin .img .mdf .toc .cbn .ccd .m3u .exe", "1.3333"},
    {"Sega Dreamcast", "dreamcast", "flycast_libretro.so", ".gdi .cdi .chd .cue .m3u", "1.3333"},
};
#define NSYS ((int)(sizeof SYSTEMS / sizeof SYSTEMS[0]))
#define SHARE_MNT "/share"
#define MAX_ROMS 1024
static char rom_name[MAX_ROMS][96];
static int rom_n, rom_sel, rom_top, sys_sel, sys_top, share_mounted;
static int vis_sys[NSYS], vis_n, sys_pos;   /* Games menu: only systems with at least one game; sys_sel = vis_sys[sys_pos] */
static char status_msg[64];

/* ---- favorites and history ----
 * Both are plain text files on the SHARE partition (SHARE/config/favorites.txt, history.txt), one
 * "<rom folder>/<file name>" per line. Favorites are kept sorted (system, then name); history is
 * newest first and holds the last MAX_HIST distinct games. */
struct recent { int sys; char rom[96]; };
#define MAX_FAV 128
#define MAX_HIST 30
static struct recent fav[MAX_FAV], hist[MAX_HIST];
static int fav_n, hist_n, fav_sel, fav_top, hist_sel, hist_top, lists_loaded;
static int cur_sys = -1;                                /* the game started last (for "restart game") */
static char cur_rom[96];

static int fav_find(int s, const char *rom)
{
    for (int i = 0; i < fav_n; i++)
        if (fav[i].sys == s && !strcmp(fav[i].rom, rom)) return i;
    return -1;
}

static int ext_ok(const char *name, const char *exts)
{
    const char *dot = strrchr(name, '.');
    if (!dot) return 0;
    size_t n = strlen(dot);
    for (const char *p = exts; *p;) {
        while (*p == ' ') p++;
        const char *e = p;
        while (*e && *e != ' ') e++;
        if ((size_t)(e - p) == n && !strncasecmp(dot, p, n)) return 1;
        p = e;
    }
    return 0;
}

static int name_cmp(const void *a, const void *b) { return strcasecmp(a, b); }

/* FAT, exFAT, and some FUSE filesystems report DT_UNKNOWN for every entry.
 * Treating every non-DT_DIR entry as a ROM then exposes directories as games.
 * Resolve unknown/symlink types against the directory instead. */
static int rom_entry_is_file(DIR *d, const struct dirent *e)
{
    if (e->d_type == DT_REG) return 1;
    if (e->d_type == DT_DIR) return 0;
    struct stat st;
    return fstatat(dirfd(d), e->d_name, &st, 0) == 0 && S_ISREG(st.st_mode);
}

__attribute__((unused)) static void scan_roms(int s)
{
    char path[128];
    rom_n = rom_sel = rom_top = 0;
    snprintf(path, sizeof path, SHARE_MNT "/roms/%s", SYSTEMS[s].dir);
    DIR *d = opendir(path);
    if (!d) return;
    struct dirent *e;
    while ((e = readdir(d)) && rom_n < MAX_ROMS) {
        if (e->d_name[0] == '.' || strlen(e->d_name) >= sizeof rom_name[0]) continue;
        if (!rom_entry_is_file(d, e) || !ext_ok(e->d_name, SYSTEMS[s].exts)) continue;
        strcpy(rom_name[rom_n++], e->d_name);
    }
    closedir(d);
    qsort(rom_name, (size_t)rom_n, sizeof rom_name[0], name_cmp);
}

/* does /share/roms/<dir> hold at least one game this system can run? */
__attribute__((unused)) static int sys_has_roms(int s)
{
    char path[128];
    snprintf(path, sizeof path, SHARE_MNT "/roms/%s", SYSTEMS[s].dir);
    DIR *d = opendir(path);
    if (!d) return 0;
    struct dirent *e;
    int found = 0;
    while (!found && (e = readdir(d)))
        found = e->d_name[0] != '.' && rom_entry_is_file(d, e) && ext_ok(e->d_name, SYSTEMS[s].exts);
    closedir(d);
    return found;
}

/* rebuild the list of systems to show; keeps the cursor on the same system when it is still there */
__attribute__((unused)) static void sys_refresh(void)
{
    int keep = vis_n ? vis_sys[sys_pos] : -1;
    vis_n = 0;
    sys_pos = 0;
    for (int i = 0; i < NSYS; i++) {
        if (!share_mounted || !sys_has_roms(i)) continue;
        if (i == keep) sys_pos = vis_n;
        vis_sys[vis_n++] = i;
    }
    if (vis_n) sys_sel = vis_sys[sys_pos];
    sys_top = 0;
}

static int bat_pct = -1, bat_chg;                       /* -1 = no battery found */
static int bat_w;                                       /* width of the drawn indicator, 0 if none */
static long bat_t = -100000;

static int read_sysfs(const char *dir, const char *name, char *out, size_t n)
{
    char path[256];
    snprintf(path, sizeof path, "/sys/class/power_supply/%s/%s", dir, name);
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    ssize_t r = read(fd, out, n - 1);
    close(fd);
    if (r <= 0) return -1;
    out[r] = 0;
    out[strcspn(out, "\r\n")] = 0;
    return 0;
}

static void battery_poll(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    long t = ts.tv_sec * 1000L + ts.tv_nsec / 1000000L;
    if (t - bat_t < 5000) return;
    bat_t = t;
    bat_pct = -1;
    bat_w = 0;
    DIR *d = opendir("/sys/class/power_supply");
    if (!d) return;
    struct dirent *e;
    while ((e = readdir(d))) {
        char v[32];
        if (e->d_name[0] == '.') continue;
        if (read_sysfs(e->d_name, "type", v, sizeof v) < 0 || strcasecmp(v, "Battery")) continue;
        /* skip peripheral batteries (gamepads, mice) and empty battery slots */
        if (read_sysfs(e->d_name, "scope", v, sizeof v) == 0 && !strcasecmp(v, "Device")) continue;
        if (read_sysfs(e->d_name, "present", v, sizeof v) == 0 && !strcmp(v, "0")) continue;
        if (read_sysfs(e->d_name, "capacity", v, sizeof v) < 0) continue;
        char *end;
        long pct = strtol(v, &end, 10);
        if (end == v || *end) continue;                  /* not a number: don't show it as 0 % */
        bat_pct = pct < 0 ? 0 : pct > 100 ? 100 : (int)pct;
        bat_chg = read_sysfs(e->d_name, "status", v, sizeof v) == 0 &&
                  (!strcasecmp(v, "Charging") || !strcasecmp(v, "Full"));
        break;
    }
    closedir(d);
    if (bat_pct >= 0) {
        int sc = LH / 240 > 1 ? LH / 240 : 1;
        char c[8];
        snprintf(c, sizeof c, "%d%%", bat_pct);
        bat_w = ftext_w(FT_SMALL, c) + 3 * sc + 12 * sc + 2 * sc;
    }
}

/* ---- list screens ----
 * One look for every list: a title, rounded rows in a centred column, one highlight that glides to the
 * selected row, a scrollbar when the list is longer than the screen, key hints at the bottom. Rows come
 * from a callback so a row can carry a value (shown right-aligned), a switch, a chevron or a star. */
enum { RK_PLAIN, RK_CHEV, RK_SWITCH, RK_STAR };
struct row { char label[96]; char value[48]; int kind, on; };
typedef void (*rowfn)(int, struct row *);
struct lanim { float pos, top, knob[8]; int init, lsel; double st; };
static struct lanim lanim[16];                          /* per screen id: highlight row, first visible row, switch knobs */


/* ---- optional local game cover art ----
 * Artwork is supplied by the user; the launcher never downloads or scrapes it.
 * Put an image at either of:
 *   /share/boxart/<system-folder>/<exact-rom-filename>.<ext>
 *   /share/boxart/<system-folder>/<rom-filename-without-extension>.<ext>
 * <ext> is any of png jpg jpeg bmp gif tga, whatever the size or colour depth. The image is decoded once,
 * scaled down to fit the panel (keeping its aspect ratio) and cached until another game is selected. */
#define STBI_NO_HDR
#define STBI_NO_LINEAR
#define STBI_NO_PSD
#define STBI_NO_PIC
#define STBI_NO_PNM
#define STB_IMAGE_IMPLEMENTATION
#include "stb_image.h"

#define COVER_MAX_PIXELS (40L * 1000 * 1000)    /* refuse to decode anything bigger (4 bytes/px of RAM) */

static unsigned char *cover_px;                  /* scaled RGB, cover_w * cover_h * 3 */
static int cover_w, cover_h, cover_state;        /* state: 0 none found, 1 ok, 2 unreadable, 3 too large */
static char cover_key[640];

static const char *const COVER_EXT[] = {"png", "jpg", "jpeg", "bmp", "gif", "tga", 0};

static FILE *cover_open(const char *dir, const char *rom)
{
    char path[640], stem[128];
    snprintf(stem, sizeof stem, "%s", rom);
    char *dot = strrchr(stem, '.');
    if (dot && dot != stem) *dot = 0; else stem[0] = 0;
    for (int pass = 0; pass < 2; pass++) {
        const char *base = pass ? stem : rom;
        if (!*base) continue;
        for (int i = 0; COVER_EXT[i]; i++) {
            snprintf(path, sizeof path, SHARE_MNT "/boxart/%s/%s.%s", dir, base, COVER_EXT[i]);
            FILE *fp = fopen(path, "rb");
            if (!fp) {                                   /* also accept .PNG, .JPG ... */
                char up[8]; int k = 0;
                for (; COVER_EXT[i][k] && k < 7; k++) up[k] = (char)toupper((unsigned char)COVER_EXT[i][k]);
                up[k] = 0;
                snprintf(path, sizeof path, SHARE_MNT "/boxart/%s/%s.%s", dir, base, up);
                fp = fopen(path, "rb");
            }
            if (fp) return fp;
        }
    }
    return NULL;
}

/* decode + box-filter downscale into the cache; never upscales past 4x so tiny art stays crisp-ish */
static void cover_load(const char *dir, const char *rom, int box_w, int box_h, rgb bg)
{
    free(cover_px); cover_px = NULL; cover_w = cover_h = 0; cover_state = 0;
    FILE *fp = cover_open(dir, rom);
    if (!fp) return;
    int iw, ih, n;
    if (!stbi_info_from_file(fp, &iw, &ih, &n) || iw <= 0 || ih <= 0) { fclose(fp); cover_state = 2; return; }
    if ((long long)iw * ih > COVER_MAX_PIXELS) { fclose(fp); cover_state = 3; return; }
    rewind(fp);
    unsigned char *src = stbi_load_from_file(fp, &iw, &ih, &n, 4);
    fclose(fp);
    if (!src) { cover_state = 2; return; }

    int dw = box_w, dh = (int)((long long)box_w * ih / iw);
    if (dh > box_h) { dh = box_h; dw = (int)((long long)box_h * iw / ih); }
    if (dw > iw * 4) dw = iw * 4;
    if (dh > ih * 4) dh = ih * 4;
    if (dw < 1) dw = 1;
    if (dh < 1) dh = 1;
    cover_px = malloc((size_t)dw * dh * 3);
    if (!cover_px) { stbi_image_free(src); cover_state = 2; return; }
    for (int y = 0; y < dh; y++) {
        int y0 = (int)((long long)y * ih / dh), y1 = (int)((long long)(y + 1) * ih / dh);
        if (y1 <= y0) y1 = y0 + 1;
        for (int x = 0; x < dw; x++) {
            int x0 = (int)((long long)x * iw / dw), x1 = (int)((long long)(x + 1) * iw / dw);
            if (x1 <= x0) x1 = x0 + 1;
            unsigned long r = 0, g = 0, b = 0, cnt = 0;
            for (int sy = y0; sy < y1 && sy < ih; sy++) {
                const unsigned char *p = src + ((size_t)sy * iw + x0) * 4;
                for (int sx = x0; sx < x1 && sx < iw; sx++, p += 4) {
                    unsigned a = p[3];                  /* composite transparency over the card colour */
                    r += (p[0] * a + bg.r * (255 - a)) / 255;
                    g += (p[1] * a + bg.g * (255 - a)) / 255;
                    b += (p[2] * a + bg.b * (255 - a)) / 255;
                    cnt++;
                }
            }
            if (!cnt) cnt = 1;
            unsigned char *q = cover_px + ((size_t)y * dw + x) * 3;
            q[0] = (unsigned char)(r / cnt); q[1] = (unsigned char)(g / cnt); q[2] = (unsigned char)(b / cnt);
        }
    }
    stbi_image_free(src);
    cover_w = dw; cover_h = dh; cover_state = 1;
}

static void draw_game_cover(void)
{
    if (rom_sel < 0 || rom_sel >= rom_n || sys_sel < 0 || sys_sel >= NSYS)
        return;

    int box_w = LW * 25 / 100, box_h = LH * 46 / 100;
    int bx = LW - STATUS_X - box_w - 4, by = HDR_H + LH * 40 / 1000;
    if (box_w < 40) box_w = 40;
    if (box_h < 50) box_h = 50;
    int bd = LH >= 600 ? 3 : 2;
    rgb pbg = bg_at(by + box_h / 2);
    rrect(bx - bd + 3, by - bd + 3, box_w + 2 * bd, box_h + 2 * bd, 4, mixc(C_BG, RGB(0, 0, 0), 0.4f), pbg);   /* hard shadow */
    rrect(bx - bd, by - bd, box_w + 2 * bd, box_h + 2 * bd, 4, C_LINE, pbg);
    rrect(bx, by, box_w, box_h, 2, C_CARD, C_LINE);

    char key[640];
    snprintf(key, sizeof key, "%s/%s/%dx%d", SYSTEMS[sys_sel].dir, rom_name[rom_sel], box_w, box_h);
    if (strcmp(key, cover_key) != 0) {
        cover_load(SYSTEMS[sys_sel].dir, rom_name[rom_sel], box_w, box_h, C_CARD);
        snprintf(cover_key, sizeof cover_key, "%s", key);
    }
    if (cover_state != 1) {
        const char *msg = cover_state == 0 ? "No cover art" : cover_state == 3 ? "Image too large" : "Unsupported image";
        ftext_c(FT_SMALL, bx + box_w / 2, by + box_h / 2, msg, C_DIM, C_CARD);
        return;
    }
    int dx = bx + (box_w - cover_w) / 2, dy = by + (box_h - cover_h) / 2;
    for (int y = 0; y < cover_h; y++) {
        const unsigned char *p = cover_px + (size_t)y * cover_w * 3;
        for (int x = 0; x < cover_w; x++, p += 3)
            fill_rect(dx + x, dy + y, 1, 1, RGB(p[0], p[1], p[2]));
    }
}

static void draw_list(int id, const char *title, int n, int sel, int *top, rowfn rf, const char *empty, const char *hint)
{
    struct lanim *la = &lanim[id & 15];
    draw_title(title);

    int sbw = LH * 6 / 720 > 3 ? LH * 6 / 720 : 3;
    int x0 = STATUS_X;
    int w = id == SC_ROMS ? LW * 56 / 100 : LW - 2 * x0 - sbw * 3;
    int y0 = HDR_H + LH * 24 / 1000, rh = LH * 75 / 1000, pitch = rh, rad = rh / 9 > 3 ? rh / 9 : 3, pad = rh * 40 / 100;
    int rows = (FTR_Y - LH * 22 / 1000 - y0) / pitch;
    if (rows < 1) rows = 1;
    int bd = LH >= 600 ? 2 : 1;

    if (n == 0) {
        ftext_c(FT_BODY, LW / 2, LH / 2, empty, C_DIM, bg_at(LH / 2));
    } else {
        if (sel < *top) *top = sel;
        if (sel >= *top + rows) *top = sel - rows + 1;
        if (*top > n - rows) *top = n - rows;
        if (*top < 0) *top = 0;
        if (!la->init || ui_snap) {
            la->pos = (float)sel; la->top = (float)*top; la->init = 1;
            for (int j = 0; j < 8; j++) la->knob[j] = -1.0f;        /* switches start in their current state */
        }
        if (la->lsel != sel) { la->lsel = sel; la->st = anim_time(); }
    la->pos = follow(la->pos, (float)sel, 22.0f);
        la->top = follow(la->top, (float)*top, 16.0f);

        CL0 = y0;                                       /* rows scroll under the edges of this band */
        CL1 = y0 + rows * pitch;
        int first = (int)floorf(la->top), last = (int)ceilf(la->top) + rows;
        if (last > n - 1) last = n - 1;
        int g0 = GX;
        float age = (float)(anim_time() - ui_enter_t);
        for (int i = first; i <= last; i++) {           /* striped rows, sliding in one after another on entry */
            int y = y0 + (int)((i - la->top) * pitch + 0.5f);
            float pe = ease_out((age - (i - (int)la->top) * 0.035f) / 0.24f);
            if (pe < 1.0f) ui_busy = 1;
            GX = g0 + (int)((1.0f - pe) * LW * 0.05f);
            if (i & 1) fill_rect(x0, y, w, rh - 1, C_STRIPE);
        }
        GX = g0;
        int hy = y0 + (int)((la->pos - la->top) * pitch + 0.5f);
        rgb hbg = bg_at(hy + rh / 2);
        CL0 = y0 - 4; CL1 = y0 + rows * pitch + 4;
        rrect(x0 + 3, hy + 3, w, rh - 1, rad, mixc(C_BG, RGB(0, 0, 0), 0.35f), hbg);              /* hard shadow */
        rrect(x0, hy, w, rh - 1, rad, C_RING, hbg);                                                /* light border */
        rrect(x0 + bd, hy + bd, w - 2 * bd, rh - 1 - 2 * bd, rad > bd ? rad - bd : 1, C_SEL, C_RING);
        fill_rect(x0 + rad + 2, hy + bd + 2, w - 2 * rad - 4, 1, mixc(C_RING, C_SEL, 0.55f));     /* top gloss */
        CL0 = y0; CL1 = y0 + rows * pitch;
        for (int i = first; i <= last; i++) {           /* content, colours follow how much of the highlight is on the row */
            int y = y0 + (int)((i - la->top) * pitch + 0.5f), cy = y + rh / 2;
            float t = 1.0f - fabsf((float)i - la->pos);
            if (t < 0) t = 0;
            rgb base = (i & 1) ? C_STRIPE : bg_at(cy);
            float pe = ease_out((age - (i - (int)la->top) * 0.035f) / 0.24f);
            GX = g0 + (int)((1.0f - pe) * LW * 0.05f);
            rgb fill = mixc(C_SEL, base, t), fg = mixc(mixc(C_SEL_FG, C_DIM, t), fill, pe), dim = mixc(mixc(C_SEL_DIM, C_MUTE, t), fill, pe);
            struct row r;
            memset(&r, 0, sizeof r);
            rf(i, &r);
            int xr = x0 + w - pad;
            if (r.kind == RK_SWITCH) {
                int sw = rh * 105 / 100, sh = rh * 52 / 100;
                float *k = &la->knob[i & 7];
                if (*k < 0) *k = (float)r.on;
                *k = follow(*k, (float)r.on, 20.0f);
                draw_switch(xr - sw, cy, sw, sh, *k, mixc(C_LINE, C_TRACK_BAR, t), fill);
                xr -= sw + pad / 2;
            } else if (r.kind == RK_CHEV) {
                int cs = rh * 30 / 100;
                chev(xr - cs / 2, cy, cs, 1, dim, fill);
                xr -= cs + pad / 2;
            } else if (r.kind == RK_STAR) {
                int ss = rh * 46 / 100;
                icon(I_STAR, xr - ss / 2, cy, ss, C_RING, fill);
                xr -= ss + pad / 2;
            }
            int vw = 0;
            if (r.value[0]) {
                fit_text(r.value, sizeof r.value, FT_SMALL, w * 40 / 100);
                vw = ftext_w(FT_SMALL, r.value);
                ftext_r(FT_SMALL, xr, cy, r.value, dim, fill);
            }
            int avail = xr - vw - (vw ? pad : 0) - (x0 + pad), lw = ftext_w(FT_BODY, r.label);
            if (i == sel && lw > avail && anim_time() - la->st > 0.9) {       /* long name: it scrolls like Xenon's marquee */
                int over = lw - avail + 16;
                float a = (float)(anim_time() - la->st - 0.9) * 55.0f, o = fmodf(a, (float)(over + 60));
                if (o > over) o = (float)over;
                CXL = GX + x0 + pad; CXR = GX + x0 + pad + avail;
                ftext_l(FT_BODY, x0 + pad - (int)o, cy, r.label, fg, fill);
                CXL = 0; CXR = 1 << 20;
                ui_busy = 1;
            } else {
                if (i == sel && lw > avail) ui_busy = 1;                       /* waiting to start scrolling */
                fit_text(r.label, sizeof r.label, FT_BODY, avail);
                ftext_l(FT_BODY, x0 + pad, cy, r.label, fg, fill);
            }
        }
        GX = g0;
        CL0 = 0;
        CL1 = 1 << 20;

        if (n > rows) {                                 /* scrollbar */
            int bx = x0 + w + sbw * 2 - (id == SC_ROMS ? sbw : 0), bh = rows * pitch - 1;
            int th = bh * rows / n;
            if (th < sbw * 4) th = sbw * 4;
            float f = n > rows ? la->top / (float)(n - rows) : 0;
            rrect(bx, y0, sbw, bh, sbw / 2, C_STRIPE, bg_at(y0 + bh / 2));
            rrect(bx, y0 + (int)((bh - th) * f + 0.5f), sbw, th, sbw / 2, C_RING, C_STRIPE);
            char c[40];
            snprintf(c, sizeof c, "%d / %d", sel + 1, n);
            ftext_r(FT_SMALL, LW - STATUS_X, FOOT_CY, c, C_MUTE, mixc(C_BG, C_BG_TOP, 0.35f));
        }
    }
    if (status_msg[0]) draw_toast(STATUS_CY, status_msg);          /* header centre, between the clock and the battery */
    draw_hints(STATUS_X, FOOT_CY, hint);
}

/* On-screen input/serial debug block. Off by default; build with -DRGOS_DIAG to bring it back. */
static void draw_diag(void)
{
#ifndef RGOS_DIAG
    return;
#else
    char line[200];
    int y = LH - 7 * 2 - 12, nl = 0;
    struct { int y; char t[200]; } out[6];

    int n = snprintf(line, sizeof line, "%s  FB %.40s  PAD L:%.15s R:%.15s PWR %d %.24s", DEV_NAME,
                     fb_note[0] ? fb_note : "?", pad_dev[0] + 5, pad_dev[1] + 5, npwr, cfg_note);
    snprintf(out[nl++].t, 200, "%s", line);

    n = snprintf(line, sizeof line, "SERIAL:");
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0 && n < 150)
            n += snprintf(line + n, sizeof line - n, " %s:%c", ports[i].name,
                          "MCLR"[ports[i].role]);
    if (n == 7) n += snprintf(line + n, sizeof line - n, " NONE OPEN");
    snprintf(out[nl++].t, 200, "%s", line);

    int shown = 0;
    for (int i = 0; i < nports && shown < 2; i++) {
        if (!ports[i].rx) continue;
        n = snprintf(line, sizeof line, "%s RX %lu  ", ports[i].name, ports[i].rx);
        for (int k = 0; k < ports[i].nlast; k++)
            n += snprintf(line + n, sizeof line - n, "%02X ", ports[i].last[k]);
        snprintf(out[nl++].t, 200, "%s", line);
        shown++;
    }

    n = snprintf(line, sizeof line, "STICK %s INV %c%c%c%c ", (const char *const[]){"BE16", "LE16", "HI8", "LO8", "OFF"}[stick_fmt],
                 stick_inv & 1 ? 'X' : '-', stick_inv & 2 ? 'Y' : '-', stick_inv & 4 ? 'X' : '-', stick_inv & 8 ? 'Y' : '-');
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0 && (ports[i].role == R_PADL || ports[i].role == R_PADR))
            n += snprintf(line + n, sizeof line - n, " %c %d,%d (C %d,%d H %d,%d)", "LR"[ports[i].role == R_PADR],
                          ports[i].sx, ports[i].sy, ports[i].ax[0].c, ports[i].ax[1].c,
                          ports[i].ax[0].half, ports[i].ax[1].half);
    snprintf(out[nl++].t, 200, "%s", line);

    n = 0;
    int nev = 0;
    for (int i = 0; i < MAX_EV; i++) if (ev_fd[i] > 0) nev++;
    n += snprintf(line, sizeof line, "INPUT %d DEV", nev);
    for (int i = 0; i < MAX_EV && n < 150; i++)
        if (ev_fd[i] > 0) n += snprintf(line + n, sizeof line - n, "  E%d %.14s %lu", i, ev_name[i], ev_cnt[i]);
    snprintf(out[nl++].t, 200, "%s", line);

    for (int i = nl - 1; i >= 0; i--, y -= 20) text(16, y, 2, out[i].t, C_DIM);
#endif
}

static void draw_splash(void)
{
    static double t0;
    if (t0 == 0) t0 = anim_time();
    float age = ui_snap ? 5.0f : (float)(anim_time() - t0);
    ui_busy = 1;
    int ty = LH * 40 / 100;
    float fi = ease_out(age / 0.7f);
    rgb tbg = bg_at(ty);
    ftext_c(FT_MARK, LW / 2, ty + (int)((1.0f - fi) * LH * 0.03f), "RG OS", mixc(C_TITLE, tbg, fi), tbg);
    int bw = LW * 22 / 100, bh = LH * 8 / 720 > 4 ? LH * 8 / 720 : 4, by = ty + fcap(FT_MARK) / 2 + LH * 56 / 720;
    rrect(LW / 2 - bw / 2, by, bw, bh, bh / 2, C_TRACK_BAR, bg_at(by));
    int fw = (int)(bw * (splash_prog < 0 ? 0 : splash_prog > 1 ? 1 : splash_prog));
    if (fw > bh) {
        rrect(LW / 2 - bw / 2, by, fw, bh, bh / 2, C_RING, C_TRACK_BAR);
        int sw = bw / 5, sx = LW / 2 - bw / 2 + (int)(fmodf(age * 0.7f, 1.4f) / 1.4f * (fw + sw)) - sw;   /* a sheen runs along the bar */
        CXL = LW / 2 - bw / 2 + bh / 2; CXR = LW / 2 - bw / 2 + fw - bh / 2;
        fill_rect(sx, by, sw, bh, mixc(C_TITLE, C_RING, 0.55f));
        CXL = 0; CXR = 1 << 20;
    }
    char msg[24];
    snprintf(msg, sizeof msg, "Starting%.*s", ((int)(age * 2.5f)) % 4, "...");
    int my = by + bh + LH * 40 / 720;
    ftext_l(FT_SMALL, LW / 2 - ftext_w(FT_SMALL, "Starting...") / 2, my, msg, C_DIM, bg_at(my));
}

/* ---- Settings > General > Timezone ----
 * The list is tzdata.h (generated by tools/gen_tz.py, committed): UTC + every zone of zone.tab. The zone is a POSIX TZ string (works in the static, tzdata-less launcher). The choice is kept in
 * <SHARE>/config/rgos.cfg ("tz=<string>"), so it survives reboots and re-flashing; it is read once
 * the SHARE partition is mounted. Without a saved choice, rgos.tz= on the kernel command line is the
 * default, and without that it is UTC. */
struct tzdef { const char *name, *posix; };
#include "tzdata.h"                                 /* TZS[]: UTC + every IANA zone in zone.tab (tools/gen_tz.py) */
#define NTZ ((int)(sizeof TZS / sizeof TZS[0]))
static char tz_cur[64];                                /* POSIX string in effect ("" = UTC, nothing set) */
static char tz_zone[64];                               /* zone name picked in Settings (many zones share one rule) */
static int tz_sel, tz_top, set_sel, set_top, gen_sel, gen_top, ctl_sel, ctl_top, cust_sel, cust_top, hl_sel, hl_top, tz_loaded, tz_user;   /* tz_user: zone came from Settings */
static int tz_tries __attribute__((unused));            /* mount/load attempts so far (first minute only) */
static const char *cfg_dir = SHARE_MNT "/config";      /* test hook */

static int tz_valid(const char *v)                     /* only characters a POSIX TZ string needs */
{
    size_t n = strlen(v);
    return n > 0 && n < sizeof tz_cur && (isalpha((unsigned char)v[0]) || v[0] == '<') &&   /* not a file path (":x", "/x") */
           strspn(v, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+-:,./<>") == n;
}

static void tz_apply(const char *z)
{
    snprintf(tz_cur, sizeof tz_cur, "%s", z);
    setenv("TZ", z, 1);
    tzset();
}

static int tz_index(void)                              /* table entry in effect, -1 = custom string */
{
    if (!tz_cur[0]) return 0;
    for (int i = 0; i < NTZ; i++)                      /* the zone that was picked, if its rule is still in effect */
        if (tz_zone[0] && !strcmp(TZS[i].name, tz_zone) && !strcmp(TZS[i].posix, tz_cur)) return i;
    for (int i = 0; i < NTZ; i++)
        if (!strcmp(TZS[i].posix, tz_cur)) return i;
    return -1;
}

/*
 * Replace a file on SHARE without ever truncating the previous copy.
 * Verify /share is still a mounted filesystem (not the empty mountpoint
 * directory exposed after an unmount), write a sibling temporary file,
 * fsync its contents, atomically rename it, then fsync the directory entry.
 * Test hooks using a temporary cfg_dir are intentionally allowed off-SHARE.
 */
static int share_path_is_mounted(const char *dir)
{
    struct stat root_st, share_st;
    size_t mount_len = strlen(SHARE_MNT);
    if (strncmp(dir, SHARE_MNT, mount_len) != 0 ||
        (dir[mount_len] != '/' && dir[mount_len] != '\0'))
        return 1;                       /* unit-test/custom storage directory */
    if (stat("/", &root_st) || stat(SHARE_MNT, &share_st)) return 0;
    return root_st.st_dev != share_st.st_dev;
}

static int share_atomic_write(const char *dir, const char *name,
                              const void *data, size_t len, mode_t mode)
{
    char tmp[256];
    int dfd = -1, fd = -1, rc = -1;
    if (!share_path_is_mounted(dir)) { errno = ENODEV; return -1; }
    if (mkdir(dir, 0777) && errno != EEXIST) return -1;
    dfd = open(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dfd < 0) return -1;
    if (snprintf(tmp, sizeof tmp, ".%s.tmp", name) >= (int)sizeof tmp) {
        errno = ENAMETOOLONG; goto out;
    }
    fd = openat(dfd, tmp, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | O_NOFOLLOW, mode);
    if (fd < 0) goto out;
    if (fchmod(fd, mode)) goto out;
    const unsigned char *p = data;
    size_t left = len;
    while (left) {
        ssize_t n = write(fd, p, left);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) goto out;
        p += n; left -= (size_t)n;
    }
    if (fsync(fd)) goto out;
    if (close(fd)) { fd = -1; goto out; }
    fd = -1;
    if (!share_path_is_mounted(dir)) { errno = ENODEV; goto out; }
    if (renameat(dfd, tmp, dfd, name)) goto out;
    if (fsync(dfd)) goto out;
    rc = 0;
out:
    {
        int saved = errno;
        if (fd >= 0) close(fd);
        if (rc && dfd >= 0) unlinkat(dfd, tmp, 0);
        if (dfd >= 0) close(dfd);
        errno = saved;
    }
    return rc;
}

/* rgos.cfg holds every saved setting: tz=, zone= (only once a zone was picked), flipx=, flipy=, clock12=, brightness=, theme=, ledcolor=, ledsplit=, ledcolorr=, ledfollow=, homestyle=0 (Dock), homecols=, homehide=, homeorder= (the last six only when not the default) */
static int cfg_write(const char *z)                    /* z = zone to store, NULL = none; 0 = stored on SHARE, -1 = not */
{
    char b[2048];
    if (!share_mounted || !share_path_is_mounted(cfg_dir)) return -1;
    int n = z ? snprintf(b, sizeof b, "tz=%s\nzone=%s\n", z, tz_zone) : 0;
    if (n < 0 || (size_t)n >= sizeof b) return -1;
#define CFG_APPEND(...) do { int _k = snprintf(b + n, sizeof b - (size_t)n, __VA_ARGS__); \
    if (_k < 0 || (size_t)_k >= sizeof b - (size_t)n) return -1; n += _k; } while (0)
    CFG_APPEND("flipx=%d\nflipy=%d\nclock12=%d\n", flip_x, flip_y, clock12);
    if (bright) CFG_APPEND("brightness=%d\n", bright);
    if (theme) CFG_APPEND("theme=%d\n", theme);
    if (led_color) CFG_APPEND("ledcolor=%d\n", led_color);
    if (led_follow) CFG_APPEND("ledfollow=1\n");
    if (led_split) CFG_APPEND("ledsplit=1\nledcolorr=%d\n", led_color_r);
    if (!home_classic) CFG_APPEND("homestyle=0\n");       /* Original is the default: only Dock is stored */
    if (home_cols != HOME_COLS_DEF) CFG_APPEND("homecols=%d\n", home_cols);
    if (home_hidden) CFG_APPEND("homehide=%u\n", home_hidden);
    {
        int moved = 0;
        for (int i = 0; i < NBTN; i++) if (home_order[i] != i) moved = 1;
        if (moved) {
            CFG_APPEND("homeorder=");
            for (int i = 0; i < NBTN; i++) CFG_APPEND("%d", home_order[i]);
            CFG_APPEND("\n");
        }
    }
    CFG_APPEND("inputmapped=%d\nevmap=", mapper_done);
    for (int i = 0; i < 14; i++) CFG_APPEND("%s%d", i ? "," : "", evmap[i]);
    CFG_APPEND("\nevmenu=%d", ev_menu_key);
    CFG_APPEND("\nevaxes=");
    for (int i = 0; i < 4; i++) CFG_APPEND("%s%d:%d", i ? "," : "", ev_axis_map[i], ev_axis_sign[i]);
    CFG_APPEND("\nuartmap=");
    for (int i = 0; i < 14; i++) CFG_APPEND("%s%d:%d", i ? "," : "", uart_role_map[i], uart_bit_map[i]);
    CFG_APPEND("\n");
    CFG_APPEND("uartaxes=");
    for (int i = 0; i < 4; i++) CFG_APPEND("%s%d:%d:%d", i ? "," : "", uart_axis_role[i], uart_axis_index[i], uart_axis_sign[i]);
    CFG_APPEND("\n");
#undef CFG_APPEND
    if (share_atomic_write(cfg_dir, "rgos.cfg", b, (size_t)n, 0666)) return -1;
    return 0;
}

__attribute__((unused)) static int tz_save(const char *z) { return cfg_write(z); }

__attribute__((unused)) static void tz_load(void)           /* SHARE is mounted: pick up the saved zone, if any */
{
    char path[160], line[96];
    tz_loaded = 1;
    tz_zone[0] = 0;
    snprintf(path, sizeof path, "%s/rgos.cfg", cfg_dir);
    FILE *f = fopen(path, "r");
    if (!f) return;
    while (fgets(line, sizeof line, f)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!strncmp(line, "tz=", 3) && tz_valid(line + 3)) { tz_apply(line + 3); tz_user = 1; }
        else if (!strncmp(line, "flipx=", 6)) flip_x = line[6] == '1';
        else if (!strncmp(line, "flipy=", 6)) flip_y = line[6] == '1';
        else if (!strncmp(line, "clock12=", 8)) clock12 = line[8] == '1';
        else if (!strncmp(line, "theme=", 6)) theme_apply(atoi(line + 6));   /* out of range = the default */
        else if (!strncmp(line, "ledcolor=", 9)) {
            int v = atoi(line + 9);
            led_color = v > 0 && v < NLEDS ? v : 0;               /* out of range = the default */
#if !defined(RGOS_EVDEV_PAD)
            led_dirty = 1;                                        /* the main loop writes it to the LEDs */
#endif
        } else if (!strncmp(line, "ledsplit=", 9)) {
#if !defined(RGOS_EVDEV_PAD)
            led_split = line[9] == '1';
            led_dirty = 1;
#endif
        } else if (!strncmp(line, "ledfollow=", 10)) {
#if !defined(RGOS_EVDEV_PAD)
            led_follow = line[10] == '1';
            led_dirty = 1;
#endif
        } else if (!strncmp(line, "ledcolorr=", 10)) {
            int v = atoi(line + 10);
            led_color_r = v > 0 && v < NLEDS ? v : 0;
        } else if (!strncmp(line, "homestyle=", 10)) {
            home_classic = atoi(line + 10) != 0;           /* 0 = Dock; 1 (older configs) or anything else = Original */
        } else if (!strncmp(line, "homecols=", 9)) {
            int v = atoi(line + 9);
            if (v >= HOME_COLS_MIN && v <= HOME_COLS_MAX) home_cols = v;
        } else if (!strncmp(line, "homehide=", 9)) {
            home_hidden = (unsigned)strtoul(line + 9, NULL, 10) & ((1u << NBTN) - 1) & ~(1u << HB_SETTINGS);   /* Settings always stays */
        } else if (!strncmp(line, "homeorder=", 10)) {
            int o[NBTN], seen = 0, ok = strlen(line + 10) == NBTN;
            for (int i = 0; ok && i < NBTN; i++) {
                o[i] = line[10 + i] - '0';
                if (o[i] < 0 || o[i] >= NBTN || (seen >> o[i] & 1)) ok = 0; else seen |= 1 << o[i];
            }
            if (ok) memcpy(home_order, o, sizeof home_order);
        }
        else if (!strncmp(line, "brightness=", 11)) {
            int v = atoi(line + 11);
            if (v >= BRIGHT_STEP && v <= 100) { bright = v; bl_apply(); }   /* restore the saved level at boot */
        }
        else if (!strncmp(line, "zone=", 5) && strlen(line + 5) < sizeof tz_zone) strcpy(tz_zone, line + 5);
        else if (!strncmp(line, "inputmapped=", 12)) mapper_done = line[12] == '1';
        else if (!strncmp(line, "evmap=", 6)) {
            char tmp[256]; snprintf(tmp, sizeof tmp, "%s", line + 6); int vals[14], n = 0; char *save = NULL;
            for (char *t = strtok_r(tmp, ",", &save); t && n < 14; t = strtok_r(NULL, ",", &save)) vals[n++] = atoi(t);
            if (n == 14) for (int i = 0; i < 14; i++) if (vals[i] > 0 && vals[i] <= KEY_MAX) evmap[i] = vals[i];
        } else if (!strncmp(line, "evmenu=", 7)) {
            int v = atoi(line + 7);
            if (v > 0 && v <= KEY_MAX) ev_menu_key = v;
        } else if (!strncmp(line, "evaxes=", 7)) {
            char tmp[128]; snprintf(tmp, sizeof tmp, "%s", line + 7); int codes[4], signs[4], n = 0; char *save = NULL;
            for (char *t = strtok_r(tmp, ",", &save); t && n < 4; t = strtok_r(NULL, ",", &save)) { int c, sg; if (sscanf(t, "%d:%d", &c, &sg) != 2 || c < 0 || c >= ABS_CNT || (sg != 1 && sg != -1)) break; codes[n] = c; signs[n++] = sg; }
            if (n == 4) for (int i = 0; i < 4; i++) { ev_axis_map[i] = codes[i]; ev_axis_sign[i] = signs[i]; }
        } else if (!strncmp(line, "uartmap=", 8)) {
            char tmp[256]; snprintf(tmp, sizeof tmp, "%s", line + 8); int roles[14], bits[14], n = 0; char *save = NULL;
            for (char *t = strtok_r(tmp, ",", &save); t && n < 14; t = strtok_r(NULL, ",", &save)) { int r, b; if (sscanf(t, "%d:%d", &r, &b) != 2 || (r != R_PADL && r != R_PADR) || b < 0 || b > 7) break; roles[n] = r; bits[n++] = b; }
            if (n == 14) for (int i = 0; i < 14; i++) { uart_role_map[i] = roles[i]; uart_bit_map[i] = bits[i]; }
        } else if (!strncmp(line, "uartaxes=", 9)) {
            char tmp[128]; snprintf(tmp, sizeof tmp, "%s", line + 9);
            int roles[4], axes[4], signs[4], n = 0; char *save = NULL;
            for (char *t = strtok_r(tmp, ",", &save); t && n < 4; t = strtok_r(NULL, ",", &save)) {
                int r, a, sg;
                if (sscanf(t, "%d:%d:%d", &r, &a, &sg) != 3 ||
                    (r != R_PADL && r != R_PADR) || (a != 0 && a != 1) || (sg != 1 && sg != -1)) break;
                roles[n] = r; axes[n] = a; signs[n++] = sg;
            }
            if (n == 4) for (int i = 0; i < 4; i++) {
                uart_axis_role[i] = roles[i]; uart_axis_index[i] = axes[i]; uart_axis_sign[i] = signs[i];
            }
        }
    }
    fclose(f);
    home_rebuild();
}

__attribute__((unused)) static void tz_choose(int i)        /* picker: use and store TZS[i] */
{
    tz_apply(TZS[i].posix);
    snprintf(tz_zone, sizeof tz_zone, "%s", TZS[i].name);
    tz_user = 1;
    snprintf(status_msg, sizeof status_msg, tz_save(TZS[i].posix) == 0 ? "Timezone saved" :
             "Not saved (no SHARE partition): this session only");
}

/* ---- favorites / history: storage and labels ---- */
__attribute__((unused)) static int list_save(const char *file, const struct recent *a, int n)   /* 0 = stored, -1 = not */
{
    char data[MAX_FAV * 128];                              /* a full list: system folder + rom name per line */
    size_t used = 0;
    if (!share_mounted || !share_path_is_mounted(cfg_dir)) return -1;
    for (int i = 0; i < n; i++) {
        int k = snprintf(data + used, sizeof data - used, "%s/%s\n",
                         SYSTEMS[a[i].sys].dir, a[i].rom);
        if (k < 0 || (size_t)k >= sizeof data - used) return -1;
        used += (size_t)k;
    }
    return share_atomic_write(cfg_dir, file, data, used, 0666);
}

__attribute__((unused)) static int list_load(const char *file, struct recent *a, int max)
{
    char path[160], line[160];
    int n = 0;
    snprintf(path, sizeof path, "%s/%s", cfg_dir, file);
    FILE *f = fopen(path, "r");
    if (!f) return 0;
    while (n < max && fgets(line, sizeof line, f)) {
        line[strcspn(line, "\r\n")] = 0;
        char *sl = strchr(line, '/');
        if (!sl || !sl[1] || strlen(sl + 1) >= sizeof a[0].rom) continue;
        *sl = 0;
        int s = -1;
        for (int i = 0; i < NSYS; i++) if (!strcmp(SYSTEMS[i].dir, line)) s = i;
        if (s < 0) continue;                                   /* system no longer supported */
        int dup = 0;
        for (int i = 0; i < n; i++) if (a[i].sys == s && !strcmp(a[i].rom, sl + 1)) dup = 1;
        if (dup) continue;
        a[n].sys = s;
        strcpy(a[n].rom, sl + 1);
        n++;
    }
    fclose(f);
    return n;
}

static int fav_cmp(const void *a, const void *b)
{
    const struct recent *x = a, *y = b;
    return x->sys != y->sys ? x->sys - y->sys : strcasecmp(x->rom, y->rom);
}

__attribute__((unused)) static void lists_load(void)           /* once SHARE is mounted */
{
    if (lists_loaded || !share_mounted) return;
    lists_loaded = 1;
    fav_n = list_load("favorites.txt", fav, MAX_FAV);
    hist_n = list_load("history.txt", hist, MAX_HIST);
    qsort(fav, (size_t)fav_n, sizeof fav[0], fav_cmp);
}

static int entry_exists(const struct recent *e)
{
    char path[256];
    snprintf(path, sizeof path, SHARE_MNT "/roms/%s/%s", SYSTEMS[e->sys].dir, e->rom);
    return access(path, F_OK) == 0;
}

static int prune(struct recent *a, int *n)                     /* drop games whose file is gone */
{
    int w = 0;
    for (int i = 0; i < *n; i++) if (entry_exists(&a[i])) a[w++] = a[i];
    int removed = *n - w;
    *n = w;
    return removed;
}

__attribute__((unused)) static void lists_prune(void)
{
    if (prune(fav, &fav_n)) list_save("favorites.txt", fav, fav_n);
    if (prune(hist, &hist_n)) list_save("history.txt", hist, hist_n);
}

__attribute__((unused)) static void fav_toggle(int s, const char *rom)
{
    if (!share_mounted) { snprintf(status_msg, sizeof status_msg, "SHARE partition not mounted"); return; }
    lists_load();
    int i = fav_find(s, rom);
    if (i >= 0) {
        memmove(&fav[i], &fav[i + 1], (size_t)(fav_n - i - 1) * sizeof fav[0]);
        fav_n--;
        snprintf(status_msg, sizeof status_msg, "Removed from favorites");
    } else {
        if (fav_n >= MAX_FAV) { snprintf(status_msg, sizeof status_msg, "Favorites full"); return; }
        fav[fav_n].sys = s;
        snprintf(fav[fav_n].rom, sizeof fav[fav_n].rom, "%s", rom);
        fav_n++;
        qsort(fav, (size_t)fav_n, sizeof fav[0], fav_cmp);
        snprintf(status_msg, sizeof status_msg, "Added to favorites");
    }
    if (list_save("favorites.txt", fav, fav_n) < 0)
        snprintf(status_msg, sizeof status_msg, "Could not save favorites");
}

__attribute__((unused)) static void hist_add(int s, const char *rom)   /* a game was started: it goes to the top */
{
    if (!share_mounted) return;
    lists_load();
    struct recent e;
    e.sys = s;
    snprintf(e.rom, sizeof e.rom, "%s", rom);                  /* copy first: rom may point into hist[] */
    int i;
    for (i = 0; i < hist_n; i++) if (hist[i].sys == s && !strcmp(hist[i].rom, e.rom)) break;
    if (i == hist_n) { if (hist_n < MAX_HIST) hist_n++; i = hist_n - 1; }   /* new: the oldest entry falls off */
    memmove(&hist[1], &hist[0], (size_t)i * sizeof hist[0]);
    hist[0] = e;
    hist_sel = hist_top = 0;
    list_save("history.txt", hist, hist_n);
}

static void set_row(int i, struct row *r)
{
    snprintf(r->label, sizeof r->label, i == 0 ? "General" : i == 1 ? "Controller" : i == 2 ? "Customizability" :
             i == 3 ? "Connectivity" : "Scraper");
    r->kind = RK_CHEV;
}
#if DEV_HAS_STICKS
#define NCTL 4
#else
#define NCTL 1                                         /* no sticks: only "Map controller buttons" */
#endif
#define CTL_ID(i) (DEV_HAS_STICKS ? (i) : 3)           /* visible row -> logical entry (0/1 flip X/Y, 2 recalibrate, 3 mapper) */
static void ctl_row(int i, struct row *r)
{
    if (i == 2) { snprintf(r->label, sizeof r->label, "Recalibrate sticks"); return; }
    if (i == 3) { snprintf(r->label, sizeof r->label, "Map controller buttons"); r->kind = RK_CHEV; return; }
    snprintf(r->label, sizeof r->label, "Flip %s axis", i == 0 ? "X" : "Y");
    r->kind = RK_SWITCH;
    r->on = i == 0 ? flip_x : flip_y;
}
static void ctl_row_vis(int i, struct row *r) { ctl_row(CTL_ID(i), r); }   /* visible row -> entry */
static void gen_row(int i, struct row *r)
{
    if (i == 2) {
        char p[352];
        snprintf(r->label, sizeof r->label, "Brightness");
        if (!bl_find(p, sizeof p)) snprintf(r->value, sizeof r->value, "Not available");
        else if (bright) snprintf(r->value, sizeof r->value, "%d%%", bright);
        else snprintf(r->value, sizeof r->value, "Default");
        r->kind = RK_PLAIN;
        return;
    }
    if (i == 1) {
        snprintf(r->label, sizeof r->label, "12-hour clock");
        r->kind = RK_SWITCH;
        r->on = clock12;
        return;
    }
    int t = tz_index();
    snprintf(r->label, sizeof r->label, "Timezone");
    snprintf(r->value, sizeof r->value, "%s", t >= 0 ? TZS[t].name : "Custom");
    r->kind = RK_CHEV;
}
#if defined(RGOS_EVDEV_PAD)
#define NCUST 3
#else
#define NCUST (led_split ? 6 : 5)                /* the right stick has its own row when split */
#endif
static void cust_row(int i, struct row *r)
{
    if (i == 1) { snprintf(r->label, sizeof r->label, "Home layout"); r->kind = RK_CHEV; return; }
#if !defined(RGOS_EVDEV_PAD)
    if (i == NCUST - 1) {
        snprintf(r->label, sizeof r->label, "Match screen colors");
        r->kind = RK_SWITCH;
        r->on = led_follow;
        return;
    }
    if (led_split && i == 3) {
        snprintf(r->label, sizeof r->label, "Right stick LED");
        snprintf(r->value, sizeof r->value, "%s", led_follow ? "Auto" : LEDS[led_color_r].name);
        r->kind = RK_PLAIN;
        return;
    }
    if (i == NCUST - 2) {
        snprintf(r->label, sizeof r->label, "Separate stick colors");
        r->kind = RK_SWITCH;
        r->on = led_split;
        return;
    }
#endif
    if (i == 2) {
        snprintf(r->label, sizeof r->label, led_split ? "Left stick LED" : "Joystick LEDs");
#if defined(RGOS_EVDEV_PAD)
        snprintf(r->value, sizeof r->value, "Not available");     /* the LED rings are a Smart Pro (UART pad) feature */
#else
        snprintf(r->value, sizeof r->value, "%s", led_follow ? "Auto" : LEDS[led_color].name);
#endif
        r->kind = RK_PLAIN;
        return;
    }
    snprintf(r->label, sizeof r->label, "Color scheme");
    snprintf(r->value, sizeof r->value, "%s", THEMES[theme].name);
    r->kind = RK_PLAIN;
}
static void hl_row(int i, struct row *r)                 /* 0 = style, 1 = buttons per row, 2..NBTN+1 = the buttons in order, NBTN+2 = reset */
{
    if (i == 0) {
        snprintf(r->label, sizeof r->label, "Layout style");
        snprintf(r->value, sizeof r->value, "%s", home_classic ? "Original" : "Dock");
        r->kind = RK_PLAIN;
        return;
    }
    i--;
    if (i == 0) {
        snprintf(r->label, sizeof r->label, "Buttons per row");
        snprintf(r->value, sizeof r->value, "%d", home_cols);
        r->kind = RK_PLAIN;
    } else if (i <= NBTN) {
        snprintf(r->label, sizeof r->label, "%s", BTN_LABEL[home_order[i - 1]]);
        r->kind = RK_SWITCH;
        r->on = !(home_hidden >> home_order[i - 1] & 1u);
    } else {
        snprintf(r->label, sizeof r->label, "Reset layout");
    }
}
static void tz_row(int i, struct row *r)
{
    snprintf(r->label, sizeof r->label, "%s", TZS[i].name);
    if (i == tz_index()) snprintf(r->value, sizeof r->value, "Current");
}
static void rom_title(const char *rom, char *b, size_t n)      /* file name without extension */
{
    snprintf(b, n, "%s", rom);
    char *dot = strrchr(b, '.');
    if (dot) *dot = 0;
}
static void sys_row(int i, struct row *r)
{
    snprintf(r->label, sizeof r->label, "%s", SYSTEMS[vis_sys[i]].name);
    r->kind = RK_CHEV;
}
static void rom_row(int i, struct row *r)
{
    rom_title(rom_name[i], r->label, sizeof r->label);
    r->kind = fav_find(sys_sel, rom_name[i]) >= 0 ? RK_STAR : RK_PLAIN;
}
static void recent_row(const struct recent *e, struct row *r)  /* favorites / history: name, then the system on the right */
{
    rom_title(e->rom, r->label, sizeof r->label);
    snprintf(r->value, sizeof r->value, "%s", SYSTEMS[e->sys].name);
}
static void fav_row(int i, struct row *r) { recent_row(&fav[i], r); }
static void hist_row(int i, struct row *r)
{
    recent_row(&hist[i], r);
    r->kind = fav_find(hist[i].sys, hist[i].rom) >= 0 ? RK_STAR : RK_PLAIN;
}

/* ---- Wi-Fi (Settings > Connectivity) ----
 * The tools (wpa_supplicant, wpa_cli, dhcpcd, curl, unzip) live in the payload that /init unpacks into RAM, so they
 * are started through fork/exec. The saved network is <SHARE>/config/wifi.conf ("enabled=1", "ssid=", "psk="). */
static void draw_msg(const char *s);
static void present(int full);
static long now_ms(void);
static int payload_load(void);
static void glog(const char *fmt, ...);

struct ap { char ssid[64]; int sig, secured; };
static struct ap aps[32];
static int ap_n, ap_sel, ap_top, conn_sel, conn_top;
static int wifi_on;                                       /* wpa_supplicant + dhcpcd are running */
static int wifi_associated;                               /* WPA handshake completed, even if DHCP has not */
static char wifi_wpa_state[32];
static char wifi_if[24], wifi_ssid[64], wifi_ip[40];      /* interface, current network, current IPv4 ("" = not connected) */
static char saved_ssid[64], saved_psk[72];
static int wifi_enabled;                                  /* saved switch position */
static const char *wifi_cfg_dir = SHARE_MNT "/config";    /* test hooks */
static const char *net_dir = "/sys/class/net";
#define WPA_CONF "/tmp/wpa.conf"
#define WPA_CTRL "/tmp/wpa"
#define WPA_LOG  "/tmp/wpa_supplicant.log"
#define CA_FILE "/etc/ssl/certs/ca-certificates.crt"

/* run argv[0] with a timeout; out != NULL captures stdout (not for daemons: they keep the pipe open), -1 = could not run / timed out */
static int run_cmd(const char *const argv[], char *out, size_t cap, int tmo_s)
{
    int pf[2] = {-1, -1};
    if (out && pipe(pf)) return -1;
    pid_t pid = fork();
    if (pid < 0) { if (out) { close(pf[0]); close(pf[1]); } return -1; }
    if (!pid) {
        int nul = open("/dev/null", O_RDWR);
        if (out) { dup2(pf[1], 1); close(pf[0]); close(pf[1]); } else if (nul >= 0) dup2(nul, 1);
        if (nul >= 0) { dup2(nul, 2); dup2(nul, 0); }
        execv(argv[0], (char *const *)argv);
        _exit(127);
    }
    size_t n = 0;
    long t0 = now_ms();
    int st = 0, done = 0;
    if (out) close(pf[1]);
    while (!done) {
        if (out) {
            struct pollfd pl = {pf[0], POLLIN, 0};
            if (poll(&pl, 1, 200) > 0) {
                char b[512];
                ssize_t k = read(pf[0], b, sizeof b);
                if (k <= 0) { if (waitpid(pid, &st, 0) == pid) done = 1; break; }
                if (n + 1 < cap) { size_t c = (size_t)k < cap - 1 - n ? (size_t)k : cap - 1 - n; memcpy(out + n, b, c); n += c; }
            }
        } else {
            if (waitpid(pid, &st, WNOHANG) == pid) { done = 1; break; }
            usleep(100000);
        }
        if (now_ms() - t0 > tmo_s * 1000L) { kill(pid, SIGKILL); waitpid(pid, &st, 0); if (out) { out[n] = 0; close(pf[0]); } return -1; }
    }
    if (out) { out[n] = 0; close(pf[0]); }
    if (!done) waitpid(pid, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static int wifi_if_is_usb(const char *name)               /* the interface sits on a USB device (an OTG Wi-Fi dongle) */
{
    char p[300], t[300];
    snprintf(p, sizeof p, "%s/%s/device", net_dir, name);
    ssize_t n = readlink(p, t, sizeof t - 1);
    if (n <= 0) return 0;
    t[n] = 0;
    return strstr(t, "/usb") != NULL;
}

/* The station interface to use: a USB dongle if one is plugged in (somebody who plugs one in wants it used),
 * else wlan0, else the lowest-named wireless one. Writes the name to out (cap bytes); 0 = found, -1 = none. */
static int wifi_pick_if(char *out, size_t cap)
{
    DIR *d = opendir(net_dir);
    struct dirent *e;
    char best[24] = "";
    int best_usb = 0;
    while (d && (e = readdir(d))) {
        char p[300];
        if (e->d_name[0] == '.' || strlen(e->d_name) >= sizeof best) continue;
        /* wireless/ only exists when the kernel has CFG80211_WEXT (or the driver is a wext one); every cfg80211
         * driver has phy80211, and some out-of-tree drivers are only recognisable by their name */
        snprintf(p, sizeof p, "%s/%s/wireless", net_dir, e->d_name);
        int ok = !access(p, F_OK);
        if (!ok) { snprintf(p, sizeof p, "%s/%s/phy80211", net_dir, e->d_name); ok = !access(p, F_OK); }
        if (!ok) ok = !strncmp(e->d_name, "wlan", 4) || !strncmp(e->d_name, "wlp", 3) || !strncmp(e->d_name, "wlx", 3);
        if (!ok) continue;
        int usb = wifi_if_is_usb(e->d_name);
        /* readdir order is arbitrary: the XR829 driver registers wlan0 (station) and wlan1 (second virtual interface,
         * cannot associate) and sysfs may list wlan1 first. Taking "the first one" ran wpa_supplicant on wlan1, which
         * sat in SCANNING forever. Among equals always prefer wlan0, otherwise the lowest name. */
        int better = !best[0] || usb > best_usb ||
                     (usb == best_usb && (!strcmp(e->d_name, "wlan0") || (strcmp(best, "wlan0") && strcmp(e->d_name, best) < 0)));
        if (better) { snprintf(best, sizeof best, "%s", e->d_name); best_usb = usb; }
    }
    if (d) closedir(d);
    snprintf(out, cap, "%s", best);
    return best[0] ? 0 : -1;
}

static int wifi_find_if(void)                             /* sets wifi_if */
{
    return wifi_pick_if(wifi_if, sizeof wifi_if);
}

static int wifi_text_ok(const char *t, size_t min, size_t max)   /* no quote, backslash or control char (it goes into a config file) */
{
    size_t n = strlen(t);
    if (n < min || n > max) return 0;
    for (; *t; t++) if (*t == '"' || *t == '\\' || (unsigned char)*t < 32) return 0;
    return 1;
}

/* wpa_supplicant.conf for one network (psk "" = open network); -1 if the values cannot be written safely */
static int wifi_make_conf(const char *ssid, const char *psk, char *out, size_t cap)
{
    int n = snprintf(out, cap, "ctrl_interface=" WPA_CTRL "\nupdate_config=0\n");
    if (!ssid || !ssid[0]) return 0 <= n && (size_t)n < cap ? 0 : -1;     /* no network saved: just the control socket */
    if (!wifi_text_ok(ssid, 1, 32) || (psk[0] && !wifi_text_ok(psk, 8, 63))) return -1;
    if (psk[0]) n += snprintf(out + n, cap - (size_t)n, "network={\n\tssid=\"%s\"\n\tpsk=\"%s\"\n\tkey_mgmt=WPA-PSK\n\tscan_ssid=1\n}\n", ssid, psk);
    else n += snprintf(out + n, cap - (size_t)n, "network={\n\tssid=\"%s\"\n\tkey_mgmt=NONE\n}\n", ssid);
    return (size_t)n < cap ? 0 : -1;
}

static void wifi_cfg_load(void)
{
    char path[200], line[200];
    snprintf(path, sizeof path, "%s/wifi.conf", wifi_cfg_dir);
    wifi_enabled = 0; saved_ssid[0] = saved_psk[0] = 0;
    FILE *f = fopen(path, "r");
    while (f && fgets(line, sizeof line, f)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!strncmp(line, "enabled=", 8)) wifi_enabled = line[8] == '1';
        else if (!strncmp(line, "ssid=", 5) && strlen(line + 5) < sizeof saved_ssid) strcpy(saved_ssid, line + 5);
        else if (!strncmp(line, "psk=", 4) && strlen(line + 4) < sizeof saved_psk) strcpy(saved_psk, line + 4);
    }
    if (f) fclose(f);
}
static int wifi_cfg_save(void)
{
    char data[256];
    int n;
    if (!share_mounted || !share_path_is_mounted(wifi_cfg_dir)) return -1;
    n = snprintf(data, sizeof data, "enabled=%d\nssid=%s\npsk=%s\n",
                 wifi_enabled, saved_ssid, saved_psk);
    if (n < 0 || (size_t)n >= sizeof data) return -1;
    return share_atomic_write(wifi_cfg_dir, "wifi.conf", data, (size_t)n, 0600);
}

static int wifi_write_wpa_conf(void)                      /* /tmp/wpa.conf from the saved network */
{
    char c[512];
    if (wifi_make_conf(saved_ssid, saved_psk, c, sizeof c)) wifi_make_conf("", "", c, sizeof c);
    FILE *f = fopen(WPA_CONF, "w");
    if (!f) return -1;
    fchmod(fileno(f), 0600);
    fputs(c, f);
    return fclose(f);
}

/* "wpa_cli scan_results": header, then bssid<TAB>freq<TAB>signal<TAB>flags<TAB>ssid; one entry per SSID, strongest first */
static int wifi_parse_scan(const char *txt, struct ap *out, int max)
{
    int n = 0;
    char line[512];
    const char *p = txt;
    while (*p) {
        size_t l = strcspn(p, "\n");
        snprintf(line, sizeof line, "%.*s", (int)(l < sizeof line - 1 ? l : sizeof line - 1), p);
        p += l + (p[l] ? 1 : 0);
        char *f[5];
        int nf = 0;
        for (char *q = line; nf < 5; ) { f[nf++] = q; q = strchr(q, '\t'); if (!q) break; *q++ = 0; }
        if (nf < 5 || !f[4][0] || strchr(f[4], '\\')) continue;     /* header, hidden SSID ("\x00...") */
        if (strlen(f[4]) >= sizeof out[0].ssid) continue;
        int sig = atoi(f[2]), secured = strstr(f[3], "WPA") || strstr(f[3], "WEP") || strstr(f[3], "SAE");
        int k = 0;
        for (; k < n; k++) if (!strcmp(out[k].ssid, f[4])) break;
        if (k == n) { if (n == max) continue; n++; snprintf(out[k].ssid, sizeof out[k].ssid, "%s", f[4]); out[k].sig = -999; }
        if (sig > out[k].sig) { out[k].sig = sig; out[k].secured = secured; }
    }
    for (int i = 1; i < n; i++)                                      /* insertion sort, strongest first */
        for (int j = i; j > 0 && out[j].sig > out[j - 1].sig; j--) { struct ap t = out[j]; out[j] = out[j - 1]; out[j - 1] = t; }
    return n;
}

/* wpa_cli status reports association, but normally does NOT report the DHCP address.
 * Keep those two states separate: treating a missing ip_address= line as auth failure
 * made every successful WPA handshake look like a bad password. */
static int wifi_parse_status(const char *txt)
{
    wifi_associated = 0;
    wifi_ssid[0] = wifi_ip[0] = wifi_wpa_state[0] = 0;
    for (const char *p = txt; *p; ) {
        size_t l = strcspn(p, "\n");
        if (l >= 19 && !strncmp(p, "wpa_state=COMPLETED", 19)) wifi_associated = 1;
        else if (l > 5 && !strncmp(p, "ssid=", 5) && l - 5 < sizeof wifi_ssid) snprintf(wifi_ssid, sizeof wifi_ssid, "%.*s", (int)(l - 5), p + 5);
        else if (l > 11 && !strncmp(p, "ip_address=", 11) && l - 11 < sizeof wifi_ip) snprintf(wifi_ip, sizeof wifi_ip, "%.*s", (int)(l - 11), p + 11);
        else if (l > 10 && !strncmp(p, "wpa_state=", 10) && l - 10 < sizeof wifi_wpa_state) snprintf(wifi_wpa_state, sizeof wifi_wpa_state, "%.*s", (int)(l - 10), p + 10);
        p += l + (p[l] ? 1 : 0);
    }
    if (!wifi_associated) wifi_ssid[0] = wifi_ip[0] = 0;
    return wifi_associated;
}

static int wifi_get_ipv4(void)                           /* DHCP address from the kernel, not wpa_supplicant */
{
    struct ifreq ifr;
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    wifi_ip[0] = 0;
    if (fd < 0) return -1;
    memset(&ifr, 0, sizeof ifr);
    strncpy(ifr.ifr_name, wifi_if, IFNAMSIZ - 1);
    ifr.ifr_name[IFNAMSIZ - 1] = 0;
    if (ioctl(fd, SIOCGIFADDR, &ifr) == 0) {
        struct sockaddr_in *sin = (struct sockaddr_in *)&ifr.ifr_addr;
        if (!inet_ntop(AF_INET, &sin->sin_addr, wifi_ip, sizeof wifi_ip)) wifi_ip[0] = 0;
    }
    close(fd);
    return wifi_ip[0] ? 0 : -1;
}

/* DNS. dhcpcd only writes /etc/resolv.conf through its hook scripts, and the payload carries just the dhcpcd binary,
 * so the lease arrived (IP, gateway) but nothing ever told the resolver where the DNS servers are: connections by
 * address worked, every name failed. So the launcher writes /etc/resolv.conf itself, from the servers in the DHCP lease
 * (dhcpcd -U), followed by public fallbacks in case the router's DNS is missing or broken. Redone when the IP changes. */
static char wifi_dns_for_ip[40];

static void wifi_dns_ensure(void)
{
    if (!wifi_ip[0] || !wifi_if[0] || !strcmp(wifi_dns_for_ip, wifi_ip)) return;
    char o[2048], servers[8][40];
    int n = 0;
    const char *const a[] = {"/bin/dhcpcd", "-4", "-U", wifi_if, NULL};
    o[0] = 0;
    if (run_cmd(a, o, sizeof o, 5) == 0) {
        char *p = strstr(o, "domain_name_servers=");
        if (p) {
            p += 20;
            if (*p == '\'' || *p == '"') p++;
            while (n < 4 && *p && *p != '\'' && *p != '"' && *p != '\n') {
                size_t k = strspn(p, "0123456789.");
                if (k >= 7 && k < sizeof servers[0]) { memcpy(servers[n], p, k); servers[n][k] = 0; n++; }
                p += k ? k : 1;
            }
        }
    }
    int lease = n;
    static const char *const fallback[] = {"1.1.1.1", "8.8.8.8"};
    for (int i = 0; i < 2 && n < 6; i++) snprintf(servers[n++], sizeof servers[0], "%s", fallback[i]);
    mkdir("/etc", 0755);
    FILE *f = fopen("/etc/resolv.conf", "w");
    if (!f) { glog("wifi: cannot write /etc/resolv.conf: %s", strerror(errno)); return; }
    for (int i = 0; i < n; i++) fprintf(f, "nameserver %s\n", servers[i]);
    fclose(f);
    snprintf(wifi_dns_for_ip, sizeof wifi_dns_for_ip, "%s", wifi_ip);
    glog("wifi: resolv.conf written (%d from the DHCP lease, %d fallback) for %s", lease, n - lease, wifi_ip);
}

static int wifi_status(void)                              /* 1 = associated and has a DHCP address */
{
    char o[1024];
    if (!wifi_on) { wifi_ssid[0] = wifi_ip[0] = wifi_wpa_state[0] = 0; wifi_associated = 0; return 0; }
    const char *const a[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "status", NULL};
    if (run_cmd(a, o, sizeof o, 5) != 0) { wifi_ssid[0] = wifi_ip[0] = 0; wifi_associated = 0; return 0; }
    if (!wifi_parse_status(o)) return 0;
    if (!wifi_ip[0]) wifi_get_ipv4();
    wifi_dns_ensure();
    return wifi_ip[0] != 0;
}


/* ---- Wi-Fi driver bring-up (Smart Pro: Allwinner XR829, xradio_{mac,core,wlan}_tsp.ko from Knulli) ----
 * /init loads /lib/modules at boot, but a failure there used to be invisible. So when no interface shows up the
 * launcher (1) loads whatever of modules.load is still missing, logging each errno, (2) does what Knulli's resume
 * script does to wake the chip (unload the wlan module, rfkill unblock, load it again), and (3) if that still does
 * not help, says which stage failed and writes SHARE/logs/wifi.log for a bug report. */
static int mod_is_loaded(const char *base)                /* base = module name without .ko */
{
    FILE *f = fopen("/proc/modules", "r");
    char l[256];
    size_t n = strlen(base);
    int r = 0;
    while (f && fgets(l, sizeof l, f)) if (!strncmp(l, base, n) && l[n] == ' ') { r = 1; break; }
    if (f) fclose(f);
    return r;
}

static int mod_insmod(const char *file)                   /* 0 = loaded (or already there), else -errno */
{
    char p[160];
    snprintf(p, sizeof p, "/lib/modules/%s", file);
    int fd = open(p, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return -errno;
    long r = syscall(SYS_finit_module, fd, "", 0);
    int e = errno;
    close(fd);
    return (r == 0 || e == EEXIST) ? 0 : -e;
}

static void rfkill_unblock_wlan(void)                     /* same as `rfkill unblock wifi` */
{
    int fd = open("/dev/rfkill", O_WRONLY | O_CLOEXEC);
    if (fd < 0) return;
    unsigned char ev[8] = {0, 0, 0, 0, 1 /* RFKILL_TYPE_WLAN */, 3 /* RFKILL_OP_CHANGE_ALL */, 0 /* soft off */, 0};
    ssize_t w = write(fd, ev, sizeof ev);
    (void)w;
    close(fd);
}

static void wifi_load_driver(void)
{
    static char names[64][64];
    int n = 0;
    FILE *f = fopen("/lib/modules/modules.load", "r");
    char l[128];
    while (f && n < 64 && fgets(l, sizeof l, f)) {
        l[strcspn(l, "\r\n")] = 0;
        if (l[0] && strlen(l) < sizeof names[0]) snprintf(names[n++], sizeof names[0], "%s", l);
    }
    if (f) fclose(f);
    int rc[64] = {0};
    for (int pass = 0; pass < 3; pass++)
        for (int i = 0; i < n; i++) {
            char base[64];
            snprintf(base, sizeof base, "%s", names[i]);
            char *dot = strrchr(base, '.'); if (dot) *dot = 0;
            if (mod_is_loaded(base)) { rc[i] = 0; continue; }
            rc[i] = mod_insmod(names[i]);
        }
    for (int i = 0; i < n; i++) if (rc[i]) glog("wifi: insmod %s failed: %s", names[i], strerror(-rc[i]));
    rfkill_unblock_wlan();                                    /* any chip: a soft-blocked radio never registers wlan0 */
    /* modules in, but no interface: wake the chip the way Knulli does on resume */
    for (int t = 0; t < 8 && wifi_find_if(); t++) usleep(500000);
    if (wifi_find_if()) {
        const char *w = mod_is_loaded("xradio_wlan_tsp") ? "xradio_wlan_tsp" : mod_is_loaded("xradio_wlan") ? "xradio_wlan" : NULL;
        if (w) {
            char ko[80];
            glog("wifi: %s loaded but no interface: reloading it after rfkill unblock", w);
            syscall(SYS_delete_module, w, O_NONBLOCK);
            usleep(500000);
            rfkill_unblock_wlan();
            snprintf(ko, sizeof ko, "%s.ko", w);
            int r = mod_insmod(ko);
            if (r) glog("wifi: insmod %s failed: %s", ko, strerror(-r));
        }
    }
}

static void wifi_dump_file(FILE *o, const char *title, const char *path)
{
    char b[512];
    FILE *f = fopen(path, "r");
    fprintf(o, "\n== %s (%s)\n", title, path);
    if (!f) { fprintf(o, "(cannot open: %s)\n", strerror(errno)); return; }
    while (fgets(b, sizeof b, f)) fputs(b, o);
    fclose(f);
}

static void wifi_dump_dir(FILE *o, const char *path)
{
    DIR *d = opendir(path);
    struct dirent *e;
    fprintf(o, "\n== ls %s\n", path);
    if (!d) { fprintf(o, "(cannot open: %s)\n", strerror(errno)); return; }
    while ((e = readdir(d))) if (e->d_name[0] != '.') fprintf(o, "%s\n", e->d_name);
    closedir(d);
}

/* called when no interface appeared: sets status_msg to the failing stage and writes the diagnostics file */
static int wifi_mod_name(const char *n)                 /* name of a Wi-Fi driver module (any chip) */
{
    static const char *const k[] = {"xradio", "8821", "8723", "8822", "8188", "8189", "rtw", "rtl8", "bcmdhd", "brcmfmac", "aic8800", "mt76", "wlan", NULL};
    for (int i = 0; k[i]; i++) if (strstr(n, k[i])) return 1;
    return 0;
}
static int wifi_mod_present(void)                        /* a Wi-Fi .ko exists in /lib/modules */
{
    DIR *d = opendir("/lib/modules"); struct dirent *e; int r = 0;
    while (d && (e = readdir(d))) { size_t l = strlen(e->d_name); if (l > 3 && !strcmp(e->d_name + l - 3, ".ko") && wifi_mod_name(e->d_name)) { r = 1; break; } }
    if (d) closedir(d);
    return r;
}
static int wifi_mod_any_loaded(void)
{
    FILE *f = fopen("/proc/modules", "r"); char l[256]; int r = 0;
    while (f && fgets(l, sizeof l, f)) { l[strcspn(l, " ")] = 0; if (wifi_mod_name(l)) { r = 1; break; } }
    if (f) fclose(f);
    return r;
}
static void wifi_diag(void)
{
    int have = wifi_mod_present();
    int loaded = wifi_mod_any_loaded();
    snprintf(status_msg, sizeof status_msg, "%s",
             !have ? "No Wi-Fi driver in this image (rebuild with KMODS_DIR)"
                   : !loaded ? "Wi-Fi driver failed to load (see logs/wifi.log)"
                             : "Wi-Fi driver loaded, no radio (see logs/wifi.log)");
    const char *path = share_mounted ? SHARE_MNT "/logs/wifi.log" : "/tmp/wifi.log";
    if (share_mounted) mkdir(SHARE_MNT "/logs", 0777);
    FILE *o = fopen(path, "w");
    if (!o) return;
    fprintf(o, "RG OS Wi-Fi diagnostics: %s\n", status_msg);
    wifi_dump_dir(o, "/lib/modules");
    wifi_dump_dir(o, "/lib/firmware");
    wifi_dump_file(o, "module load log from /init", "/tmp/modload.log");
    wifi_dump_file(o, "loaded modules", "/proc/modules");
    wifi_dump_dir(o, "/sys/class/net");
    wifi_dump_dir(o, "/sys/class/rfkill");
    wifi_dump_dir(o, "/sys/class/mmc_host");
    static char kb[1 << 17];
    int k = klogctl(3, kb, (int)sizeof kb - 1);               /* SYSLOG_ACTION_READ_ALL */
    fprintf(o, "\n== kernel log lines about the radio\n");
    if (k > 0) {
        kb[k] = 0;
        static const char *const kw[] = {"xradio", "XRADIO", "mmc", "sdio", "SDIO", "wlan", "WLAN", "rfkill", "wifi", "WIFI", "firmware", "80211", NULL};
        for (char *ln = strtok(kb, "\n"); ln; ln = strtok(NULL, "\n"))
            for (int i = 0; kw[i]; i++) if (strstr(ln, kw[i])) { fprintf(o, "%s\n", ln); break; }
    } else fprintf(o, "(klogctl: %s)\n", strerror(errno));
    fclose(o);
    glog("wifi: %s -> %s", status_msg, path);
}

/* wpa_supplicant keeps an internal "disconnected" flag (set by `wpa_cli disconnect`, which Forget uses) that makes it
 * log "Disconnected - do not scan" and never associate, no matter how often it is reconfigured: the saved network
 * is loaded but nothing ever tries it, so the right password still ended in "association failed". `reconnect`
 * clears the flag and starts the connection. */
static void wifi_kick(void)
{
    const char *const en[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "enable_network", "all", NULL};
    const char *const rc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "reconnect", NULL};
    run_cmd(en, NULL, 0, 5);
    run_cmd(rc, NULL, 0, 5);
}

static int wifi_start(void)                               /* 0 = running; -1 = status_msg says why */
{
    if (wifi_on) return 0;
    if (payload_load() < 0) return -1;
    /* the driver module may still be loading (/init loads them in the background) or probing: give it a moment */
    for (int i = 0; i < 20 && wifi_find_if(); i++) usleep(500000);
    if (wifi_find_if()) {
        wifi_load_driver();                                   /* /init's loader may have failed or lost a race: do it again, loudly */
        for (int i = 0; i < 30 && wifi_find_if(); i++) usleep(500000);
    }
    if (wifi_find_if()) { wifi_diag(); return -1; }
    mkdir(WPA_CTRL, 0700); mkdir("/var", 0755); mkdir("/var/run", 0755); mkdir("/var/db", 0755); mkdir("/etc", 0755);
    wifi_write_wpa_conf();
    const char *const sup[] = {"/bin/wpa_supplicant", "-B", "-i", wifi_if, "-c", WPA_CONF, "-f", WPA_LOG, "-d", NULL};
    if (run_cmd(sup, NULL, 0, 15) != 0) { snprintf(status_msg, sizeof status_msg, "Could not start wpa_supplicant"); return -1; }
    const char *const dh[] = {"/bin/dhcpcd", "-4", "-b", "-q", wifi_if, NULL};
    wifi_on = 1;                                           /* allow status polling while DHCP starts */
    int dh_rc = run_cmd(dh, NULL, 0, 15);
    if (dh_rc != 0) glog("wifi: dhcpcd start returned %d on %s", dh_rc, wifi_if);
    if (saved_ssid[0]) wifi_kick();                        /* a saved network: connect to it now */
    wifi_enabled = 1;
    wifi_cfg_save();
    return 0;
}
static void wifi_stop(void)
{
    if (wifi_on) {
        const char *const dh[] = {"/bin/dhcpcd", "-k", wifi_if, NULL};
        const char *const wc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "terminate", NULL};
        run_cmd(dh, NULL, 0, 10);
        run_cmd(wc, NULL, 0, 5);
    }
    wifi_on = 0; wifi_enabled = 0; wifi_associated = 0;
    wifi_dns_for_ip[0] = 0;
    wifi_ssid[0] = wifi_ip[0] = wifi_wpa_state[0] = 0;
    wifi_cfg_save();
}
static void wifi_resume(void)                             /* Wi-Fi was left on: bring it back at startup (main loop) or when Connectivity opens */
{
    static int tried;
    if (tried || wifi_on) return;
    tried = 1;
    wifi_cfg_load();
    if (wifi_enabled) wifi_start();
}

static int wifi_scan(void)                                /* fills aps[]; -1 = status_msg says why */
{
    char o[8192];
    const char *const sc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "scan", NULL};
    const char *const rs[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "scan_results", NULL};
    ap_n = 0; ap_sel = ap_top = 0;
    if (run_cmd(sc, NULL, 0, 5) != 0) { snprintf(status_msg, sizeof status_msg, "Wi-Fi scan failed"); return -1; }
    sleep(4);
    if (run_cmd(rs, o, sizeof o, 5) != 0) { snprintf(status_msg, sizeof status_msg, "Wi-Fi scan failed"); return -1; }
    ap_n = wifi_parse_scan(o, aps, (int)(sizeof aps / sizeof aps[0]));
    if (!ap_n) snprintf(status_msg, sizeof status_msg, "No networks found");
    return 0;
}

static void wifi_log_wpa_tail(void)                      /* last lines of wpa_supplicant's own log, for the bug report */
{
    char b[1536];
    FILE *f = fopen(WPA_LOG, "r");
    if (!f) { glog("wifi: no %s", WPA_LOG); return; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, sz > (long)sizeof b - 1 ? sz - ((long)sizeof b - 1) : 0, SEEK_SET);
    size_t n = fread(b, 1, sizeof b - 1, f);
    fclose(f);
    b[n] = 0;
    for (char *ln = strtok(b, "\n"); ln; ln = strtok(NULL, "\n")) glog("wpa: %s", ln);
}

static int wifi_connect(const char *ssid, const char *psk)   /* saves the network, reconfigures, waits for an address */
{
    char c[512];
    if (wifi_make_conf(ssid, psk, c, sizeof c)) { snprintf(status_msg, sizeof status_msg, "Password must be 8-63 characters"); return -1; }
    snprintf(saved_ssid, sizeof saved_ssid, "%s", ssid);
    snprintf(saved_psk, sizeof saved_psk, "%s", psk);
    wifi_cfg_save();
    wifi_write_wpa_conf();
    const char *const rc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "reconfigure", NULL};
    run_cmd(rc, NULL, 0, 5);
    wifi_kick();                                           /* reconfigure alone leaves a "disconnected" supplicant idle */
    wifi_associated = 0;
    for (int i = 0; i < 40; i++) {
        sleep(1);
        if (wifi_status()) {
            snprintf(status_msg, sizeof status_msg, "Connected to %.32s", wifi_ssid);
            glog("wifi: connected ssid=%.32s ip=%s", wifi_ssid, wifi_ip);
            return 0;
        }
        /* A completed WPA handshake with no address is a DHCP/router problem, not a bad password. */
        if (wifi_associated) {
            wifi_get_ipv4();
            if (wifi_ip[0]) { snprintf(status_msg, sizeof status_msg, "Connected to %.32s", wifi_ssid); return 0; }
        }
    }
    if (wifi_associated) {
        snprintf(status_msg, sizeof status_msg, "Wi-Fi connected; no IP from DHCP");
        glog("wifi: WPA associated with %.32s but DHCP gave no IPv4 address", wifi_ssid);
    } else {
        snprintf(status_msg, sizeof status_msg, psk[0] ? "Authentication failed; verify password/security" : "Could not associate with network");
        glog("wifi: association failed ssid=%.32s if=%s state=%s (password is not confirmed wrong)", ssid, wifi_if, wifi_wpa_state);
        wifi_log_wpa_tail();
    }
    return -1;
}
static void wifi_forget(void)
{
    saved_ssid[0] = saved_psk[0] = 0;
    wifi_cfg_save();
    wifi_write_wpa_conf();
    if (wifi_on) {
        const char *const rc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "reconfigure", NULL};
        const char *const dc[] = {"/bin/wpa_cli", "-p", WPA_CTRL, "-i", wifi_if, "disconnect", NULL};
        run_cmd(rc, NULL, 0, 5); run_cmd(dc, NULL, 0, 5);
    }
    wifi_ssid[0] = wifi_ip[0] = 0;
    snprintf(status_msg, sizeof status_msg, "Network forgotten");
}

/* ---- on-screen keyboard for the Wi-Fi password ---- */
static const char *const KB_PAGE[3][4] = {
    {"1234567890", "qwertyuiop", "asdfghjkl-", "zxcvbnm._@"},
    {"1234567890", "QWERTYUIOP", "ASDFGHJKL-", "ZXCVBNM._@"},
    {"!@#$%^&*()", "~`-_=+[]{}", ";:',.<>/?|", "-_+=~`^()?!"},
};
static const char *const KB_ACT[5] = {"Aa 12 #+", "Space", "Del", "OK", "Cancel"};
static char kb_buf[64], kb_ssid[64];
static int kb_page, kb_r, kb_c;
static void kb_reset(const char *ssid) { snprintf(kb_ssid, sizeof kb_ssid, "%s", ssid); kb_buf[0] = 0; kb_page = kb_r = kb_c = 0; }
static void kb_del(void) { size_t n = strlen(kb_buf); if (n) kb_buf[n - 1] = 0; }
static void kb_add(char ch) { size_t n = strlen(kb_buf); if (n < 63) { kb_buf[n] = ch; kb_buf[n + 1] = 0; } }
static int kb_press(void)                                 /* 0 = typing continues, 1 = OK, 2 = cancel */
{
    if (kb_r < 4) { kb_add(KB_PAGE[kb_page][kb_r][kb_c]); return 0; }
    switch (kb_c / 2) {
    case 0: kb_page = (kb_page + 1) % 3; return 0;
    case 1: kb_add(' '); return 0;
    case 2: kb_del(); return 0;
    case 3: return 1;
    }
    return 2;
}
static void kb_move(int k)
{
    if (k == K_LEFT) kb_c = (kb_c + 9) % 10;
    else if (k == K_RIGHT) kb_c = (kb_c + 1) % 10;
    else if (k == K_UP) kb_r = (kb_r + 4) % 5;
    else if (k == K_DOWN) kb_r = (kb_r + 1) % 5;
    if (kb_r == 4 && (k == K_LEFT || k == K_RIGHT)) kb_c = k == K_RIGHT ? (kb_c / 2 * 2 + 2) % 10 : (kb_c / 2 * 2 + 8) % 10;   /* action keys span two columns */
}

static int wifi_rssi_from_wpa(int *dbm);
static char wifi_test_res[16];                            /* "OK" / "Failed" after a test, "" before */

/* Settings > Connectivity > Test connection: walks the chain (Wi-Fi on, associated, DHCP address, internet by IP,
 * internet by name) and reports the first stage that fails in the one-line status toast. The tests are curl runs with
 * short timeouts; the screen shows "Testing..." while they run. Details go to the launcher log. */
static int wifi_curl_ok(const char *url, long *ms)
{
    char o[32];
    const char *const a[] = {"/bin/curl", "-s", "-o", "/dev/null", "-m", "5", "-w", "%{http_code}", url, NULL};
    long t0 = now_ms();
    int rc = run_cmd(a, o, sizeof o, 8);
    if (ms) *ms = now_ms() - t0;
    return rc == 0 && o[0] && o[0] != '0';                /* 000 = no HTTP answer at all */
}

static void wifi_test(void)
{
    wifi_test_res[0] = 0;
    if (!wifi_on) { snprintf(status_msg, sizeof status_msg, "Turn Wi-Fi on first"); return; }
    wifi_status();
    if (!wifi_associated) {
        snprintf(status_msg, sizeof status_msg, "%s", saved_ssid[0] ? "Test failed: not connected to a network" : "Test failed: no network chosen");
        snprintf(wifi_test_res, sizeof wifi_test_res, "Failed");
        return;
    }
    if (!wifi_ip[0]) {
        snprintf(status_msg, sizeof status_msg, "Test failed: no IP address (DHCP)");
        snprintf(wifi_test_res, sizeof wifi_test_res, "Failed");
        return;
    }
    int dbm = 0, have_sig = wifi_rssi_from_wpa(&dbm);
    long ms_ip = 0, ms_name = 0;
    int ip_ok = wifi_curl_ok("http://1.1.1.1/", &ms_ip);
    int name_ok = wifi_curl_ok("http://connectivitycheck.gstatic.com/generate_204", &ms_name);
    glog("wifi test: if=%s ssid=%s ip=%s rssi=%s%d ip_ok=%d (%ld ms) name_ok=%d (%ld ms)", wifi_if, wifi_ssid, wifi_ip,
         have_sig ? "" : "n/a ", have_sig ? dbm : 0, ip_ok, ms_ip, name_ok, ms_name);
    if (ip_ok && name_ok) {
        if (have_sig) snprintf(status_msg, sizeof status_msg, "Wi-Fi OK: %d dBm, internet %ld ms", dbm, ms_name);
        else snprintf(status_msg, sizeof status_msg, "Wi-Fi OK: internet %ld ms", ms_name);
        snprintf(wifi_test_res, sizeof wifi_test_res, "OK");
    } else {
        if (ip_ok) snprintf(status_msg, sizeof status_msg, "Test failed: connected, but DNS does not work");
        else snprintf(status_msg, sizeof status_msg, "Test failed: connected, but no internet");
        snprintf(wifi_test_res, sizeof wifi_test_res, "Failed");
    }
}

static void conn_row(int i, struct row *r)
{
    if (i == 0) {
        snprintf(r->label, sizeof r->label, "Wi-Fi");
        r->kind = RK_SWITCH;
        r->on = wifi_on;
    } else if (i == 1) {
        snprintf(r->label, sizeof r->label, "Network");
        snprintf(r->value, sizeof r->value, "%.40s", !wifi_on ? "Off" : wifi_ip[0] ? wifi_ssid : saved_ssid[0] ? "Not connected" : "Choose");
        r->kind = RK_CHEV;
    } else if (i == 2) {
        snprintf(r->label, sizeof r->label, "Test connection");
        snprintf(r->value, sizeof r->value, "%s", wifi_on ? wifi_test_res : "");
        r->kind = RK_CHEV;
    } else {
        snprintf(r->label, sizeof r->label, "Forget network");
        snprintf(r->value, sizeof r->value, "%.40s", saved_ssid);
    }
}
static void ap_row(int i, struct row *r)
{
    snprintf(r->label, sizeof r->label, "%s", aps[i].ssid);
    snprintf(r->value, sizeof r->value, "%s", wifi_ip[0] && !strcmp(aps[i].ssid, wifi_ssid) ? "Connected" :
             !strcmp(aps[i].ssid, saved_ssid) ? "Saved" : aps[i].secured ? "Secured" : "Open");
}
#define NCONN 4

/* ---- Cores ----
 * The image ships the libretro buildbot cores as .zip packages inside the payload; the first launcher start with SHARE
 * mounted installs them (cores_preinstall) into <SHARE>/cores/, where games are started from. A core is a prebuilt aarch64
 * libretro .so. Only cores that belong to a system in SYSTEMS[] are listed in CORES[]. */
struct coredef { const char *file, *name; };
static const struct coredef CORES[] = {
    {"fceumm_libretro.so", "FCEUmm (NES)"},
    {"stella2014_libretro.so", "Stella 2014 (Atari 2600)"},
    {"a5200_libretro.so", "a5200 (Atari 5200)"},
    {"prosystem_libretro.so", "ProSystem (Atari 7800)"},
    {"handy_libretro.so", "Handy (Atari Lynx)"},
    {"gambatte_libretro.so", "Gambatte (Game Boy / Color)"},
    {"mgba_libretro.so", "mGBA (Game Boy Advance)"},
    {"genesis_plus_gx_libretro.so", "Genesis Plus GX (Sega 8/16-bit)"},
    {"snes9x_libretro.so", "Snes9x (Super Nintendo)"},
    {"gearcoleco_libretro.so", "Gearcoleco (ColecoVision)"},
    {"vice_x64_libretro.so", "VICE x64 (Commodore 64)"},
    {"mednafen_wswan_libretro.so", "Beetle Cygne (WonderSwan)"},
    {"fbalpha2012_cps1_libretro.so", "FBAlpha 2012 CPS1"},
    {"fbalpha2012_cps2_libretro.so", "FBAlpha 2012 CPS2"},
    {"fbalpha2012_cps3_libretro.so", "FBAlpha 2012 CPS3"},
    {"fbneo_libretro.so", "FinalBurn Neo"},
    {"mame2003_plus_libretro.so", "MAME / MAME 2003-Plus"},
    {"geolith_libretro.so", "Geolith (Neo Geo)"},
    {"mednafen_ngp_libretro.so", "Beetle NeoPop (Neo Geo Pocket)"},
    {"mednafen_pce_fast_libretro.so", "Beetle PCE Fast (PC Engine)"},
    {"retro8_libretro.so", "Retro8 (PICO-8)"},
    {"pcsx_rearmed_libretro.so", "PCSX-ReARMed (PlayStation)"},
    {"flycast_libretro.so", "Flycast (Sega Dreamcast)"},
};
#define NCORES ((int)(sizeof CORES / sizeof CORES[0]))
static const char *cores_dir = SHARE_MNT "/cores";        /* test hook */

static void core_path(const char *file, char *out, size_t cap) { snprintf(out, cap, "%s/%s", cores_dir, file); }
static void core_pkg_path(const char *file, char *out, size_t cap) { snprintf(out, cap, "%s/install/%s", cores_dir, file); }
static int core_installed(int i) { char p[200]; core_path(CORES[i].file, p, sizeof p); return !access(p, R_OK); }
static int core_elf_ok(const char *path)                  /* little-endian 64-bit ELF shared object for AArch64 (EM_AARCH64 = 183) */
{
    unsigned char h[20];
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    size_t n = fread(h, 1, sizeof h, f);
    fclose(f);
    return n == sizeof h && !memcmp(h, "\177ELF", 4) && h[4] == 2 && h[5] == 1 && h[18] == 183 && h[19] == 0;
}
static void core_make_dirs(void)
{
    char p[200];
    mkdir(cores_dir, 0777);
    snprintf(p, sizeof p, "%s/install", cores_dir);
    mkdir(p, 0777);
}
/* ---- Scraper (Settings > Scraper): box art from the LaunchBox Games Database, see scraper.h ---- */
#include "scraper.h"

#define NSET 5
#define NHL (NBTN + 3)
#define NGEN 3

/* how deep a screen is: moving to a deeper one slides in from the right, back to a shallower one from the left */
static const int SC_DEPTH[] = {[SC_HOME] = 0, [SC_GAMES] = 1, [SC_SETTINGS] = 1, [SC_ROMS] = 2, [SC_SPLASH] = 0,
                               [SC_GENERAL] = 2, [SC_TZ] = 3, [SC_FAV] = 1, [SC_HIST] = 1, [SC_CONTROLLER] = 2, [SC_CUSTOM] = 2, [SC_HOMELAYOUT] = 3, [SC_CONN] = 2, [SC_WIFI] = 3, [SC_PASS] = 4, [SC_SCRAPER] = 2};

__attribute__((unused)) static void ui_enter(int from, int to)                  /* a different screen is about to be drawn */
{
    tr_x = 1.0f;
    tr_dir = SC_DEPTH[to] >= SC_DEPTH[from] ? 1 : -1;
    ui_enter_t = anim_time();
    for (int i = 0; i < 16; i++) { lanim[i].init = 0; lanim[i].lsel = -1; }     /* lists start with the highlight already on the selection */
    hp_init = 0;
}

static void draw_screen(int screen, int sel)
{
    if (screen == SC_SPLASH) {
        draw_splash();
        return;
    }

    if (screen == SC_SETTINGS) {
        draw_list(screen, "Settings", NSET, set_sel, &set_top, set_row, "Nothing here yet", "A=Open,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_SCRAPER) {
        draw_list(screen, "Scraper", NSCR, scr_sel, &scr_top, scr_row, "Nothing here yet", "A=Select,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_CONN) {
        draw_list(screen, "Connectivity", NCONN, conn_sel, &conn_top, conn_row, "Nothing here yet", "A=Select,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_WIFI) {
        draw_list(screen, "Wi-Fi networks", ap_n, ap_sel, &ap_top, ap_row, "No networks found", "A=Connect,X=Rescan,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_PASS) {
        char t[120];
        snprintf(t, sizeof t, "Password for %s", kb_ssid);
        fit_text(t, sizeof t, FT_LABEL, LW * 50 / 100);
        draw_title(t);
        int fw = LW * 70 / 100, fx = (LW - fw) / 2, fh = LH * 8 / 100, fy = HDR_H + LH * 40 / 1000;
        rrect(fx, fy, fw, fh, fh / 8, C_LINE, bg_at(fy + fh / 2));
        rrect(fx + 2, fy + 2, fw - 4, fh - 4, fh / 8, C_CARD, C_LINE);
        char shown[72];
        snprintf(shown, sizeof shown, "%s_", kb_buf);
        if (ftext_w(FT_BODY, shown) > fw - fh) snprintf(shown, sizeof shown, "...%s_", kb_buf + strlen(kb_buf) - 20);
        ftext_l(FT_BODY, fx + fh / 2, fy + fh / 2, shown, C_TITLE, C_CARD);
        int cw = fw / 10, ch = LH * 9 / 100, gx = (LW - cw * 10) / 2, gy = LH * 27 / 100, g = 4;
        for (int r = 0; r < 5; r++)
            for (int c = 0; c < 10; c++) {
                int act = r == 4, span = act ? 2 : 1;
                if (act && (c & 1)) continue;
                int on = kb_r == r && (act ? kb_c / 2 == c / 2 : kb_c == c);
                int x = gx + c * cw, y = gy + r * (ch + g);
                rgb bgc = bg_at(y + ch / 2), fill = on ? C_SEL : C_PANEL, fg = on ? C_SEL_FG : C_BTN_FG;
                char lab[12];
                if (act) snprintf(lab, sizeof lab, "%s", KB_ACT[c / 2]);
                else snprintf(lab, sizeof lab, "%c", KB_PAGE[kb_page][r][c]);
                rrect(x + g / 2, y, cw * span - g, ch, ch / 8, on ? C_RING : C_LINE, bgc);
                rrect(x + g / 2 + 2, y + 2, cw * span - g - 4, ch - 4, ch / 9, fill, on ? C_RING : C_LINE);
                ftext_c(FT_BODY, x + cw * span / 2, y + ch / 2, lab, fg, fill);
            }
        draw_hints(STATUS_X, FOOT_CY, "A=Type,B=Delete,X=Next layout");
        if (status_msg[0]) draw_toast(STATUS_CY, status_msg);
        return;
    }
    if (screen == SC_GENERAL) {
        draw_list(screen, "General", NGEN, gen_sel, &gen_top, gen_row, "Nothing here yet", "A=Change,L/R=Adjust,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_CONTROLLER) {
        draw_list(screen, "Controller", NCTL, ctl_sel, &ctl_top, ctl_row_vis, "Nothing here yet", "A=Select,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_CUSTOM) {
        draw_list(screen, "Customizability", NCUST, cust_sel, &cust_top, cust_row, "Nothing here yet", "A=Select,L/R=Change,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_HOMELAYOUT) {
        draw_list(screen, "Home layout", NHL, hl_sel, &hl_top, hl_row, "Nothing here yet", "A=Change,L/R=Move,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_TZ) {
        draw_list(screen, "Timezone", NTZ, tz_sel, &tz_top, tz_row, "No zones", "A=Set,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_GAMES) {
        draw_list(screen, "Systems", vis_n, sys_pos, &sys_top, sys_row,
                  share_mounted ? "No games found" : "SHARE partition not mounted", "A=Open,B=Back");
        draw_diag();
        return;
    }
    if (screen == SC_FAV) {
        draw_list(screen, "Favorites", fav_n, fav_sel, &fav_top, fav_row,
                  share_mounted ? "No favorites yet" : "SHARE partition not mounted", "A=Play,X=Remove,B=Back");
        return;
    }
    if (screen == SC_HIST) {
        draw_list(screen, "History", hist_n, hist_sel, &hist_top, hist_row,
                  share_mounted ? "No games played yet" : "SHARE partition not mounted", "A=Play,X=Favorite,B=Back");
        return;
    }
    if (screen == SC_ROMS) {
        char em[64];
        snprintf(em, sizeof em, share_mounted ? "No ROMs in roms/%s" : "SHARE partition not mounted", SYSTEMS[sys_sel].dir);
        draw_list(screen, SYSTEMS[sys_sel].name, rom_n, rom_sel, &rom_top, rom_row, em, "A=Play,X=Favorite,B=Back");
        draw_game_cover();
        draw_diag();
        return;
    }

    /* home: square tiles, a name bar with the selection's name and a one-line description, and in the footer
     * the key hints (left), the wordmark (centre) and the small system buttons (right) */
    if (home_classic) draw_title("RG OS");
    int top = HDR_H + LH * 50 / 1000, bot = LH * 625 / 1000;
    int n = hv_tiles, cols = home_cols, rows = n ? (n + cols - 1) / cols : 1;
    if (sel >= hv_n) sel = hv_n - 1;
    int size = (bot - top) * 100 / (rows * 100 + (rows - 1) * 12);      /* rows + gaps of 12 % */
    int wmax = LW * 84 / 100 * 100 / (cols * 100 + (cols - 1) * 12);
    if (size > wmax) size = wmax;
    if (!home_classic) size = size * 86 / 100;                            /* a little smaller than the space allows */
    if (size < 1) size = 1;
    int gap = size * 12 / 100;
    int gridh = rows * size + (rows - 1) * gap;
    int bh = LH * 95 / 1000;
    int grouph = gridh + LH * 45 / 1000 + bh + LH * 55 / 1000;   /* tiles + name bar + description, centred as one */
    int y0 = home_classic ? top + (bot - top - gridh) / 2 : HDR_H + (FTR_Y - HDR_H - grouph) / 2;
    int gridw = cols * size + (cols - 1) * gap;
    int rad = size * 9 / 100 > 3 ? size * 9 / 100 : 3, bd = LH >= 600 ? 3 : 2;
    if (!hp_init || ui_snap) { for (int i = 0; i < NBTN; i++) hp[i] = i == sel; hp_init = 1; }
    for (int i = 0; i < NBTN; i++) hp[i] = follow(hp[i], i == sel ? 1.0f : 0.0f, 20.0f);

    float tm = (float)anim_time(), age = (float)(anim_time() - ui_enter_t);
    ui_busy = 1;                                                        /* the home screen is alive: keep drawing frames */
    for (int pass = 0; pass < 2; pass++)                                /* unfocused tiles first, the focused one on top */
        for (int i = 0; i < n; i++) {
            if ((i == sel) != pass) continue;
            int bt = hv[i];
            int row = i / cols, col = i % cols;
            int n_in_row = row < rows - 1 ? cols : n - cols * (rows - 1);   /* the last row is centred on its own */
            int x0 = (LW - (n_in_row * size + (n_in_row - 1) * gap)) / 2;
            float h = hp[i], pe = ease_out((age - i * 0.06f) / 0.30f);      /* tiles rise and fade in one after another */
            int lift = (int)((size / 28 + 2) * h + 0.5f);
            int x = x0 + col * (size + gap), y = y0 + row * (size + gap) - lift + (int)((1.0f - pe) * size * 0.35f);
            rgb bgc = bg_at(y + size / 2);
            rgb shadow = mixc(mixc(C_BG, RGB(0, 0, 0), 0.4f), bgc, pe);
            rrect(x + 3, y + 3 + lift, size, size, rad, shadow, bgc);                      /* hard drop shadow */
            if (h > 0.3f) {                                                                /* breathing glow around the focused tile */
                float pu = 0.5f + 0.5f * sinf(tm * 3.6f);
                int gl = 3 + (int)(pu * size / 22);
                rrect(x - gl, y - gl, size + 2 * gl, size + 2 * gl, rad + gl, mixc(C_RING, bgc, 0.18f + 0.30f * pu), bgc);
            }
            rgb border = mixc(mixc(C_TITLE, C_LINE, h), bgc, pe), fill = mixc(mixc(C_SEL, C_PANEL, h), bgc, pe);
            rgb fg = mixc(mixc(C_SEL_FG, C_BTN_FG, h), fill, pe);
            rrect(x, y, size, size, rad, border, bgc);
            rrect(x + bd, y + bd, size - 2 * bd, size - 2 * bd, rad > bd ? rad - bd : 1, fill, border);
            if (h > 0.05f) fill_rect(x + rad + 2, y + bd + 2, size - 2 * rad - 4, 1, mixc(C_RING, fill, h));   /* top gloss */
            int bob = (int)(sinf(tm * 3.2f) * size * 0.028f * h + 0.5f);                   /* the focused icon bobs */
            icon(BTN_ICON[bt], x + size / 2, y + size / 2 - bob, size * 52 / 100, fg, fill);
        }

    int bw = home_classic && gridw > LW * 56 / 100 ? gridw : LW * 56 / 100;
    if (bw > LW - 2 * STATUS_X) bw = LW - 2 * STATUS_X;
    int bx = (LW - bw) / 2, by = home_classic ? bot + LH * 38 / 1000 : y0 + gridh + LH * 45 / 1000;
    int bt = hv[sel];
    static int nb_prev = -1, nb_dir = 1;
    static float nb_f = 1.0f;
    if (ui_snap || nb_prev < 0) { nb_prev = sel; nb_f = 1.0f; }
    if (sel != nb_prev) { nb_dir = sel > nb_prev ? 1 : -1; nb_prev = sel; nb_f = 0.0f; }
    nb_f = follow(nb_f, 1.0f, 13.0f);
    float pb = ease_out((age - 0.35f) / 0.30f);
    int byo = by + (int)((1.0f - pb) * LH * 0.05f);
    rgb nbg = bg_at(byo + bh / 2);
    rrect(bx + 3, byo + 3, bw, bh, rad, mixc(mixc(C_BG, RGB(0, 0, 0), 0.4f), nbg, pb), nbg);
    rrect(bx, byo, bw, bh, rad, mixc(C_RING, nbg, pb), nbg);
    rrect(bx + bd, byo + bd, bw - 2 * bd, bh - 2 * bd, rad > bd ? rad - bd : 1, mixc(C_LINE, nbg, pb), mixc(C_RING, nbg, pb));
    int slide = (int)((1.0f - nb_f) * nb_dir * size * 0.5f);              /* the name slides in from the side it is coming from */
    CXL = bx + bh; CXR = bx + bw - bh;
    ftext_c(FT_LABEL, LW / 2 + slide, byo + bh / 2, BTN_LABEL[bt], mixc(mixc(C_TITLE, C_LINE, nb_f), C_LINE, pb), C_LINE);
    CXL = 0; CXR = 1 << 20;
    int cs = bh * 30 / 100, ab = (int)(sinf(tm * 4.0f) * 3.0f * (LH / 720.0f) + 0.5f);   /* arrows nudge outwards */
    chev(bx + bh * 45 / 100 - ab, byo + bh / 2, cs, -1, mixc(C_RING, C_LINE, pb), C_LINE);
    chev(bx + bw - bh * 45 / 100 + ab, byo + bh / 2, cs, 1, mixc(C_RING, C_LINE, pb), C_LINE);
    int dy = by + bh + LH * 42 / 1000;
    ftext_c(FT_SMALL, LW / 2 + slide / 2, dy, BTN_DESC[bt], mixc(mixc(C_DIM, bg_at(dy), nb_f), bg_at(dy), pb), bg_at(dy));

    draw_hints(STATUS_X, FOOT_CY, "<>=Move,A=Select");
    rgb fbg = mixc(C_BG, C_BG_TOP, 0.35f);                              /* the footer band (draw_chrome) */
    if (!home_classic) ftext_c(FT_LABEL, LW / 2, FOOT_CY, "RG OS", C_TITLE, fbg);
    int fs = LH * 82 / 1000, fg_ = fs * 22 / 100, fr = fs / 6;
    int fx = LW - STATUS_X - ((hv_n - hv_tiles) * (fs + fg_) - fg_);
    for (int i = hv_tiles; i < hv_n; i++, fx += fs + fg_) {
        float h = hp[i];
        int fy = FOOT_CY - fs / 2;
        rgb fill = mixc(C_SEL, C_PANEL, h), fg = mixc(C_SEL_FG, C_BTN_FG, h);
        if (h > 0.05f) rrect(fx - bd, fy - bd, fs + 2 * bd, fs + 2 * bd, fr + bd, mixc(C_RING, fbg, h), fbg);
        rrect(fx, fy, fs, fs, fr, fill, h > 0.05f ? mixc(C_RING, fbg, h) : fbg);
        icon(BTN_ICON[hv[i]], fx + fs / 2, FOOT_CY, fs * 66 / 100, fg, fill);
    }
    draw_diag();
}

/* ---- clock (top left of every screen but the splash) ----
 * 24 h local time. The handhelds have no battery-backed clock we can rely on, so a time before
 * CLOCK_VALID_T means "never set" and is shown as --:-- instead of a wrong time. The zone is UTC
 * unless rgos.tz=<POSIX TZ string> is given on the kernel command line (see config_load). */
#define CLOCK_VALID_T 1767225600L                      /* 2026-01-01 00:00:00 UTC */

static void clock_fmt(time_t t, char *b, size_t n)
{
    struct tm tm;
    if (t < CLOCK_VALID_T || !localtime_r(&t, &tm)) snprintf(b, n, "--:--");
    else if (clock12) snprintf(b, n, "%d:%02d %s", tm.tm_hour % 12 ? tm.tm_hour % 12 : 12, tm.tm_min, tm.tm_hour < 12 ? "AM" : "PM");
    else snprintf(b, n, "%02d:%02d", tm.tm_hour, tm.tm_min);
}

/* status bar: the clock at the top left, the Wi-Fi and battery indicators at the top right */

static void draw_clock(void)
{
    char c[12];
    clock_fmt(time(NULL), c, sizeof c);
    ftext_l(FT_SMALL, STATUS_X, STATUS_CY, c, C_TITLE, mixc(C_BG, C_BG_TOP, 0.55f));
}

/* ---- battery ----
 * Read from /sys/class/power_supply: the first system (not peripheral) supply of type Battery that
 * is present and reports a numeric capacity.
 * Nothing is drawn when there is none (e.g. a board without a fuel gauge). The icon turns red
 * at 15 % or less unless the battery is charging, and shows a bolt while charging. */
static int draw_battery(void)                           /* returns the left edge of the indicator (right edge if none) */
{
    if (bat_pct < 0) return LW - STATUS_X;
    int sc = LH / 240 > 1 ? LH / 240 : 1;
    int bw = 12 * sc, bh = 7 * sc, nub = sc * 2;        /* body size, terminal nub width */
    char c[8];
    snprintf(c, sizeof c, "%d%%", bat_pct);
    int tw = ftext_w(FT_SMALL, c), gap = 3 * sc;
    int xr = LW - STATUS_X;                             /* right edge of the whole indicator */
    int ix = xr - nub - bw;                             /* left edge of the icon body */
    rgb bg = mixc(C_BG, C_BG_TOP, 0.55f);

    rgb col = (bat_pct <= 15 && !bat_chg) ? RGB(255, 200, 60) : bat_chg ? RGB(90, 210, 120) : C_TITLE;
    ftext_l(FT_SMALL, ix - gap - tw, STATUS_CY, c, col, bg);

    int by = STATUS_CY - bh / 2;                        /* icon centred on the text */
    fill_rect(ix, by, bw, bh, col);                     /* outline = filled body with the inside cut out */
    fill_rect(ix + sc, by + sc, bw - 2 * sc, bh - 2 * sc, bg);
    fill_rect(ix + bw, by + 2 * sc, nub, bh - 4 * sc, col);
    int iw = bw - 4 * sc;                               /* fill area inside a 1 sc gap */
    int fw = iw * bat_pct / 100;
    if (bat_pct > 0 && fw < sc) fw = sc;
    fill_rect(ix + 2 * sc, by + 2 * sc, fw, bh - 4 * sc, col);
    if (bat_chg) {                                      /* small bolt cut out of the body */
        int cx = ix + bw / 2;
        fill_rect(cx, by + sc, sc, 2 * sc, bg);
        fill_rect(cx - sc, by + 3 * sc, 2 * sc, sc, bg);
        fill_rect(cx - sc, by + 4 * sc, sc, 2 * sc, bg);
    }
    return ix - gap - tw;
}

/* ---- Wi-Fi indicator ----
 * Drawn to the left of the battery. Nothing while Wi-Fi is off; the dot alone (rings greyed out) while it is on
 * but not connected; with a connection (carrier + DHCP address) one to three rings lit by signal strength.
 * Polled every 2 s with cheap sysfs/procfs/ioctl reads only: never call wpa_cli from here, it can block. */
static char wifi_failed_if[24];                          /* interface a hotplug restart already failed on: do not retry it every 2 s */
static int wifi_hotplug;                                  /* the best interface changed (dongle in/out): the main loop restarts Wi-Fi */
static int wifi_ind_state, wifi_ind_rings;              /* 0 off, 1 on but no connection, 2 connected */
static long wifi_ind_t = -100000;

static int rssi_to_rings(int dbm) { return dbm >= -60 ? 3 : dbm >= -75 ? 2 : 1; }

/* Signal strength (dBm) straight from wpa_supplicant's control socket ("SIGNAL_POLL" -> "RSSI=-55"). This is the
 * reliable source on cfg80211 drivers (XR829, AIC8800, RTL8821CS), which usually fill /proc/net/wireless with
 * nothing useful. A datagram request with a short timeout, so it cannot block the UI the way wpa_cli could.
 * Returns 1 and sets *dbm on success. */
static int wifi_rssi_from_wpa(int *dbm)
{
    int ok = 0, fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return 0;
    struct sockaddr_un me = {.sun_family = AF_UNIX}, srv = {.sun_family = AF_UNIX};
    snprintf(me.sun_path, sizeof me.sun_path, "/tmp/rgos-wpa-%d", (int)getpid());
    snprintf(srv.sun_path, sizeof srv.sun_path, "%s/%s", WPA_CTRL, wifi_if);
    unlink(me.sun_path);
    if (bind(fd, (struct sockaddr *)&me, sizeof me) == 0 &&
        connect(fd, (struct sockaddr *)&srv, sizeof srv) == 0 && send(fd, "SIGNAL_POLL", 11, 0) == 11) {
        struct pollfd pf = {fd, POLLIN, 0};
        char buf[512];
        if (poll(&pf, 1, 150) == 1) {
            ssize_t n = recv(fd, buf, sizeof buf - 1, 0);
            if (n > 0) {
                buf[n] = 0;
                const char *p = strstr(buf, "RSSI=");
                if (p && sscanf(p + 5, "%d", dbm) == 1 && *dbm < 0 && *dbm > -127) ok = 1;
            }
        }
    }
    close(fd);
    unlink(me.sun_path);
    return ok;
}

static int wifi_signal_rings(void)                      /* 1..3: wpa_supplicant RSSI, else /proc/net/wireless, else 3 */
{
    int dbm;
    if (wifi_rssi_from_wpa(&dbm)) return rssi_to_rings(dbm);
    char l[256];
    FILE *f = fopen("/proc/net/wireless", "r");
    int rings = 3;
    size_t n = strlen(wifi_if);
    while (f && fgets(l, sizeof l, f)) {
        char *p = l;
        while (*p == ' ') p++;
        if (strncmp(p, wifi_if, n) || p[n] != ':') continue;
        double link = 0, level = 0;
        if (sscanf(p + n + 1, "%*s %lf %lf", &link, &level) != 2) break;
        if (level >= 128 && level <= 255) level -= 256;                                      /* dBm wrapped into an unsigned byte */
        if (level < 0 && level > -127) rings = rssi_to_rings((int)level);                    /* dBm */
        else if (link > 70) rings = link >= 67 ? 3 : link >= 34 ? 2 : 1;                     /* quality as a percentage */
        else if (link > 0) rings = link >= 47 ? 3 : link >= 24 ? 2 : 1;                      /* quality out of 70 */
        break;
    }
    if (f) fclose(f);
    return rings;
}

static void wifi_indicator_poll(void)
{
    long t = now_ms();
    if (t - wifi_ind_t < 2000) return;
    wifi_ind_t = t;
    wifi_ind_state = 0;
    {   /* a dongle was plugged in or pulled out: the main loop moves Wi-Fi over to the interface that is best now */
        char best[24];
        int have = wifi_pick_if(best, sizeof best) == 0;
        if (wifi_on) wifi_hotplug = !have || strcmp(best, wifi_if);
        else wifi_hotplug = wifi_enabled && have && wifi_if_is_usb(best) && strcmp(best, wifi_failed_if);      /* left on, but it could not start: try again */
    }
    if (!wifi_on || !wifi_if[0]) return;
    wifi_ind_state = 1;
    char p[300], v[8] = "";
    snprintf(p, sizeof p, "%s/%s/carrier", net_dir, wifi_if);
    FILE *f = fopen(p, "r");
    if (f) { if (!fgets(v, sizeof v, f)) v[0] = 0; fclose(f); }
    if (v[0] != '1' || wifi_get_ipv4() != 0) return;
    wifi_ind_state = 2;
    wifi_dns_ensure();
    wifi_ind_rings = wifi_signal_rings();
}

static void draw_wifi(int xr)                           /* xr = left edge of the battery indicator */
{
    static const char *const ICON[9] = {                /* 3/2/1 = outer/middle/inner ring, 9 = dot */
        "..333333333..",
        ".33.......33.",
        "33..22222..33",
        "...22...22...",
        "..2.......2..",
        "....11111....",
        "...11...11...",
        ".............",
        ".....999.....",
    };
    wifi_indicator_poll();
    if (wifi_ind_state == 0) return;
    int sc = LH / 240 > 1 ? LH / 240 : 1;
    int iw = 13 * sc, ih = 9 * sc;
    int ix = xr - 4 * sc - iw, iy = STATUS_CY - ih / 2;
    rgb bg = mixc(C_BG, C_BG_TOP, 0.55f);
    rgb on = C_DIM, off = mixc(C_DIM, bg, 0.30f);
    for (int r = 0; r < 9; r++)
        for (int c = 0; c < 13; ) {
            char k = ICON[r][c];
            if (k == '.') { c++; continue; }
            int c2 = c;
            while (c2 < 13 && ICON[r][c2] == k) c2++;
            int lit = k == '9' || (wifi_ind_state == 2 && (k - '0') <= wifi_ind_rings);
            fill_rect(ix + c * sc, iy + r * sc, (c2 - c) * sc, sc, lit ? on : off);
            c = c2;
        }
}

static void draw_ui(int screen, int sel)
{
    battery_poll();
    if (mapper_active) { draw_msg(mapper_text); return; }
    GX = 0; CL0 = 0; CL1 = 1 << 20;
    draw_bg();
    draw_particles();
    draw_chrome(screen == SC_SPLASH);
    if (screen != SC_SPLASH) {
        tr_x = follow(tr_x, 0.0f, 15.0f);
        GX = (int)(tr_dir * tr_x * LW / 12.0f);         /* the screen slides in; the status bar stays put */
    }
    draw_screen(screen, sel);
    GX = 0;
    if (screen != SC_SPLASH) { draw_clock(); draw_wifi(draw_battery()); }
}

__attribute__((unused)) static void draw_msg(const char *s)
{
    GX = 0; CL0 = 0; CL1 = 1 << 20;
    draw_bg();
    ftext_c(FT_TITLE, LW / 2, LH / 2, s, C_TITLE, bg_at(LH / 2));
}

/* ---- quit effect ----
 * Played when a game is quit (SELECT+START, MENU+START, or QUIT GAME in the in-game menu): the last game
 * frame breaks up into TV static (tearing, colour fringing, rolling bands), then the static picture is
 * switched off like an old CRT: it squashes into a bright line, the line shrinks to a dot, the dot fades.
 * Everything is driven by the clock, so a slow panel just drops frames instead of playing it longer. */
#define QFX_STATIC_MS 900                    /* picture -> static */
#define QFX_LINE_MS   260                    /* static squashes to a horizontal line */
#define QFX_DOT_MS    200                    /* line shrinks to a dot */
#define QFX_FADE_MS   260                    /* dot glows out */
#define QFX_TOTAL_MS  (QFX_STATIC_MS + QFX_LINE_MS + QFX_DOT_MS + QFX_FADE_MS)
#define QFX_NOISE_N   8192

static uint32_t *qfx_src;                    /* the last game frame, logical orientation, 0xRRGGBB */
static uint32_t *qfx_row;                    /* one logical row being built */
static uint8_t qfx_noise[QFX_NOISE_N];
static uint32_t qfx_seed = 2463534242u;

static uint32_t qfx_rand(void)
{
    qfx_seed ^= qfx_seed << 13; qfx_seed ^= qfx_seed >> 17; qfx_seed ^= qfx_seed << 5;
    return qfx_seed;
}

static void qfx_free(void) { free(qfx_src); free(qfx_row); qfx_src = qfx_row = NULL; }

/* snap = a copy of the panel memory (same geometry as CV). Returns 0 if out of memory. */
static int qfx_load(const unsigned char *snap)
{
    int bp = CV->bpp / 8;
    qfx_free();
    qfx_src = malloc((size_t)LW * LH * sizeof *qfx_src);
    qfx_row = malloc((size_t)LW * sizeof *qfx_row);
    if (!qfx_src || !qfx_row) { qfx_free(); return 0; }
    uint32_t mr = (1u << CV->rl) - 1, mg = (1u << CV->gl) - 1, mb = (1u << CV->bl) - 1;
    for (int ty = 0; ty < LH; ty += 32)                      /* 32x32 tiles: rotated reads stay in the cache */
        for (int tx = 0; tx < LW; tx += 32) {
            int ye = ty + 32 < LH ? ty + 32 : LH, xe = tx + 32 < LW ? tx + 32 : LW;
            for (int y = ty; y < ye; y++)
                for (int x = tx; x < xe; x++) {
                    int px, py;
                    switch (ROT) {           /* same mapping as lput() */
                    case 90:  px = CV->w - 1 - y; py = x; break;
                    case 180: px = CV->w - 1 - x; py = CV->h - 1 - y; break;
                    case 270: px = y; py = CV->h - 1 - x; break;
                    default:  px = x; py = y;
                    }
                    const unsigned char *q = snap + (size_t)py * CV->stride + (size_t)px * bp;
                    uint32_t v;
                    if (bp == 4) { uint32_t t; memcpy(&t, q, 4); v = t; }
                    else         { uint16_t t; memcpy(&t, q, 2); v = t; }
                    uint32_t r = (v >> CV->ro) & mr, g = (v >> CV->go) & mg, b = (v >> CV->bo) & mb;
                    r <<= 8 - CV->rl; r |= r >> CV->rl;      /* widen to 8 bits */
                    g <<= 8 - CV->gl; g |= g >> CV->gl;
                    b <<= 8 - CV->bl; b |= b >> CV->bl;
                    qfx_src[(size_t)y * LW + x] = (r << 16) | (g << 8) | b;
                }
        }
    return 1;
}

/* write n logical pixels (0xRRGGBB) of row y, starting at column x0, into the frame */
static void qfx_put_row(int y, int x0, int n, const uint32_t *px)
{
    if (y < 0 || y >= LH) return;
    if (x0 < 0) { px -= x0; n += x0; x0 = 0; }
    if (x0 + n > LW) n = LW - x0;
    if (n <= 0) return;
    int bp = CV->bpp / 8;
    long st;
    unsigned char *q;
    switch (ROT) {
    case 90:  q = CV->p + (size_t)x0 * CV->stride + (size_t)(CV->w - 1 - y) * bp; st = CV->stride; break;
    case 180: q = CV->p + (size_t)(CV->h - 1 - y) * CV->stride + (size_t)(CV->w - 1 - x0) * bp; st = -bp; break;
    case 270: q = CV->p + (size_t)(CV->h - 1 - x0) * CV->stride + (size_t)y * bp; st = -(long)CV->stride; break;
    default:  q = CV->p + (size_t)y * CV->stride + (size_t)x0 * bp; st = bp;
    }
    for (int i = 0; i < n; i++, q += st) {
        uint32_t c = pack((px[i] >> 16) & 255, (px[i] >> 8) & 255, px[i] & 255);
        if (bp == 4) *(uint32_t *)q = c; else *(uint16_t *)q = (uint16_t)c;
    }
}

static int qfx_clamp(int v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : v; }

/* brightness of the static on row y: soft rolling bands, like the horizontal streaks of a dead channel */
static float qfx_band(float y, float t)
{
    y *= 720.0f / (float)LH;
    float v = 0.55f + 0.26f * sinf(y * 0.019f + t * 9.0f) + 0.16f * sinf(y * 0.061f - t * 17.0f + 1.3f)
            + 0.08f * sinf(y * 0.23f + t * 31.0f);
    return v < 0.15f ? 0.15f : v > 1.0f ? 1.0f : v;
}

static void qfx_new_noise(void)
{
    for (int i = 0; i < QFX_NOISE_N; i += 2) {
        uint32_t r = qfx_rand();
        qfx_noise[i] = (uint8_t)(((r & 255) + ((r >> 8) & 255)) >> 1);       /* bell-shaped: mostly grey, some white/black */
        qfx_noise[i + 1] = (uint8_t)(((r >> 16 & 255) + (r >> 24)) >> 1);
    }
}

/* one row of pure static; level 0..1 scales the brightness, white 0..1 bleaches it towards white.
 * The grey -> colour mapping is a 256-entry table per row, so the pixel loop is just lookups. */
static void qfx_noise_row(uint32_t *out, int n, float level, float white, int y)
{
    uint32_t lut[256];
    int grain = LW / 640 > 1 ? LW / 640 : 1;
    float lv = level * (y & 1 ? 1.0f : 0.82f) * 1.35f;                       /* faint scanlines */
    for (int i = 0; i < 256; i++) {
        float v = (float)i * lv;
        if (white > 0) v += (255.0f - v) * white;
        int g = qfx_clamp((int)v, 0, 255);
        int r = (int)(g * 0.90f), b = (int)(g * 0.98f);                       /* cool, slightly teal */
        lut[i] = ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
    }
    uint32_t start = qfx_rand() & (QFX_NOISE_N - 1);
    if (grain == 1) {
        for (int x = 0; x < n; x++) out[x] = lut[qfx_noise[(start + (uint32_t)x) & (QFX_NOISE_N - 1)]];
    } else {
        for (int x = 0; x < n; x += grain) {
            uint32_t c = lut[qfx_noise[(start + (uint32_t)(x / grain)) & (QFX_NOISE_N - 1)]];
            for (int j = 0; j < grain && x + j < n; j++) out[x + j] = c;
        }
    }
}

static void qfx_dot(int cx, int cy, int w, int h, float f)    /* bright line/dot with a soft glow, intensity f */
{
    rgb k = RGB(0, 0, 0);
    rgb g1 = mixc(RGB(190, 215, 220), k, 0.16f * f), g2 = mixc(RGB(215, 235, 240), k, 0.42f * f);
    rgb core = mixc(RGB(255, 255, 255), k, f);
    int a = h * 3, b = h * 3 / 2 + 1;
    rrect(cx - w / 2 - a, cy - h / 2 - a, w + 2 * a, h + 2 * a, (h + 2 * a) / 2, g1, k);
    rrect(cx - w / 2 - b, cy - h / 2 - b, w + 2 * b, h + 2 * b, (h + 2 * b) / 2, g2, g1);
    rrect(cx - w / 2, cy - h / 2, w, h, h / 2, core, g2);
}

/* one pixel of the picture-under-static: fringed + scanline-darkened source mixed with the noise pixel n */
static inline uint32_t qfx_mix(const uint32_t *s, int sx, int cs, int dark, int a256, uint32_t n, int clampit)
{
    int xr = sx + cs, xb = sx - cs;
    if (clampit) { sx = qfx_clamp(sx, 0, LW - 1); xr = qfx_clamp(xr, 0, LW - 1); xb = qfx_clamp(xb, 0, LW - 1); }
    int sr = (s[xr] >> 16) & 255, sg = (s[sx] >> 8) & 255, sb = s[xb] & 255;
    if (dark) { sr = sr * (256 - dark) >> 8; sg = sg * (256 - dark) >> 8; sb = sb * (256 - dark) >> 8; }
    int r = (sr * (256 - a256) + (int)((n >> 16) & 255) * a256) >> 8;
    int g = (sg * (256 - a256) + (int)((n >> 8) & 255) * a256) >> 8;
    int b = (sb * (256 - a256) + (int)(n & 255) * a256) >> 8;
    return ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
}

/* draw the effect at `ms` since it started into the current frame (CV) */
static void qfx_render(long ms)
{
    const rgb black = RGB(0, 0, 0);
    float t = (float)ms / 1000.0f;
    int cx = LW / 2, cy = LH / 2, th = LH / 180 > 2 ? LH / 180 : 2;      /* th = thickness of the line */
    if (ms < 0) ms = 0;
    qfx_new_noise();

    if (ms < QFX_STATIC_MS) {
        float k = (float)ms / QFX_STATIC_MS, ke = powf(k, 1.5f);          /* gentle at first, then it takes over */
        float yb = fmodf(t * 1.9f, 1.4f) * LH - 0.2f * LH;                 /* a rolling, tearing band */
        float bh = LH * (0.05f + 0.10f * ke);
        int cs = (int)(ke * (float)LW / 140.0f);                            /* colour fringing */
        for (int y = 0; y < LH; y++) {
            float bm = qfx_band((float)y, t);
            uint32_t r = qfx_rand();
            int off = 0;
            if ((r & 255) < (uint32_t)(ke * 110.0f))                        /* single torn rows */
                off = (int)(((int)((r >> 8) & 0xFFFF) - 32768) / 32768.0f * ke * (float)LW * 0.06f);
            if (fabsf((float)y - yb) < bh)                                  /* the band drags the picture sideways */
                off += (int)(sinf((float)y * 0.15f + t * 40.0f) * ke * (float)LW * 0.05f);
            float a = ke * 1.25f - 0.10f + (bm - 0.5f) * 0.35f * ke;
            if (a > 1) a = 1;
            if (a < 0) a = 0;
            int a256 = (int)(a * 256.0f);
            qfx_noise_row(qfx_row, LW, 0.35f + 0.65f * bm, 0.0f, y);
            if (a256 < 256) {
                const uint32_t *s = qfx_src + (size_t)y * LW;
                int dark = (y & 1) ? 0 : (int)(ke * 70.0f);                 /* scanlines creep in */
                int lo = cs - off, hi = LW - 1 - cs - off;                  /* columns whose three samples are all in range */
                if (lo < 0) lo = 0;
                if (hi > LW - 1) hi = LW - 1;
                for (int x = 0; x < LW; x++) {
                    int safe = x >= lo && x <= hi;
                    qfx_row[x] = qfx_mix(s, x + off, cs, dark, a256, qfx_row[x], !safe);
                    if (safe) {                                             /* no clamping needed from here to hi */
                        for (x++; x <= hi; x++)
                            qfx_row[x] = qfx_mix(s, x + off, cs, dark, a256, qfx_row[x], 0);
                        x--;
                    }
                }
            }
            qfx_put_row(y, 0, LW, qfx_row);
        }
        return;
    }

    fill_rect(0, 0, LW, LH, black);
    ms -= QFX_STATIC_MS;
    if (ms < QFX_LINE_MS) {                                                 /* the picture collapses vertically */
        float u = (float)ms / QFX_LINE_MS, s = 1.0f - u * u;
        if (s < 0.02f) s = 0.02f;
        int hh = (int)((float)LH * s);
        if (hh < th) hh = th;
        float white = u * u * 0.85f;
        for (int y = cy - hh / 2; y < cy + hh / 2; y++) {
            float ys = (float)cy + ((float)(y - cy)) / s;                   /* the row of the full-height static it shows */
            qfx_noise_row(qfx_row, LW, 0.35f + 0.65f * qfx_band(ys, t), white, y);
            qfx_put_row(y, 0, LW, qfx_row);
        }
        return;
    }
    ms -= QFX_LINE_MS;
    if (ms < QFX_DOT_MS) {                                                  /* the line shrinks towards the middle */
        float u = (float)ms / QFX_DOT_MS, d = 1.0f - u * u;
        int dotw = th * 3;
        qfx_dot(cx, cy, dotw + (int)((float)(LW - dotw) * d * d), th, 1.0f);
        return;
    }
    ms -= QFX_DOT_MS;
    if (ms < QFX_FADE_MS) {                                                 /* the dot dies out */
        float u = (float)ms / QFX_FADE_MS, f = (1.0f - u) * (1.0f - u);
        int sz = th * 3 - (int)((float)th * u);
        if (sz < 2) sz = 2;
        qfx_dot(cx, cy, sz, sz, f);
    }
}

#ifdef RGOS_SELFTEST
static long now_ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000L + t.tv_nsec / 1000000L; }
static int payload_load(void) { return -1; }   /* host test: no payload */
static void glog(const char *fmt, ...) { (void)fmt; }
/* host test:  ./rgos_self [rot] [screen] [sel] > out.ppm     (screenshot)
 *             RGOS_BENCH=1 ./rgos_self [rot]                 (draw time per frame)
 *             ./rgos_self input                              (parser checks) */
static int check(int ok, const char *what)
{
    printf("%s: %s\n", ok ? "ok  " : "FAIL", what);
    return !ok;
}

static void feed_frame(struct port *p, unsigned char btn)
{
    unsigned char f[PAD_LEN] = {PAD_START, 0x00, btn, 0x00, 0x00, 0x00, 0x00, PAD_END};
    for (int i = 0; i < PAD_LEN; i++) pad_feed(p, f[i]);
}

static int run_input_tests(void)
{
    int bad = 0;
    const char *s = "d\x1b[C\x1b[Ds \rb";
    for (; *s; s++) console_feed((unsigned char)*s);
    int want[] = {K_RIGHT, K_RIGHT, K_LEFT, K_DOWN, K_A, K_A, K_B};
    for (int i = 0; i < 7; i++) bad += check(kpop() == want[i], "console key sequence");
    bad += check(kpop() == K_NONE, "console queue drained");

    struct port L = {.role = R_PADL}, R = {.role = R_PADR};
    unsigned char junk[] = {0x00, 0xFF, 0x13, 0x77};           /* noise (incl. a stray start byte) before a frame */
    for (size_t i = 0; i < sizeof junk; i++) pad_feed(&L, junk[i]);
    feed_frame(&L, 0x00);
    bad += check(kpop() == K_NONE, "left idle frame gives nothing");
    for (int n = 0; n < 3; n++) feed_frame(&L, 1 << 4);        /* held button = one press */
    bad += check(kpop() == K_RIGHT, "left pad RIGHT detected after noise");
    bad += check(kpop() == K_NONE, "held button does not repeat");
    feed_frame(&L, 0x00);
    feed_frame(&L, 1 << 3);
    bad += check(kpop() == K_LEFT, "left pad LEFT detected");
    feed_frame(&L, 0x00);
    feed_frame(&L, (1 << 2) | (1 << 0));                       /* UP together with L1: only UP maps */
    bad += check(kpop() == K_UP, "left pad UP detected");
    bad += check(kpop() == K_NONE, "L1 maps to nothing");
    feed_frame(&L, 1 << 5);
    bad += check(kpop() == K_DOWN, "left pad DOWN detected");

    feed_frame(&R, 1 << 4);
    bad += check(kpop() == K_A, "right pad A detected");
    feed_frame(&R, 0x00);
    feed_frame(&R, 1 << 5);
    bad += check(kpop() == K_B, "right pad B detected");
    feed_frame(&R, 0x00);
    feed_frame(&R, 1 << 7);
    bad += check(kpop() == K_A, "right pad START acts as A");
    feed_frame(&R, 1 << 2);                                    /* X = favorite */
    bad += check(kpop() == K_FAV, "right pad X toggles favorite");
    feed_frame(&R, 1 << 3);                                    /* Y is unmapped */
    bad += check(kpop() == K_NONE, "right pad Y maps to nothing");

    unsigned char bad_end[PAD_LEN] = {PAD_START, 0, 1 << 4, 0, 0, 0, 0, 0x00};   /* wrong end byte: not a frame */
    R.prev = 0;
    for (int i = 0; i < PAD_LEN; i++) pad_feed(&R, bad_end[i]);
    bad += check(kpop() == K_NONE, "frame with bad end byte ignored");
    return bad;
}

/* favorites / history logic against a scratch directory (projects/RGOS/tests/run.sh passes one) */
static int run_wifi_tests(const char *dir)
{
    int bad = 0;
    char c[512];
    static const char scan[] = "bssid / frequency / signal level / flags / ssid\n"
        "aa:bb:cc:00:00:01\t2412\t-60\t[WPA2-PSK-CCMP][ESS]\tHome\n"
        "aa:bb:cc:00:00:02\t5180\t-40\t[WPA2-PSK-CCMP][ESS]\tHome\n"
        "aa:bb:cc:00:00:03\t2437\t-70\t[ESS]\tCafe\n"
        "aa:bb:cc:00:00:04\t2437\t-30\t[WPA2-PSK-CCMP][ESS]\t\\x00\\x00\n"
        "aa:bb:cc:00:00:05\t2462\t-50\t[SAE-CCMP][ESS]\tNeighbour\n";
    struct ap a[8];
    int n = wifi_parse_scan(scan, a, 8);
    bad += check(n == 3, "scan: duplicates merged, hidden SSID dropped");
    bad += check(!strcmp(a[0].ssid, "Home") && a[0].sig == -40 && a[0].secured, "scan: strongest first, strongest signal kept");
    bad += check(!strcmp(a[1].ssid, "Neighbour") && a[1].secured && !strcmp(a[2].ssid, "Cafe") && !a[2].secured, "scan: security detected (WPA/SAE vs open)");
    bad += check(wifi_parse_status("bssid=aa\nssid=Home\nip_address=192.168.1.20\nwpa_state=COMPLETED\n") == 1 && !strcmp(wifi_ssid, "Home") && !strcmp(wifi_ip, "192.168.1.20"), "status: WPA association and optional IP parsed");
    bad += check(wifi_parse_status("wpa_state=SCANNING\n") == 0 && !wifi_ip[0], "status: not connected");
    bad += check(wifi_parse_status("ssid=Home\nwpa_state=COMPLETED\n") == 1 && wifi_associated && !wifi_ip[0], "status: WPA association is distinct from DHCP address");
    bad += check(wifi_make_conf("Home", "secretpass", c, sizeof c) == 0 && strstr(c, "psk=\"secretpass\"") && strstr(c, "ssid=\"Home\""), "conf: WPA network");
    bad += check(wifi_make_conf("Home", "secretpass", c, sizeof c) == 0 && !strstr(c, "SAE") && !strstr(c, "ieee80211w"), "conf: WPA2-PSK only (the xradio driver has no SAE/PMF)");
    bad += check(wifi_make_conf("Cafe", "", c, sizeof c) == 0 && strstr(c, "key_mgmt=NONE") && !strstr(c, "psk"), "conf: open network");
    bad += check(wifi_make_conf("", "", c, sizeof c) == 0 && !strstr(c, "network="), "conf: no network, control socket only");
    bad += check(wifi_make_conf("Home", "short", c, sizeof c) < 0 && wifi_make_conf("Home", "bad\"quote1", c, sizeof c) < 0 && wifi_make_conf("Ho\nme", "", c, sizeof c) < 0, "conf: bad password / quote / newline refused");
    wifi_cfg_dir = dir;
    mkdir(dir, 0777);
    snprintf(saved_ssid, sizeof saved_ssid, "Home"); snprintf(saved_psk, sizeof saved_psk, "secretpass"); wifi_enabled = 1;
    bad += check(wifi_cfg_save() == 0, "config saved");
    saved_ssid[0] = saved_psk[0] = 0; wifi_enabled = 0;
    wifi_cfg_load();
    bad += check(wifi_enabled && !strcmp(saved_ssid, "Home") && !strcmp(saved_psk, "secretpass"), "config round trip");
    char p[300]; struct stat st;
    snprintf(p, sizeof p, "%s/wifi.conf", dir);
    bad += check(!stat(p, &st) && (st.st_mode & 077) == 0, "config is private (0600)");
    snprintf(p, sizeof p, "%s/net/wlan0/wireless", dir);
    char q[300]; snprintf(q, sizeof q, "%s/net", dir); mkdir(q, 0777); snprintf(q, sizeof q, "%s/net/eth0", dir); mkdir(q, 0777);
    snprintf(q, sizeof q, "%s/net/wlan0", dir); mkdir(q, 0777); mkdir(p, 0777);
    char nd[300]; snprintf(nd, sizeof nd, "%s/net", dir); net_dir = nd;
    bad += check(wifi_find_if() == 0 && !strcmp(wifi_if, "wlan0"), "adapter: first wireless interface found");
    rmdir(p); snprintf(p, sizeof p, "%s/net/wlan0/phy80211", dir); mkdir(p, 0777);
    bad += check(wifi_find_if() == 0 && !strcmp(wifi_if, "wlan0"), "adapter: cfg80211 interface (phy80211, no wireless/) found");
    char w1[300]; snprintf(w1, sizeof w1, "%s/net/wlan1", dir); mkdir(w1, 0777);
    bad += check(wifi_find_if() == 0 && !strcmp(wifi_if, "wlan0"), "adapter: wlan0 preferred over wlan1 whatever the directory order");
    rmdir(w1);
    rmdir(p); rmdir(q);
    bad += check(wifi_find_if() < 0, "adapter: only a wired interface -> none");
    char o[64];
    const char *const ec[] = {"/bin/echo", "hi", NULL};
    bad += check(run_cmd(ec, o, sizeof o, 5) == 0 && !strncmp(o, "hi", 2), "run_cmd: captures output");
    const char *const sl[] = {"/bin/sleep", "5", NULL};
    long t0 = now_ms();
    bad += check(run_cmd(sl, NULL, 0, 1) == -1 && now_ms() - t0 < 3000, "run_cmd: timeout kills the child");
    kb_reset("x"); kb_r = 1; kb_c = 0; kb_press(); kb_page = 1; kb_r = 2; kb_c = 3; kb_press();
    bad += check(!strcmp(kb_buf, "qF"), "keyboard: pages type lower and upper case");
    kb_r = 4; kb_c = 3; kb_press();
    bad += check(!strcmp(kb_buf, "qF "), "keyboard: space");
    kb_c = 5; kb_press();
    bad += check(!strcmp(kb_buf, "qF"), "keyboard: delete");
    kb_c = 6; bad += check(kb_press() == 1, "keyboard: OK");
    kb_c = 9; bad += check(kb_press() == 2, "keyboard: cancel");
    return bad;
}
static int run_core_tests(const char *dir)
{
    int bad = 0;
    char p[300], b[64];
    cores_dir = dir;
    share_mounted = 1;
    core_make_dirs();
    bad += check(NCORES == 23, "core table has one entry per distinct SYSTEMS core");
    for (int s = 0; s < NSYS; s++) {
        int f = 0;
        for (int i = 0; i < NCORES; i++) f |= !strcmp(CORES[i].file, SYSTEMS[s].core);
        bad += check(f, SYSTEMS[s].dir);
    }
    for (int i = 0; i < NCORES; i++) {
        int dup = 0;
        for (int s = 0; s < NSYS; s++) dup += !strcmp(CORES[i].file, SYSTEMS[s].core);
        bad += check(dup > 0, "every listed core serves a supported system");
    }
    unsigned char elf[64] = "\177ELF"; elf[4] = 2; elf[5] = 1; elf[18] = 183;
    core_pkg_path("snes9x_libretro.so", p, sizeof p);
    bad += check(!core_installed(8), "nothing installed at first");
    FILE *f = fopen(p, "wb"); fwrite(elf, 1, sizeof elf, f); fclose(f);
    bad += check(core_elf_ok(p), "aarch64 package is accepted");
    elf[18] = 62;                                         /* x86-64 */
    f = fopen(p, "wb"); fwrite(elf, 1, sizeof elf, f); fclose(f);
    bad += check(!core_elf_ok(p), "non-aarch64 file is refused");
    core_path("snes9x_libretro.so", p, sizeof p);
    f = fopen(p, "wb"); fwrite(elf, 1, sizeof elf, f); fclose(f);
    bad += check(core_installed(8) && !core_installed(0), "an installed core is detected");
    return bad;
}
static int run_list_tests(const char *dir)
{
    int bad = 0;
    cfg_dir = dir;
    share_mounted = 1;
    lists_loaded = 1;                                          /* nothing to load yet */
    fav_toggle(0, "B.nes");
    fav_toggle(0, "A.nes");
    fav_toggle(1, "C.a26");
    bad += check(fav_n == 3 && !strcmp(fav[0].rom, "A.nes") && !strcmp(fav[1].rom, "B.nes") && fav[2].sys == 1,
                 "favorites: added and kept sorted");
    fav_toggle(0, "A.nes");
    bad += check(fav_n == 2 && fav_find(0, "A.nes") < 0 && fav_find(0, "B.nes") == 0, "favorites: toggled off");
    fav_toggle(fav[0].sys, fav[0].rom);                        /* argument points into fav[] itself */
    bad += check(fav_n == 1 && fav[0].sys == 1, "favorites: removing via a pointer into the list");
    fav_toggle(0, "B.nes");

    for (int i = 0; i < 35; i++) {
        char n[32];
        snprintf(n, sizeof n, "G%d.nes", i);
        hist_add(0, n);
    }
    hist_add(0, "G5.nes");
    int c = 0;
    for (int i = 0; i < hist_n; i++) if (!strcmp(hist[i].rom, "G5.nes")) c++;
    bad += check(hist_n == MAX_HIST, "history: capped at MAX_HIST");
    bad += check(!strcmp(hist[0].rom, "G5.nes") && !strcmp(hist[1].rom, "G34.nes"), "history: newest first");
    bad += check(c == 1, "history: a replayed game appears once");
    hist_add(hist[3].sys, hist[3].rom);                        /* argument points into hist[] itself */
    bad += check(hist_n == MAX_HIST && hist[0].rom[0] == 'G', "history: re-adding an entry via a pointer into the list");

    char want[96];
    snprintf(want, sizeof want, "%s", hist[0].rom);
    fav_n = hist_n = 0;
    lists_loaded = 0;
    lists_load();
    bad += check(fav_n == 2 && fav_find(0, "B.nes") >= 0 && fav_find(1, "C.a26") >= 0, "favorites survive a reload");
    bad += check(hist_n == MAX_HIST && !strcmp(hist[0].rom, want), "history survives a reload");

    share_mounted = 0;
    int before = fav_n;
    fav_toggle(0, "Z.nes");
    bad += check(fav_n == before, "favorites: nothing changes without the SHARE partition");
    return bad;
}

static int run_inputmap_tests(const char *dir)
{
    int bad = 0;
    char path[256];
    cfg_dir = dir; share_mounted = 1;
    mkdir(dir, 0777);
    mapper_done = 1; evmap[0] = BTN_EAST; ev_axis_map[0] = ABS_Y; ev_axis_sign[0] = -1; ev_menu_key = BTN_THUMBL;
    uart_role_map[0] = R_PADL; uart_bit_map[0] = 6;
    bad += check(cfg_write(NULL) == 0, "input mapper: saved config");
    mapper_done = 0; evmap[0] = BTN_SOUTH; ev_axis_map[0] = ABS_X; ev_axis_sign[0] = 1; ev_menu_key = BTN_MODE;
    uart_role_map[0] = R_PADR; uart_bit_map[0] = 5;
    tz_loaded = 0; tz_load();
    bad += check(mapper_done == 1, "input mapper: first-boot completion survives reboot");
    bad += check(evmap[0] == BTN_EAST, "input mapper: evdev button code survives reload");
    bad += check(ev_menu_key == BTN_THUMBL, "input mapper: MENU button code survives reload");
    ev_menu_key = BTN_MODE;
    bad += check(ev_axis_map[0] == ABS_Y && ev_axis_sign[0] == -1, "input mapper: stick axis and polarity survive reload");
    bad += check(uart_role_map[0] == R_PADL && uart_bit_map[0] == 6, "input mapper: UART side and bit survive reload");
    snprintf(path, sizeof path, "%s/rgos.cfg", dir); unlink(path);
    return bad;
}

int main(int argc, char **argv)
{
    if (argc > 1 && !strcmp(argv[1], "input")) return run_input_tests() ? 1 : 0;
    if (argc > 2 && !strcmp(argv[1], "inputmap")) return run_inputmap_tests(argv[2]) ? 1 : 0;
    if (argc > 2 && !strcmp(argv[1], "lists")) return run_list_tests(argv[2]) ? 1 : 0;
    if (argc > 2 && !strcmp(argv[1], "cores")) return run_core_tests(argv[2]) ? 1 : 0;
    if (argc > 2 && !strcmp(argv[1], "wifi")) return run_wifi_tests(argv[2]) ? 1 : 0;
    int fxms = argc > 3 && argc > 2 && !strcmp(argv[2], "fx") ? atoi(argv[3]) : -1;   /* ./rgos_self <rot> fx <ms> */
    int rot = argc > 1 ? atoi(argv[1]) : 0;
    int screen = argc > 2 ? (fxms >= 0 ? SC_HOME : atoi(argv[2])) : SC_HOME, sel = argc > 3 && fxms < 0 ? atoi(argv[3]) : 0;
    struct fbi f = {0, 1280, 720, 32, 1280 * 4, 16, 8, 8, 8, 0, 8};
    if (rot == 90 || rot == 270) { f.w = 720; f.h = 1280; f.stride = 720 * 4; }
    f.p = calloc(f.h, f.stride);
    strcpy(ports[0].name, "ttyS0"); ports[0].fd = 3; ports[0].role = R_CON;
    strcpy(ports[1].name, "ttyS4"); ports[1].fd = 4; ports[1].role = R_PADL;
    ports[1].rx = 37; ports[1].nlast = 8; memcpy(ports[1].last, "\xFF\x00\x10\x00\x00\x00\x00\xFE", 8);
    strcpy(ports[2].name, "ttyS2"); ports[2].fd = 5; ports[2].role = R_MON;
    nports = 3;
    {
        static const char *const demo[] = {"Super Mario Bros (World).nes", "Contra (USA).nes", "Duck Tales.nes",
            "Mega Man 2.nes", "Metroid (USA).nes", "Zelda II - The Adventure of Link.nes", "Kirby's Adventure.nes",
            "Castlevania.nes", "Tetris.nes", "Punch-Out!!.nes", "Ninja Gaiden.nes", "Battletoads.nes"};
        for (int i = 0; i < 12; i++) strcpy(rom_name[i], demo[i]);
        rom_n = 12; rom_sel = sel; tz_sel = sel; share_mounted = 1;
        fav_n = 3;
        fav[0] = (struct recent){0, "Contra (USA).nes"};
        fav[1] = (struct recent){0, "Tetris.nes"};
        fav[2] = (struct recent){1, "Adventure.a26"};
        hist_n = 5;
        hist[0] = (struct recent){0, "Tetris.nes"};
        hist[1] = (struct recent){1, "Adventure.a26"};
        hist[2] = (struct recent){0, "Super Mario Bros (World).nes"};
        hist[3] = (struct recent){3, "Ninja Golf.a78"};
        hist[4] = (struct recent){0, "Contra (USA).nes"};
        fav_sel = hist_sel = sel;
        sys_sel = 0;
        for (int i = 0; i < NSYS; i++) vis_sys[i] = i;
        vis_n = NSYS;
        for (int i = 0; i < NSYS; i++) if (scr_has_plat(SYSTEMS[i].dir)) scr_list[scr_n++] = i;      /* Settings > Scraper */
        scr_mask = 1ull << 0 | 1ull << 2 | 1ull << 12;
        scr_sel = sel;
    }
    ev_fd[0] = 6; strcpy(ev_name[0], "axp2202-pek"); ev_cnt[0] = 2;
    ev_fd[1] = 7; strcpy(ev_name[1], "Pad Controller"); ev_cnt[1] = 18;
    begin_frame(&f, rot);
    ui_snap = 1;                                          /* screenshots show the settled state, not an animation frame */
    splash_prog = 0.62f;
    if (getenv("RGOS_DEMO")) {                            /* sample content for the list screens */
        static const char *const demo[] = {"Super Mario Bros.nes", "Legend of Zelda, The.nes", "Metroid.nes", "Contra.nes",
            "Mega Man 2.nes", "Castlevania.nes", "Kirby's Adventure.nes", "Duck Hunt.nes", "Excitebike.nes", "Ice Climber.nes"};
        share_mounted = 1; bat_pct = 80;
        for (int i = 0; i < 10; i++) snprintf(rom_name[i], sizeof rom_name[i], "%s", demo[i]);
        rom_n = 10; sys_sel = 0; vis_n = NSYS; for (int i = 0; i < NSYS; i++) vis_sys[i] = i;
        fav_n = 2; fav[0].sys = 0; strcpy(fav[0].rom, demo[1]); fav[1].sys = 0; strcpy(fav[1].rom, demo[3]);
        hist_n = 3; for (int i = 0; i < 3; i++) { hist[i].sys = i % 2; strcpy(hist[i].rom, demo[i]); }
        rom_sel = getenv("RGOS_SEL") ? atoi(getenv("RGOS_SEL")) : 1;
        flip_x = 1;
        if (getenv("RGOS_MSG")) snprintf(status_msg, sizeof status_msg, "%s", getenv("RGOS_MSG"));
    }
    if (getenv("RGOS_BENCH")) {
        struct timespec ta, tb;
        clock_gettime(CLOCK_MONOTONIC, &ta);
        for (int i = 0; i < 20; i++) draw_ui(screen, i % hv_n);
        clock_gettime(CLOCK_MONOTONIC, &tb);
        fprintf(stderr, "draw_ui: %.2f ms/frame\n",
                ((tb.tv_sec - ta.tv_sec) * 1e3 + (tb.tv_nsec - ta.tv_nsec) / 1e6) / 20);
        return 0;
    }
    draw_ui(screen, sel);
    if (fxms >= 0) {                                      /* quit effect at <ms>: static / CRT switch-off still */
        size_t len = (size_t)f.stride * f.h;
        unsigned char *snap = malloc(len);
        memcpy(snap, f.p, len);
        if (!qfx_load(snap)) return 1;
        struct timespec ta, tb;
        clock_gettime(CLOCK_MONOTONIC, &ta);
        qfx_render(fxms);
        clock_gettime(CLOCK_MONOTONIC, &tb);
        fprintf(stderr, "qfx_render(%d): %.2f ms\n", fxms, (tb.tv_sec - ta.tv_sec) * 1e3 + (tb.tv_nsec - ta.tv_nsec) / 1e6);
    }
    printf("P6\n%d %d\n255\n", f.w, f.h);
    for (int y = 0; y < f.h; y++)
        for (int x = 0; x < f.w; x++) {
            unsigned char *q = f.p + (size_t)y * f.stride + x * 4;
            putchar(q[2]); putchar(q[1]); putchar(q[0]);
        }
    return 0;
}
#else
/* Progress marker file for the bring-up log (/init's bootlog.c copies /tmp/launcher.log to the card): tells a
 * screenless failure apart (never got /dev/fb0 vs. got it but drew nothing). */
static long stage_t0 = -1;
static void stage(const char *fmt, ...)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    long t = ts.tv_sec * 1000L + ts.tv_nsec / 1000000L;
    if (stage_t0 < 0) stage_t0 = t;
    FILE *f = fopen("/tmp/launcher.log", "a");
    if (!f) return;
    fprintf(f, "[%6ld ms] ", t - stage_t0);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(f, fmt, ap);
    va_end(ap);
    fputc('\n', f);
    fclose(f);
}

/* ---- logs on the SHARE partition (readable on a PC: SHARE/logs/) ----
 *   rgos.log       launcher events: every game start, why a start failed, how a game ended (exit code, signal)
 *   retroarch.log  everything RetroArch and the core print (--verbose, stdout + stderr), one section per start
 * Both are rotated to *.old at 1 MiB. Before SHARE is mounted only /tmp/launcher.log (RAM) is written. */
#define LOG_DIR SHARE_MNT "/logs"
#define LOG_RGOS LOG_DIR "/rgos.log"
#define LOG_RA LOG_DIR "/retroarch.log"
#define LOG_RA_TMP "/tmp/retroarch.log"
#define LOG_CAP (1L << 20)

static void log_rotate(const char *path)
{
    struct stat sb;
    char old[128];
    if (stat(path, &sb) || sb.st_size < LOG_CAP) return;
    snprintf(old, sizeof old, "%s.old", path);
    rename(path, old);
}

static void log_line(const char *path, const char *msg)         /* one timestamped line, appended */
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    FILE *f = fopen(path, "a");
    if (!f) return;
    time_t wall = time(NULL);
    char when[32] = "";
    if (wall > 1700000000) strftime(when, sizeof when, " %Y-%m-%d %H:%M:%S", gmtime(&wall));
    fprintf(f, "[up %ld.%03lds%s] %s\n", (long)ts.tv_sec, ts.tv_nsec / 1000000L, when, msg);
    fclose(f);
}

/* Why did the RetroArch run that just failed stop? Looks only at the last run in the log (after the final
 * "retroarch start" header) for the causes we know, and writes a short message for the toast. Returns 1 if it
 * recognised one. Cores such as Flycast ask for an OpenGL/Vulkan context; RetroArch here only has the
 * framebuffer driver, so the core refuses to load and RetroArch exits with 1 right away. */
static int ra_fail_reason(const char *path, char *out, size_t n)
{
    char buf[24576];
    FILE *f = fopen(path, "r");
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) == 0) {
        long sz = ftell(f);
        fseek(f, sz > (long)sizeof buf - 1 ? sz - ((long)sizeof buf - 1) : 0, SEEK_SET);
    }
    size_t got = fread(buf, 1, sizeof buf - 1, f);
    fclose(f);
    buf[got] = 0;
    char *run = buf, *p;
    for (p = buf; (p = strstr(p, "===== retroarch start")) != NULL; p++) run = p;
    if (strstr(run, "Cannot use HW context") || strstr(run, "SET_HW_RENDER: Context refused")) {
        snprintf(out, n, "Needs GPU rendering (not supported yet)");
        return 1;
    }
    if (strstr(run, "Failed to load content")) {
        snprintf(out, n, "Core could not load this game");
        return 1;
    }
    return 0;
}

static void glog(const char *fmt, ...)
{
    char msg[400];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(msg, sizeof msg, fmt, ap);
    va_end(ap);
    stage("%s", msg);                                     /* /tmp/launcher.log: also in the bring-up log */
    if (!share_mounted) return;
    mkdir(LOG_DIR, 0777);
    log_rotate(LOG_RGOS);
    log_line(LOG_RGOS, msg);
}

static void hold(void)
{
    stage("hold(): nothing sensible left to do");
    for (;;) sleep(2);                                    /* nothing sensible left to do; /init keeps the board alive */
}

static long now_ms(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000L + t.tv_nsec / 1000000L;
}

static void sysfs_put(const char *path, const char *val)
{
    int fd = open(path, O_WRONLY);
    if (fd < 0) return;
    ssize_t r = write(fd, val, strlen(val));
    (void)r;
    close(fd);
}

/* v = 0/1 drive the pin, v < 0 make it an input. Already-exported pins are fine. */
static void gpio_set(int n, int v)
{
    char path[64], num[8];
    snprintf(num, sizeof num, "%d", n);
    sysfs_put("/sys/class/gpio/export", num);
    snprintf(path, sizeof path, "/sys/class/gpio/gpio%d/direction", n);
    sysfs_put(path, v < 0 ? "in" : "out");
    if (v >= 0) {
        snprintf(path, sizeof path, "/sys/class/gpio/gpio%d/value", n);
        sysfs_put(path, v ? "1" : "0");
    }
}

/* power the controller MCUs / sticks, exactly like the stock trimui_inputd does before it
 * opens the UARTs (no shell in this initramfs, so plain sysfs writes, not system()) */
static void pad_power_on(void)
{
    for (int i = 0; i < npwr; i++) gpio_set(pwr_num[i], pwr_val[i]);
    usleep(100 * 1000);
}

/* ---- boot-time overrides from the kernel command line (rgos.<key>=<value>) ----
 * Device guesses that could not be checked on hardware can be fixed without touching the code:
 * rebuild with CMDLINE="... rgos.padl=ttyAS5 rgos.padr=ttyAS7 rgos.rot=270". */
static int cmdline_find(const char *cmdline, const char *key, char *out, size_t n)
{
    char buf[2048];
    snprintf(buf, sizeof buf, "%s", cmdline);
    size_t kl = strlen(key);
    for (char *t = strtok(buf, " \t\r\n"); t; t = strtok(NULL, " \t\r\n"))
        if (!strncmp(t, key, kl) && t[kl] == '=') { snprintf(out, n, "%s", t + kl + 1); return 1; }
    return 0;
}

static const char *cmdline_override;                   /* test hook: used instead of /proc/cmdline */

static int cmdline_arg(const char *key, char *out, size_t n)
{
    char buf[2048];
    if (cmdline_override) return cmdline_find(cmdline_override, key, out, n);
    int fd = open("/proc/cmdline", O_RDONLY);
    if (fd < 0) return 0;
    ssize_t r = read(fd, buf, sizeof buf - 1);
    close(fd);
    if (r <= 0) return 0;
    buf[r] = 0;
    return cmdline_find(buf, key, out, n);
}

static int is_dev_name(const char *v)                  /* bare node name like ttyAS5: no paths */
{
    size_t n = strlen(v);
    if (!n || n > 15) return 0;
    for (; *v; v++) if (!isalnum((unsigned char)*v)) return 0;
    return 1;
}

static speed_t baud_const(int b)
{
    switch (b) {
    case 9600: return B9600;
    case 19200: return B19200;
    case 38400: return B38400;
    case 57600: return B57600;
    case 115200: return B115200;
    }
    return 0;
}

static void pwr_defaults(void)
{
    static const struct { int num, val; } pins[] = DEV_PWR_GPIOS;
    npwr = 0;
    for (int i = 0; i < (int)(sizeof pins / sizeof pins[0]) && npwr < MAX_PWR; i++, npwr++) {
        pwr_num[npwr] = pins[i].num;
        pwr_val[npwr] = pins[i].val;
    }
}

/* rgos.pwr=12,13:in  ->  GPIO 12 high, 13 input. An empty value means "touch no GPIO".
 * Replaces the profile's list; only use explicit pins after confirming the board pinout. */
static void pwr_parse(const char *v)
{
    npwr = 0;
    char buf[64];
    snprintf(buf, sizeof buf, "%s", v);
    for (char *t = strtok(buf, ","); t && npwr < MAX_PWR; t = strtok(NULL, ",")) {
        char *colon = strchr(t, ':');
        int val = 1;
        if (colon) {
            *colon++ = 0;
            if (!strcmp(colon, "in")) val = -1;
            else if (!strcmp(colon, "0") || !strcmp(colon, "1")) val = atoi(colon);
            else continue;
        }
        char *end;
        long num = strtol(t, &end, 10);
        if (end == t || *end || num < 0 || num > 4095) continue;
        pwr_num[npwr] = (int)num;
        pwr_val[npwr++] = val;
    }
}

static void config_load(void)
{
    char v[64];
    int n = 0;
    pwr_defaults();
    if (cmdline_arg("rgos.pwr", v, sizeof v)) { pwr_parse(v); n++; }
    if (cmdline_arg("rgos.padl", v, sizeof v) && is_dev_name(v)) { snprintf(pad_dev[0], sizeof pad_dev[0], "/dev/%.15s", v); n++; }
    if (cmdline_arg("rgos.padr", v, sizeof v) && is_dev_name(v)) { snprintf(pad_dev[1], sizeof pad_dev[1], "/dev/%.15s", v); n++; }
    if (cmdline_arg("rgos.baud", v, sizeof v) && baud_const(atoi(v))) {
        pad_baud = baud_const(atoi(v));
        pad_baud_alt = 0;                              /* an explicit rate is never second-guessed */
        n++;
    }
    if (cmdline_arg("rgos.tz", v, sizeof v) && tz_valid(v)) {
        tz_apply(v);                                   /* default zone; a saved choice (Settings) replaces it */
        n++;
    }
    stick_fmt = DEV_HAS_STICKS ? SF_BE16 : SF_OFF;           /* no sticks (Brick): decoder off unless rgos.stick= asks for it */
    stick_inv = DEV_STICK_INV;
    if (cmdline_arg("rgos.stick", v, sizeof v)) {
        static const char *const names[] = {"be16", "le16", "hi8", "lo8", "off"};
        for (int i = 0; i < 5; i++) if (!strcmp(v, names[i])) { stick_fmt = i; n++; }
    }
    if (cmdline_arg("rgos.stickinv", v, sizeof v)) {         /* e.g. rgos.stickinv=ly,ry ; "none" = no flips */
        static const char *const axes[] = {"lx", "ly", "rx", "ry"};
        stick_inv = 0;                                       /* replaces the device default */
        for (int i = 0; i < 4; i++) if (strstr(v, axes[i])) stick_inv |= 1u << i;
        n++;
    }
    snprintf(cfg_note, sizeof cfg_note, "%s", n ? "CMDLINE OVERRIDES ACTIVE" : "");
}

/* A pad MCU read at the wrong baud rate produces a steady stream of bytes but never a valid
 * frame. If a device has a fallback rate, swap to it after 200 such bytes and keep alternating
 * until frames appear; the first valid frame locks the rate in. */
static void baud_probe(struct port *p)
{
    if ((p->role != R_PADL && p->role != R_PADR) || !pad_baud_alt || p->frames) return;
    if (p->rx - p->probe_rx < 200) return;
    p->probe_rx = p->rx;
    p->baud_alt ^= 1;
    struct termios t;
    if (tcgetattr(p->fd, &t) == 0) {
        speed_t b = p->baud_alt ? pad_baud_alt : pad_baud;
        cfsetispeed(&t, b);
        cfsetospeed(&t, b);
        tcsetattr(p->fd, TCSANOW, &t);
        tcflush(p->fd, TCIFLUSH);
    }
    p->nwin = 0;
}

static int open_serial(const char *dev, speed_t baud)
{
    int fd = open(dev, O_RDWR | O_NOCTTY | O_NONBLOCK);
    if (fd < 0) fd = open(dev, O_RDONLY | O_NOCTTY | O_NONBLOCK);
    if (fd < 0) return -1;
    struct termios t;
    if (tcgetattr(fd, &t) == 0) {
        cfmakeraw(&t);
        if (baud) { cfsetispeed(&t, baud); cfsetospeed(&t, baud); }
        t.c_cflag |= CLOCAL | CREAD;
        t.c_cc[VMIN] = 1;                 /* with VMIN=0 an idle read returns 0, which looks like EOF */
        t.c_cc[VTIME] = 0;
        tcsetattr(fd, TCSANOW, &t);
        tcflush(fd, TCIFLUSH);            /* drop anything received at the old baud rate */
    }
    return fd;
}

static int is_serial_name(const char *n)
{
    static const char *const pre[] = {"ttyS", "ttyAS", "ttyAMA", "ttyUSB", "ttyACM", "ttyGS", 0};
    for (int i = 0; pre[i]; i++)
        if (!strncmp(n, pre[i], strlen(pre[i]))) return 1;
    return 0;
}

static int role_for(const char *path)
{
    if (!strcmp(path, CON_DEV) || !strcmp(path, CON_DEV2)) return R_CON;
    if (!strcmp(path, pad_dev[0])) return R_PADL;
    if (!strcmp(path, pad_dev[1])) return R_PADR;
    if (strstr(path, "ttyUSB") || strstr(path, "ttyACM") || strstr(path, "ttyGS")) return R_CON;
    return R_MON;
}

/* open every serial port in /dev we have not got yet; unknown ones are monitored and shown on screen */
static void port_scan(void)
{
    DIR *d = opendir("/dev");
    if (!d) return;
    struct dirent *e;
    while ((e = readdir(d))) {
        if (!is_serial_name(e->d_name) || strlen(e->d_name) >= sizeof ports[0].name) continue;
        struct port *p = 0;
        for (int i = 0; i < nports; i++) if (!strcmp(ports[i].name, e->d_name)) p = &ports[i];
        if (p && p->fd >= 0) continue;
        if (!p) {
            if (nports >= MAX_PORT) continue;
            p = &ports[nports];
            memset(p, 0, sizeof *p);
            snprintf(p->name, sizeof p->name, "%.15s", e->d_name);
            p->fd = -1;
        }
        char path[40];
        snprintf(path, sizeof path, "/dev/%.15s", e->d_name);
        p->role = role_for(path);
        int fd = open_serial(path, p->role == R_CON ? 0 : pad_baud);
        if (fd < 0) continue;
        p->fd = fd;
        if (p == &ports[nports]) nports++;
    }
    closedir(d);
}

/* read everything pending; returns 0, or -1 if the port went away */
static int port_pump(struct port *p)
{
    unsigned char b[64];
    for (;;) {
        ssize_t n = read(p->fd, b, sizeof b);
        if (n > 0) {
            for (ssize_t i = 0; i < n; i++) {
                p->rx++;
                if (p->nlast < 8) p->last[p->nlast++] = b[i];
                else { memmove(p->last, p->last + 1, 7); p->last[7] = b[i]; }
                if (p->role == R_CON) console_feed(b[i]);
                else if (p->role == R_PADL || p->role == R_PADR) pad_feed(p, b[i]);
            }
            baud_probe(p);
            continue;
        }
        if (n == 0 || (n < 0 && (errno == EAGAIN || errno == EINTR))) return 0;   /* nothing pending */
        return -1;                                                                 /* real error (EIO...) */
    }
}

/* mirror the status to the debug UART so it can be read from a PC */
static void uart_log(void)
{
    char line[300];
    int n = snprintf(line, sizeof line, "[RG OS]");
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0)
            n += snprintf(line + n, sizeof line - n, " %s/%c rx=%lu", ports[i].name,
                          "MCLR"[ports[i].role], ports[i].rx);
    for (int i = 0; i < MAX_EV; i++)
        if (ev_fd[i] > 0 && n < 250) n += snprintf(line + n, sizeof line - n, " | event%d '%s' n=%lu", i, ev_name[i], ev_cnt[i]);
    n += snprintf(line + n, sizeof line - n, "\r\n");
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0 && ports[i].role == R_CON && (!strncmp(ports[i].name, "ttyS", 4) || !strncmp(ports[i].name, "ttyAS", 5))) {
            ssize_t r = write(ports[i].fd, line, n);
            (void)r;
            break;
        }
}

/* The first-boot wizard captures each physical control in order.  Stick axes are discovered
 * from EVIOCGABS (H700) or calibrated by the existing UART range learner (Smart Pro). */
static void mapper_show_step(void)
{
    mapper_step_ms = now_ms();
    if (mapper_step < MAPPER_STEPS) {
#if defined(RGOS_EVDEV_PAD)
        const char *label = mapper_labels[mapper_step];
#else
        const char *label = uart_mapper_labels[mapper_step];
#endif
        snprintf(mapper_text, sizeof mapper_text, "INPUT %d/%d: %s", mapper_step + 1, MAPPER_STEPS, label);
    }
    else snprintf(mapper_text, sizeof mapper_text, "INPUT SETUP COMPLETE - SAVING");
    draw_msg(mapper_text); present(1);
}
static void mapper_advance(void)
{
    mapper_step++;
    if (mapper_step >= MAPPER_STEPS) {
        mapper_done = 1;
        mapper_active = 0;
        int saved = cfg_write(tz_user ? tz_cur : NULL) == 0;
        snprintf(status_msg, sizeof status_msg, saved ? "Controller mapping saved" : "Mapping not saved: SHARE unavailable");
        mapper_text[0] = 0;
        glog("input mapper: completed %d controls; save=%d", MAPPER_STEPS, saved);
        draw_msg(saved ? "Controller mapping saved" : "Mapping not saved - SHARE unavailable"); present(1);
        return;
    }
    mapper_show_step();
}
/* The first-boot wizard used to wait for input forever: if one control never arrives (a stick the kernel does not
 * expose, a button on an unexpected device) the unit looked frozen on first boot. Now it gives up on its own. */
static void mapper_watchdog(void)
{
    if (!mapper_active) return;
#if defined(RGOS_EVDEV_PAD) && DEV_HAS_STICKS
    if (mapper_step >= MAPPER_AXIS0 && mapper_step < MAPPER_STEPS) {   /* stick steps: skip them if no stick axis exists */
        int sticks = 0;
        for (int d = 0; d < MAX_EV && !sticks; d++) {
            if (ev_fd[d] <= 0 || !ev_is_pad[d]) continue;
            for (int c = 0; c < ABS_CNT; c++)
                if (c != ABS_HAT0X && c != ABS_HAT0Y && c != ABS_HAT1X && c != ABS_HAT1Y && ev_abs_valid[d][c]) { sticks = 1; break; }
        }
        if (!sticks) {
            glog("input mapper: no analog stick axes reported, skipping stick steps");
            mapper_step = MAPPER_STEPS - 1;
            mapper_advance();
            return;
        }
    }
#endif
    if (now_ms() - mapper_step_ms < MAPPER_IDLE_MS) return;
    if (mapper_step == 0) {                                      /* nothing captured at all: leave defaults, retry next boot */
        glog("input mapper: no input for %d s, giving up for this session", MAPPER_IDLE_MS / 1000);
        mapper_active = 0; mapper_gave_up = 1; mapper_text[0] = 0;
        snprintf(status_msg, sizeof status_msg, "Controller setup skipped (no input)");
        return;
    }
    glog("input mapper: stuck at step %d, keeping defaults for the rest", mapper_step + 1);
    mapper_step = MAPPER_STEPS - 1;                              /* save what was captured; rerun from Settings */
    mapper_advance();
}
static void input_mapper_start(void)
{
    mapper_active = 1; mapper_step = 0;
    mapper_uart_wait_neutral = 0;
#if defined(RGOS_EVDEV_PAD)
    mapper_wait_release = 0; mapper_wait_dev = -1;
    memset(mapper_key_down, 0, sizeof mapper_key_down);
    mapper_wait_type = mapper_wait_code = -1;
#endif
    status_msg[0] = 0;
    glog("input mapper: started for %s", DEV_NAME);
    mapper_show_step();
}
static int mapper_input_ready(void)
{
#if defined(RGOS_EVDEV_PAD)
    for (int i = 0; i < MAX_EV; i++) if (ev_fd[i] > 0 && ev_is_pad[i]) return 1;
#else
    for (int i = 0; i < nports; i++) if (ports[i].fd >= 0 &&
        (ports[i].role == R_PADL || ports[i].role == R_PADR) && ports[i].frames > 0) return 1;
#endif
    return 0;
}
static int mapper_seen_evcode(int code)
{
    for (int i = 0; i < mapper_step && i < 14; i++) if (evmap[i] == code) return 1;
    return 0;
}
static void mapper_capture_evdev(int dev, int code)
{
#if defined(RGOS_EVDEV_PAD)
    if (mapper_active && mapper_step == MAPPER_MENU_STEP && code > 0 && code <= KEY_MAX) {
        if (code == evmap[0]) {                          /* B = this unit has no MENU button (or keep the default) */
            glog("input mapper: MENU button skipped, keeping 0x%x", ev_menu_key);
        } else if (mapper_seen_evcode(code)) {
            return;                                      /* already a game button: not usable as MENU */
        } else {
            ev_menu_key = code;
            glog("input mapper: MENU button -> evdev key 0x%x", code);
        }
        mapper_wait_release = 1; mapper_wait_dev = dev;
        mapper_wait_type = EV_KEY; mapper_wait_code = code;
        mapper_advance();
        return;
    }
#endif
    if (!mapper_active || mapper_step >= 14 || code <= 0 || code > KEY_MAX || mapper_seen_evcode(code)) return;
    evmap[mapper_step] = code;
#if defined(RGOS_EVDEV_PAD)
    mapper_wait_release = 1; mapper_wait_dev = dev;
    mapper_wait_type = EV_KEY; mapper_wait_code = code;
#endif
    glog("input mapper: %s -> evdev key 0x%x", mapper_labels[mapper_step], code);
    mapper_advance();
}
static void mapper_capture_uart(int role, unsigned char edge)
{
    if (!mapper_active || mapper_step >= MAPPER_STEPS || mapper_step >= 14 || !edge) return;
    for (int bit = 0; bit < 8; bit++) if (edge & (1u << bit)) {
        int duplicate = 0;
        for (int i = 0; i < mapper_step; i++) if (uart_role_map[i] == role && uart_bit_map[i] == bit) duplicate = 1;
        if (duplicate) continue;
        uart_role_map[mapper_step] = role; uart_bit_map[mapper_step] = bit;
#if defined(RGOS_EVDEV_PAD)
        glog("input mapper: UART button step %d -> role %d bit %d", mapper_step + 1, role, bit);
#else
        glog("input mapper: %s -> %s bit %d", uart_mapper_labels[mapper_step], role == R_PADL ? "left UART" : "right UART", bit);
#endif
        mapper_advance();
        return;
    }
}
#if !defined(RGOS_EVDEV_PAD) && DEV_HAS_STICKS
static void mapper_capture_uart_axis(struct port *p)
{
    if (!mapper_active || mapper_uart_wait_neutral || mapper_step < MAPPER_AXIS0 || mapper_step >= MAPPER_STEPS || stick_fmt == SF_OFF) return;
    int logical = mapper_step - MAPPER_AXIS0;
    /* Each UART MCU owns one physical stick. Ignore the other side so incidental movement
     * cannot map the wrong stick; detect whether the requested direction came over X or Y. */
    if (p->role != (logical < 2 ? R_PADL : R_PADR)) return;
    int source = abs(p->sx) >= abs(p->sy) ? 0 : 1;
    int value = source ? p->sy : p->sx;
    if (abs(value) < 16384) return;
    for (int i = 0; i < logical; i++)
        if (uart_axis_role[i] == p->role && uart_axis_index[i] == source) return;
    uart_axis_role[logical] = p->role;
    uart_axis_index[logical] = source;
    uart_axis_sign[logical] = value < 0 ? 1 : -1;
    glog("input mapper: %s -> %s UART axis %c sign %d",
         uart_mapper_labels[mapper_step], p->role == R_PADL ? "left" : "right",
         source ? 'Y' : 'X', uart_axis_sign[logical]);
    mapper_uart_wait_neutral = 1;
    mapper_advance();
}
#endif
#if defined(RGOS_EVDEV_PAD)
static void mapper_capture_axis(int dev, int code, int value)
{
    if (!mapper_active || mapper_step < MAPPER_AXIS0 || mapper_step >= MAPPER_STEPS || code < 0 || code >= ABS_CNT || !ev_abs_valid[dev][code]) return;
    int ax = mapper_step - MAPPER_AXIS0, lo = ev_abs_min[dev][code], hi = ev_abs_max[dev][code];
    int mid = ev_abs_center[dev][code];
    int span = value < mid ? mid - lo : hi - mid;
    if (span <= 0 || abs(value - mid) < span / 2) return;
    for (int i = 0; i < ax; i++) if (ev_axis_map[i] == code) return;
    ev_axis_map[ax] = code; ev_axis_sign[ax] = value < mid ? 1 : -1;
    mapper_wait_release = 1; mapper_wait_dev = dev;
    mapper_wait_type = EV_ABS; mapper_wait_code = code;
    glog("input mapper: %s -> ABS %d (%d..%d)", mapper_labels[mapper_step], code, lo, hi);
    mapper_advance();
}
#endif

/* ---- evdev fallback: any /dev/input/event* gamepad/keys (USB pad, gpio keys, ...) ---- */
#if defined(RGOS_EVDEV_PAD)
static int evdev_keybit(const unsigned long *bits, int code)
{
    return code >= 0 && code <= KEY_MAX &&
           (bits[code / (8 * sizeof(unsigned long))] & (1UL << (code % (8 * sizeof(unsigned long)))));
}
static int evdev_absbit(const unsigned long *bits, int code)
{
    return code >= 0 && code <= ABS_MAX &&
           (bits[code / (8 * sizeof(unsigned long))] & (1UL << (code % (8 * sizeof(unsigned long)))));
}

static int evdev_is_pad_caps(const char *name, const unsigned long *keys, const unsigned long *absbits)
{
    int codes[] = {BTN_GAMEPAD, BTN_SOUTH, BTN_EAST, BTN_NORTH, BTN_WEST, BTN_TL, BTN_TR,
                   BTN_DPAD_UP, BTN_DPAD_DOWN, BTN_DPAD_LEFT, BTN_DPAD_RIGHT};
    for (size_t k = 0; k < sizeof codes / sizeof codes[0]; k++)
        if (evdev_keybit(keys, codes[k])) return 1;
    if (evdev_absbit(absbits, ABS_HAT0X) && evdev_absbit(absbits, ABS_HAT0Y)) return 1;

    /* A few device trees publish the D-pad as KEY_* on a gpio-keys node. Do not
     * classify an ordinary USB keyboard as a gamepad just because it has arrows. */
    int arrows[] = {KEY_UP, KEY_DOWN, KEY_LEFT, KEY_RIGHT}, n = 0;
    for (size_t k = 0; k < sizeof arrows / sizeof arrows[0]; k++) n += evdev_keybit(keys, arrows[k]);
    return n >= 2 && name && (strstr(name, "gpio") || strstr(name, "keypad") ||
                              strstr(name, "gamepad") || strstr(name, "joystick"));
}
#endif
static int ev_min[MAX_EV][2], ev_max[MAX_EV][2], ev_dir[MAX_EV][2];
/* ABS hat switches can repeat non-zero values while held. Track each device's
 * direction and emit navigation only when the hat changes direction. */
static int ev_hat_dir[MAX_EV][2];
static void ev_scan(void)
{
    char path[32];
    for (int i = 0; i < MAX_EV; i++) {
        if (ev_fd[i] > 0 || ev_skip[i]) continue;
        snprintf(path, sizeof path, "/dev/input/event%d", i);
        int fd = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC);
        if (fd < 0) continue;
        {   /* The virtual "RGOS Pad" (uin_open) already carries the translated layout. Reading it back would
             * run its output through evmap a second time and scramble every non-default mapping. */
            struct input_id id;
            if (ioctl(fd, EVIOCGID, &id) == 0 && id.bustype == BUS_VIRTUAL && id.vendor == 0x474f && id.product == 0x0001) {
                ev_skip[i] = 1;
                close(fd);
                continue;
            }
        }
        ev_fd[i] = fd;
        ev_cnt[i] = 0;
        memset(ev_abs_valid[i], 0, sizeof ev_abs_valid[i]);
        memset(ev_abs_center[i], 0, sizeof ev_abs_center[i]);
        memset(ev_abs_flat[i], 0, sizeof ev_abs_flat[i]);
        ev_hat_dir[i][0] = ev_hat_dir[i][1] = 0;
        ev_dir[i][0] = ev_dir[i][1] = 0;
        if (ioctl(fd, EVIOCGNAME(sizeof ev_name[i]), ev_name[i]) < 0) snprintf(ev_name[i], sizeof ev_name[i], "?");
        ev_is_pad[i] = 0;
#if defined(RGOS_EVDEV_PAD)
        {
            unsigned long keys[(KEY_MAX + 8 * sizeof(unsigned long)) / (8 * sizeof(unsigned long))];
            unsigned long absbits[(ABS_MAX + 8 * sizeof(unsigned long)) / (8 * sizeof(unsigned long))];
            memset(keys, 0, sizeof keys);
            memset(absbits, 0, sizeof absbits);
            ioctl(fd, EVIOCGBIT(EV_KEY, sizeof keys), keys);
            ioctl(fd, EVIOCGBIT(EV_ABS, sizeof absbits), absbits);
            ev_is_pad[i] = evdev_is_pad_caps(ev_name[i], keys, absbits);
            if (ev_is_pad[i]) glog("input: recognised controller source '%s' (including D-pad-only devices)", ev_name[i]);
        }
#endif
        for (int a = 0; a < 2; a++) {
            struct input_absinfo ai;
            ev_min[i][a] = -32768; ev_max[i][a] = 32767; ev_dir[i][a] = 0;
            if (ioctl(fd, EVIOCGABS(a), &ai) == 0 && ai.maximum > ai.minimum) {
                ev_min[i][a] = ai.minimum; ev_max[i][a] = ai.maximum;
            }
        }
#if defined(RGOS_EVDEV_PAD)
        if (ev_is_pad[i]) for (int a = 0; a < ABS_CNT; a++) {
            struct input_absinfo ai;
            if (ioctl(fd, EVIOCGABS(a), &ai) == 0 && ai.maximum > ai.minimum) {
                ev_abs_min[i][a] = ai.minimum;
                ev_abs_max[i][a] = ai.maximum;
                /* EVIOCGABS.value is the device's current resting position when
                 * opened; flat is the kernel-reported neutral deadzone. */
                ev_abs_center[i][a] = ai.value;
                if (ev_abs_center[i][a] < ai.minimum || ev_abs_center[i][a] > ai.maximum)
                    ev_abs_center[i][a] = ai.minimum + (ai.maximum - ai.minimum) / 2;
                ev_abs_flat[i][a] = ai.flat > 0 ? ai.flat : 0;
                ev_abs_valid[i][a] = 1;
            }
        }
#endif
    }
}

static void ev_key(int code)
{
#if defined(RGOS_EVDEV_PAD)
    for (int i = 0; i < 14; i++) if (evmap[i] == code) {
        if (i == 1 || i == 9) kpush(K_A);
        else if (i == 0) kpush(K_B);
        else if (i == 2) kpush(K_FAV);
        else if (i == 10) { kpush(K_UP); khold(K_UP, 1); }
        else if (i == 11) { kpush(K_DOWN); khold(K_DOWN, 1); }
        else if (i == 12) { kpush(K_LEFT); khold(K_LEFT, 1); }
        else if (i == 13) { kpush(K_RIGHT); khold(K_RIGHT, 1); }
        return;
    }
#endif
    switch (code) {
    case KEY_UP: case BTN_DPAD_UP: kpush(K_UP); khold(K_UP, 1); break;
    case KEY_DOWN: case BTN_DPAD_DOWN: kpush(K_DOWN); khold(K_DOWN, 1); break;
    case KEY_LEFT: case BTN_DPAD_LEFT: kpush(K_LEFT); khold(K_LEFT, 1); break;
    case KEY_RIGHT: case BTN_DPAD_RIGHT: kpush(K_RIGHT); khold(K_RIGHT, 1); break;
    case KEY_ENTER: case KEY_SPACE: case BTN_EAST: case BTN_START: kpush(K_A); break;
    case KEY_ESC: case KEY_BACKSPACE: case BTN_SOUTH: kpush(K_B); break;
    case KEY_F: case BTN_WEST: kpush(K_FAV); break;
    }
}

/* the direction an evdev key code maps to (same precedence as ev_key), for key-release handling */
static int ev_dirkey(int code)
{
#if defined(RGOS_EVDEV_PAD)
    for (int i = 10; i < 14; i++) if (evmap[i] == code) return i == 10 ? K_UP : i == 11 ? K_DOWN : i == 12 ? K_LEFT : K_RIGHT;
    for (int i = 0; i < 10; i++) if (evmap[i] == code) return K_NONE;
#endif
    switch (code) {
    case KEY_UP: case BTN_DPAD_UP: return K_UP;
    case KEY_DOWN: case BTN_DPAD_DOWN: return K_DOWN;
    case KEY_LEFT: case BTN_DPAD_LEFT: return K_LEFT;
    case KEY_RIGHT: case BTN_DPAD_RIGHT: return K_RIGHT;
    }
    return K_NONE;
}

static void ev_abs_dir(int i, int axis, int code, int value)      /* per-device calibrated stick thresholds; press edges only */
{
    int lo = ev_abs_valid[i][code] ? ev_abs_min[i][code] : ev_min[i][axis];
    int hi = ev_abs_valid[i][code] ? ev_abs_max[i][code] : ev_max[i][axis];
    int center = ev_abs_valid[i][code] ? ev_abs_center[i][code] : lo + (hi - lo) / 2;
    int flat = ev_abs_valid[i][code] ? ev_abs_flat[i][code] : 0;
    if (ev_axis_sign[axis] < 0) value = lo + hi - value;
    int neg = center - lo, pos = hi - center;
    int dz = flat;
    int base = (neg < pos ? neg : pos) / 10; /* consistent 10% software deadzone */
    if (dz < base) dz = base;
    int d = value < center - dz - neg / 4 ? -1 :
            value > center + dz + pos / 4 ? 1 : 0;
    if (d != ev_dir[i][axis]) {
        int was = axis == 0 ? (ev_dir[i][axis] < 0 ? K_LEFT : K_RIGHT) : (ev_dir[i][axis] < 0 ? K_UP : K_DOWN);
        int nw = axis == 0 ? (d < 0 ? K_LEFT : K_RIGHT) : (d < 0 ? K_UP : K_DOWN);
        if (ev_dir[i][axis]) khold(was, 0);
        if (d) { kpush(nw); khold(nw, 1); }
    }
    ev_dir[i][axis] = d;
}

static void uin_ev_passthrough(int dev, const struct input_event *e);

/* MENU button on evdev targets (RG35XX H, RG34XX-SP): the code picked in the first-boot input mapper
 * (ev_menu_key, BTN_MODE by default; KEY_MENU is also accepted while the default is in use). It is a launcher control, never a game input: a click during a game opens the
 * in-game menu and MENU + START force quits, exactly like the MENU button of the UART pads. */
static unsigned char ev_menu_held_dev[MAX_EV];
static int gm_open;                                       /* in-game menu is showing (defined with the menu below) */
static int ev_menu_code(int code)
{
#if defined(RGOS_EVDEV_PAD)
    if (code != ev_menu_key && !(ev_menu_key == BTN_MODE && code == KEY_MENU)) return 0;
    for (int i = 0; i < 14; i++) if (evmap[i] == code) return 0;     /* the player mapped it to a game button */
    return 1;
#else
    (void)code; return 0;
#endif
}
static int ev_menu_held(void)
{
    for (int i = 0; i < MAX_EV; i++) if (ev_menu_held_dev[i]) return 1;
    return 0;
}

static void ev_pump(int i)
{
    struct input_event e[16];
    for (;;) {
        ssize_t n = read(ev_fd[i], e, sizeof e);
        if (n < 0 && (errno == EAGAIN || errno == EINTR)) return;
        if (n <= 0) {
            close(ev_fd[i]); ev_fd[i] = 0; ev_is_pad[i] = 0;
            ev_hat_dir[i][0] = ev_hat_dir[i][1] = 0;
            ev_dir[i][0] = ev_dir[i][1] = 0;
            ev_menu_held_dev[i] = 0;
            khold_clear();
            return;
        }       /* device unplugged */
        for (ssize_t k = 0; k < n / (ssize_t)sizeof e[0]; k++) {
            if (e[k].type != EV_SYN) ev_cnt[i]++;
            /* Power is a system control, never forward it to RetroArch as a game button. */
            if (e[k].type == EV_KEY && e[k].code == KEY_POWER) {
                /* The press that wakes the device is queued by the PMIC driver and only read after resume.
                 * Without the quiet window it looks like a fresh "suspend" request and the panel flashes on
                 * then immediately goes back to sleep. */
                if (e[k].value == 1 && now_ms() >= resume_quiet_until) suspend_requested = 1;
                continue;
            }
#if defined(RGOS_DEVICE_RG34XXSP)
            /* Clamshell: closing the lid suspends, exactly like the power key. Opening it needs no
             * action here (the wake source resumes system_suspend()); the switch is never a game input. */
            if (e[k].type == EV_SW && e[k].code == SW_LID) {
                if (e[k].value == 1 && now_ms() >= resume_quiet_until) suspend_requested = 1;
                continue;
            }
#endif
#if defined(RGOS_EVDEV_PAD)
            if (!mapper_active && e[k].type == EV_KEY && ev_menu_code(e[k].code)) {
                if (e[k].value != 2) ev_menu_held_dev[i] = e[k].value != 0;
                continue;
            }
            if (mapper_active && ev_is_pad[i] && e[k].type == EV_KEY) {
                if (e[k].code <= KEY_MAX) {
                    if (e[k].value == 0) mapper_key_down[i][e[k].code] = 0;
                    else if (e[k].value == 1) mapper_key_down[i][e[k].code] = 1;
                }
                if (mapper_wait_release) {
                    if (mapper_wait_type != EV_KEY) continue;
                    int held = 0;
                    for (int d = 0; d < MAX_EV; d++) if (ev_is_pad[d]) {
                        for (int c = 0; c <= KEY_MAX; c++) {
                            if (mapper_key_down[d][c]) { held = 1; break; }
                        }
                        if (held) break;
                    }
                    if (!held) {
                        mapper_wait_release = 0; mapper_wait_dev = -1;
                        mapper_wait_type = mapper_wait_code = -1;
                    }
                    continue;
                }
                if (e[k].value == 1) mapper_capture_evdev(i, e[k].code);
                continue;
            }
#endif
#if defined(RGOS_EVDEV_PAD)
            if (mapper_active && ev_is_pad[i] && e[k].type == EV_ABS) {
                int step = mapper_step, c = e[k].code, v = e[k].value;
                if (mapper_wait_release) {
                    if (i == mapper_wait_dev && mapper_wait_type == EV_ABS && c == mapper_wait_code) {
                        if (c == ABS_HAT0X || c == ABS_HAT0Y) {
                            if (v == 0) {
                                int held = 0;
                                for (int d = 0; d < MAX_EV; d++) if (ev_is_pad[d]) {
                                    for (int key = 0; key <= KEY_MAX; key++) {
                                        if (mapper_key_down[d][key]) { held = 1; break; }
                                    }
                                    if (held) break;
                                }
                                if (!held) { mapper_wait_release = 0; mapper_wait_dev = -1; mapper_wait_type = mapper_wait_code = -1; }
                            }
                        } else if (ev_abs_valid[i][c]) {
                            int mid = ev_abs_min[i][c] + (ev_abs_max[i][c] - ev_abs_min[i][c]) / 2;
                            if (abs(v - mid) < (ev_abs_max[i][c] - ev_abs_min[i][c]) / 4) {
                                int held = 0;
                                for (int d = 0; d < MAX_EV; d++) if (ev_is_pad[d]) {
                                    for (int key = 0; key <= KEY_MAX; key++) {
                                        if (mapper_key_down[d][key]) { held = 1; break; }
                                    }
                                    if (held) break;
                                }
                                if (!held) { mapper_wait_release = 0; mapper_wait_dev = -1; mapper_wait_type = mapper_wait_code = -1; }
                            }
                        }
                    }
                    continue;
                }
                if ((step == 10 && c == ABS_HAT0Y && v < 0) ||
                    (step == 11 && c == ABS_HAT0Y && v > 0) ||
                    (step == 12 && c == ABS_HAT0X && v < 0) ||
                    (step == 13 && c == ABS_HAT0X && v > 0)) {
                    mapper_wait_release = 1; mapper_wait_dev = i;
                    mapper_wait_type = EV_ABS; mapper_wait_code = c;
                    glog("input mapper: %s -> hat axis %d", mapper_labels[step], c);
                    mapper_advance();
                } else mapper_capture_axis(i, c, v);
                continue;
            }
#endif
            if (mapper_active) continue;
            if (ev_is_pad[i] && !gm_open) uin_ev_passthrough(i, &e[k]);   /* the menu owns the pad: the frozen game must not queue it */
            if (e[k].type == EV_KEY && e[k].value == 0) khold(ev_dirkey(e[k].code), 0);
            else if (e[k].type == EV_KEY && e[k].value == 1) { ev_total++; ev_lastcode = e[k].code; ev_key(e[k].code); }
            else if (e[k].type == EV_ABS) {
                if (e[k].code == ABS_HAT0X || e[k].code == ABS_HAT0Y) {
                    int axis = e[k].code == ABS_HAT0X ? 0 : 1;
                    int dir = e[k].value < 0 ? -1 : e[k].value > 0 ? 1 : 0;
                    if (dir != ev_hat_dir[i][axis]) {
                        int was = axis == 0 ? (ev_hat_dir[i][axis] < 0 ? K_LEFT : K_RIGHT) : (ev_hat_dir[i][axis] < 0 ? K_UP : K_DOWN);
                        int nw = axis == 0 ? (dir < 0 ? K_LEFT : K_RIGHT) : (dir < 0 ? K_UP : K_DOWN);
                        if (ev_hat_dir[i][axis]) khold(was, 0);
                        if (dir) {
                            ev_total++;
                            kpush(nw); khold(nw, 1);
                        }
                    }
                    ev_hat_dir[i][axis] = dir;
                }
                else if (e[k].code == ev_axis_map[0] || e[k].code == ev_axis_map[1])
                    ev_abs_dir(i, e[k].code == ev_axis_map[0] ? 0 : 1, e[k].code, e[k].value);
            }
        }
    }
}

/* ---- SHARE mount, virtual gamepad, game launch ---- */
/* create /share/roms/<system> for every system, plus the folders RetroArch writes to (idempotent) */
static void share_make_dirs(void)
{
    static const char *const dirs[] = {"/share/roms", "/share/saves", "/share/states", "/share/bios",
                                       "/share/screenshots", "/share/logs", 0};
    char path[160];
    for (int i = 0; dirs[i]; i++) mkdir(dirs[i], 0777);
    core_make_dirs();
    /* Provision the complete diagnostics directory as soon as SHARE mounts.  Some logs
       are event-driven (Wi-Fi attempts and game launches), so empty files are intentional. */
    static const char *const logs[] = {"boot.log", "dmesg.log", "share.log", "modload.log",
        "updater.log", "launcher-progress.log", "rgos.log", "retroarch.log", "wifi.log", 0};
    for (int i = 0; logs[i]; i++) {
        snprintf(path, sizeof path, SHARE_MNT "/logs/%s", logs[i]);
        int fd = open(path, O_WRONLY | O_CREAT, 0666);
        if (fd >= 0) close(fd);
    }
    for (int i = 0; i < NSYS; i++) {
        snprintf(path, sizeof path, SHARE_MNT "/roms/%s", SYSTEMS[i].dir);
        mkdir(path, 0777);
    }
}

static int share_try_mount(void)
{
    if (share_mounted) return 1;
    if (!access(RGOS_SHARE_BUSY, F_OK)) return 0;         /* first-boot job (run by /init) still busy */
    char dev[300] = "";
    DIR *d = opendir("/sys/class/block");
    struct dirent *e;
    while (d && (e = readdir(d)) && !dev[0]) {
        char p[300], line[160];
        snprintf(p, sizeof p, "/sys/class/block/%s/uevent", e->d_name);
        FILE *f = fopen(p, "r");
        if (!f) continue;
        while (fgets(line, sizeof line, f)) {
            if (strncasecmp(line, "PARTNAME=", 9)) continue;
            char *value = line + 9;
            size_t len = strcspn(value, "\\r\\n");
            /* Some kernels quote GPT PARTNAME values in sysfs uevents. */
            if (len >= 2 && value[0] == '"' && value[len - 1] == '"') {
                value++;
                len -= 2;
            }
            if (len == 5 && !strncasecmp(value, "SHARE", 5))
                snprintf(dev, sizeof dev, "/dev/%s", e->d_name);
        }
        fclose(f);
    }
    if (d) closedir(d);
    if (!dev[0]) {
        /* SHARE was created by this boot's first-boot job and added to the running kernel (BLKPG): sysfs has no
         * PARTNAME for it until the next boot, so /init leaves the device name in RGOS_SHARE_DEV. */
        char name[64] = "", node[96];
        FILE *f = fopen(RGOS_SHARE_DEV, "r");
        if (f) { if (fscanf(f, "%63[A-Za-z0-9]", name) != 1) name[0] = 0; fclose(f); }
        if (name[0] && (size_t)snprintf(node, sizeof node, "/dev/%s", name) < sizeof node && !access(node, F_OK))
            snprintf(dev, sizeof dev, "%s", node);
    }
    if (!dev[0]) return 0;
    mkdir(SHARE_MNT, 0755);
    if (mount(dev, SHARE_MNT, "exfat", MS_NOATIME, NULL) == 0 ||
        mount(dev, SHARE_MNT, "auto", MS_NOATIME, NULL) == 0) {
        share_mounted = 1;
        share_make_dirs();
        fprintf(stderr, "RG OS: mounted SHARE (%s) on " SHARE_MNT "\\n", dev);
    } else {
        fprintf(stderr, "RG OS: mount %s on " SHARE_MNT " failed: %s\\n", dev, strerror(errno));
    }
    return share_mounted;
}

/* Load the saved timezone once SHARE can be mounted (it may not be at first, see RGOS_SHARE_BUSY). */
static void tz_sync(void)
{
    if (!tz_loaded && share_try_mount()) tz_load();
}

static void clock_toggle(void)                         /* Settings > General: 12 / 24 hour clock, apply now, store */
{
    tz_sync();
    clock12 = !clock12;
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}

static void theme_change(int dir)                      /* Settings > Customizability: next (+1) / previous (-1) colour scheme, apply now, store */
{
    tz_sync();
    theme_apply((theme + dir + NTHEMES) % NTHEMES);
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}

static int led_write(const char *name, const char *val)
{
    char p[300];
    snprintf(p, sizeof p, "%s/%s", led_dir, name);
    int fd = open(p, O_WRONLY);
    if (fd < 0) return -1;
    size_t n = strlen(val);
    ssize_t w = write(fd, val, n);
    close(fd);
    return w == (ssize_t)n ? 0 : -1;
}

/* Put a solid colour on one LED target of the TrimUI led_anim driver: "lr" (both rings), "l" or "r"
 * (effect 4 = static colour, endless). 0 = written, -1 = a write failed. */
__attribute__((unused)) static int led_set(const char *side, int color)
{
    char name[32], hex[16];
    snprintf(hex, sizeof hex, "%s\n", LEDS[color].hex);
    int rc = 0;
    snprintf(name, sizeof name, "effect_rgb_hex_%s", side);
    rc |= led_write(name, hex);
    snprintf(name, sizeof name, "effect_cycles_%s", side);
    rc |= led_write(name, "-1\n");
    snprintf(name, sizeof name, "effect_duration_%s", side);
    rc |= led_write(name, "1000\n");
    snprintf(name, sizeof name, "effect_%s", side);
    rc |= led_write(name, "4\n");
    return rc ? -1 : 0;
}

/* Put the chosen colours on the stick LED rings: 0 = written, -1 = no LED controller here / a write failed.
 * Never retried in a loop: led_dirty is cleared either way. */
__attribute__((unused)) static int led_apply(void)
{
    led_dirty = 0;
    led_shown[0] = led_shown[1] = -1;                 /* follow mode writes its colours again */
#if defined(RGOS_EVDEV_PAD)
    return -1;
#else
    int rc = 0;
    if (led_split) {
        rc |= led_set("l", led_color);
        rc |= led_set("r", led_color_r);
    } else {
        rc |= led_set("lr", led_color);
    }
    rc |= led_write("effect_enable", "1\n");
    if (rc) glog("led: could not write %s/effect_* (no LED controller, or a different interface)", led_dir);
    return rc ? -1 : 0;
#endif
}

#if !defined(RGOS_EVDEV_PAD)
static void led_changed(void)                         /* apply (main loop) and store */
{
    led_dirty = 1;
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}
#endif

/* Settings > Customizability: next (+1) / previous (-1) colour. right = the right stick (split only) */
static void led_change(int right, int dir)
{
#if defined(RGOS_EVDEV_PAD)
    (void)right; (void)dir;
#else
    tz_sync();
    int *c = right ? &led_color_r : &led_color;
    *c = (*c + dir + NLEDS) % NLEDS;
    led_changed();
#endif
}

#if !defined(RGOS_EVDEV_PAD)
static void led_split_toggle(void)
{
    tz_sync();
    led_split = !led_split;
    if (led_split) led_color_r = led_color;           /* start from what both rings show now */
    led_changed();
}

static void led_follow_toggle(void)
{
    tz_sync();
    led_follow = !led_follow;
    led_changed();                                    /* turning it off restores the chosen colours */
}
#endif

/* Follow mode: the colour that covers most of logical columns x0..x1 of f, as RRGGBB at full brightness.
 * Pixels vote by hue on a coarse grid. Dark and grey pixels do not vote; with almost no colour on screen
 * the result is a neutral white as bright as the picture (black screen = LEDs off). */
__attribute__((unused)) static int screen_color(const struct fbi *f, int x0, int x1)
{
    enum { COLS = 32, ROWS = 24, HUES = 12 };
    long n[HUES] = {0}, sr[HUES] = {0}, sg[HUES] = {0}, sb[HUES] = {0}, light = 0;
    int bp = f->bpp / 8;
    for (int j = 0; j < ROWS; j++)
        for (int i = 0; i < COLS; i++) {
            int x = x0 + (x1 - x0) * (2 * i + 1) / (2 * COLS), y = LH * (2 * j + 1) / (2 * ROWS), px, py;
            switch (ROT) {                            /* same mapping as lput() */
            case 90:  px = f->w - 1 - y; py = x; break;
            case 180: px = f->w - 1 - x; py = f->h - 1 - y; break;
            case 270: px = y; py = f->h - 1 - x; break;
            default:  px = x; py = y;
            }
            uint32_t v = 0;
            const unsigned char *q = f->p + (size_t)py * f->stride + (size_t)px * bp;
            if (bp == 4) memcpy(&v, q, 4);
            else { uint16_t t; memcpy(&t, q, 2); v = t; }
            int r = (int)((v >> f->ro) & ((1u << f->rl) - 1)) * 255 / ((1 << f->rl) - 1);
            int g = (int)((v >> f->go) & ((1u << f->gl) - 1)) * 255 / ((1 << f->gl) - 1);
            int b = (int)((v >> f->bo) & ((1u << f->bl) - 1)) * 255 / ((1 << f->bl) - 1);
            int hi = r > g ? (r > b ? r : b) : (g > b ? g : b);
            int lo = r < g ? (r < b ? r : b) : (g < b ? g : b);
            int d = hi - lo;
            light += hi;
            if (hi < 48 || d * 3 < hi) continue;      /* too dark or too grey to count */
            int h = hi == r ? 60 * (g - b) / d : hi == g ? 120 + 60 * (b - r) / d : 240 + 60 * (r - g) / d;
            int k = ((h + 360 + 15) % 360) / 30;
            n[k]++; sr[k] += r; sg[k] += g; sb[k] += b;
        }
    int best = 0;
    for (int k = 1; k < HUES; k++) if (n[k] > n[best]) best = k;
    if (n[best] < COLS * ROWS / 20) {                 /* under 5 % of the picture: no real colour */
        int w = (int)(light / (COLS * ROWS));
        return w < 16 ? 0 : w << 16 | w << 8 | w;
    }
    long r = sr[best] / n[best], g = sg[best] / n[best], b = sb[best] / n[best];
    long hi = r > g ? (r > b ? r : b) : (g > b ? g : b);
    return (int)(r * 255 / hi) << 16 | (int)(g * 255 / hi) << 8 | (int)(b * 255 / hi);
}

/* half way from the colour on the ring to the new one, so the rings fade and do not flicker */
static int led_blend(int from, int to)
{
    if (from < 0) return to;
    int out = 0;
    for (int sh = 0; sh <= 16; sh += 8) {
        int a = from >> sh & 255, b = to >> sh & 255, d = b - a;
        out |= (d > -8 && d < 8 ? b : a + d / 2) << sh;
    }
    return out;
}

/* one step of follow mode; f = what is on screen. Only changed colours are written. */
__attribute__((unused)) static void led_follow_step(const struct fbi *f)
{
    for (int i = 0; i < (led_split ? 2 : 1); i++) {
        int x0 = led_split && i ? LW / 2 : 0, x1 = led_split && !i ? LW / 2 : LW;
        int c = led_blend(led_shown[i], screen_color(f, x0, x1));
        if (c == led_shown[i]) continue;
        const char *side = led_split ? (i ? "r" : "l") : "lr";
        char name[32], hex[16];
        snprintf(hex, sizeof hex, "%06X\n", c);
        snprintf(name, sizeof name, "effect_rgb_hex_%s", side);
        int rc = led_write(name, hex);
        snprintf(name, sizeof name, "effect_%s", side);
        rc |= led_write(name, "4\n");                 /* the driver picks the new colour up with the effect */
        if (!rc) led_shown[i] = c;
    }
}

static void home_changed(void)                        /* Settings > Customizability > Home layout: apply and store */
{
    tz_sync();
    home_rebuild();
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}

static void hl_toggle(int row)                        /* A on a row: cycle the column count, show / hide a button, or reset */
{
    if (row == 0) {
        home_classic = !home_classic;
    } else if (row == 1) {
        home_cols = home_cols >= HOME_COLS_MAX ? HOME_COLS_MIN : home_cols + 1;
    } else if (row <= NBTN + 1) {
        int b = home_order[row - 2];
        if (b == HB_SETTINGS) { snprintf(status_msg, sizeof status_msg, "Settings must stay visible"); return; }
        home_hidden ^= 1u << b;
    } else {
        home_reset();
    }
    home_changed();
}

static int hl_move(int row, int dir)                  /* L/R: change the column count, or move a button up (-1) / down (+1); returns the selected row */
{
    if (row == 0) {
        home_classic = !home_classic;
    } else if (row == 1) {
        home_cols += dir;
        if (home_cols < HOME_COLS_MIN) home_cols = HOME_COLS_MAX;
        if (home_cols > HOME_COLS_MAX) home_cols = HOME_COLS_MIN;
    } else if (row <= NBTN + 1) {
        int p = row - 2, q = p + (dir < 0 ? -1 : 1);
        if (q < 0 || q >= NBTN) return row;
        int t = home_order[p]; home_order[p] = home_order[q]; home_order[q] = t;
        row = q + 2;
    } else {
        return row;
    }
    home_changed();
    return row;
}

static void bright_change(int dir, int wrap)           /* Settings > General: one step up (+1) / down (-1), apply now, store. wrap: A key, goes round from the dimmest step to 100 % */
{
    char p[352];
    if (!bl_find(p, sizeof p)) {
        snprintf(status_msg, sizeof status_msg, "No adjustable backlight found");
        return;
    }
    tz_sync();
    int v = (bright ? bright : 100) + dir * BRIGHT_STEP; /* never set: the panel is assumed to be at full */
    if (v > 100) v = 100;
    if (v < BRIGHT_STEP) v = wrap ? 100 : BRIGHT_STEP;
    bright = v;
    bl_apply();
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}

static void stick_recal(void)                          /* forget the learned centre/range: the next STICK_CAL frames measure it again */
{
    for (int k = 0; k < nports; k++) {
        if (ports[k].role != R_PADL && ports[k].role != R_PADR) continue;
        memset(ports[k].ax, 0, sizeof ports[k].ax);
        ports[k].sx = ports[k].sy = 0;
        ports[k].nav[0] = ports[k].nav[1] = 0;
    }
}

static void ctl_toggle(int i)                          /* Settings > Controller: flip an axis (apply now, store) or recalibrate */
{
    if (i == 2) {
        stick_recal();
        snprintf(status_msg, sizeof status_msg, "Recalibrating: let go of the sticks");
        return;
    }
    if (i == 3) { input_mapper_start(); return; }
    tz_sync();                                         /* never overwrite a saved zone we have not read yet */
    if (i == 0) flip_x = !flip_x; else flip_y = !flip_y;
    snprintf(status_msg, sizeof status_msg, cfg_write(tz_user ? tz_cur : NULL) == 0 ? "Saved" :
             "Not saved (no SHARE partition): this session only");
}

/* ---- RetroArch payload (legacy, images built before the RG OS squashfs/ext4 partition) ----
 * Too big for boot.img, so build.sh stored it raw (4 KiB header "RGOSPAY1" + le64 size, then a newc
 * cpio) at the start of the DEV_PAYLOAD_PART partition of the SD card ("boot-resource"; "userdata" on the Smart Pro S). The first game start unpacks it
 * into the RAM root file system, which gives /bin/retroarch, the core and libraries in /lib, and /etc/retroarch.cfg.
 * It is read from the whole disk device, because first-boot setup shrinks boot-resource and userdata
 * to 64 MiB each; the payload can span both reserved regions. */
#define PAY_MAGIC "RGOSPAY1"
#define PAY_HDR 4096
#define PAY_MAX (128ULL << 20)

static unsigned char pay_buf[1 << 16], pay_cp[1 << 16];
static size_t pay_len, pay_at;
static uint64_t pay_pos, pay_end;
static int pay_fd = -1;
/* /cores-pre/<core>_libretro.so.zip entries (buildbot packages) are not unpacked into RAM: with pay_cores_ok set they are
 * streamed to <SHARE>/cores/install/ instead, otherwise skipped. A failure there is not fatal for the payload. */
static int pay_cores_ok, pay_cores_failed, pay_show;
static uint64_t pay_base, pay_size, pay_shown;

static int payload_locate(char *disk, size_t dn, uint64_t *off)
{
    for (int n = 0; n < 4; n++) {
        char p[96], ty[16] = "";
        snprintf(p, sizeof p, "/sys/block/mmcblk%d/device/type", n);
        FILE *f = fopen(p, "r");
        if (!f) continue;
        if (!fgets(ty, sizeof ty, f)) ty[0] = 0;
        fclose(f);
        if (ty[0] != 'S' || ty[1] != 'D' || (ty[2] != '\n' && ty[2] != 0)) continue;   /* SD only */
        for (int k = 1; k <= 16; k++) {
            char line[160];
            int hit = 0;
            snprintf(p, sizeof p, "/sys/class/block/mmcblk%dp%d/uevent", n, k);
            f = fopen(p, "r");
            if (!f) continue;
            while (fgets(line, sizeof line, f))
                if (!strncasecmp(line, "PARTNAME=" DEV_PAYLOAD_PART, 9 + sizeof DEV_PAYLOAD_PART - 1) &&
                    (line[9 + sizeof DEV_PAYLOAD_PART - 1] == '\n' || !line[9 + sizeof DEV_PAYLOAD_PART - 1])) hit = 1;
            fclose(f);
            if (!hit) continue;
            unsigned long long st = 0;
            snprintf(p, sizeof p, "/sys/class/block/mmcblk%dp%d/start", n, k);
            f = fopen(p, "r");
            int ok = f && fscanf(f, "%llu", &st) == 1;
            if (f) fclose(f);
            if (!ok) continue;
            snprintf(disk, dn, "mmcblk%d", n);
            *off = (uint64_t)st * 512;
            return 0;
        }
    }
    return -1;
}

/* read n bytes of the payload stream into dst (dst == NULL: skip them) */
static int pay_read(void *dst, size_t n)
{
    unsigned char *d = dst;
    while (n) {
        if (pay_at == pay_len) {
            if (pay_pos >= pay_end) return -1;
            size_t want = sizeof pay_buf;
            if (pay_end - pay_pos < want) want = (size_t)(pay_end - pay_pos);
            ssize_t r = pread(pay_fd, pay_buf, want, (off_t)pay_pos);
            if (r < 0 && errno == EINTR) continue;
            if (r <= 0) return -1;
            pay_pos += (uint64_t)r;
            pay_len = (size_t)r;
            pay_at = 0;
                    }
        size_t c = pay_len - pay_at;
        if (c > n) c = n;
        if (d) { memcpy(d, pay_buf + pay_at, c); d += c; }
        pay_at += c;
        n -= c;
    }
    return 0;
}

static unsigned long pay_hex(const unsigned char *p)
{
    char b[9];
    memcpy(b, p, 8);
    b[8] = 0;
    return strtoul(b, NULL, 16);
}

/* ---- RG OS partition (squashfs / ext4) ----
 * Current images keep RetroArch, the C runtime and the preinstalled cores in a read-only partition that stage 1
 * (init/stage1.c) mounts on /rgos and links into /bin, /lib and /etc. There is nothing to unpack: a game can start at
 * once, and the preinstall pass only copies the buildbot packages in /rgos/cores-pre to <SHARE>/cores/install/. */
#define RGOSFS_MARK  "/rgos/.rgosfs"
#define RGOSFS_CORES "/rgos/cores-pre"

static int rgosfs_cores_copy(void)
{
    DIR *d = opendir(RGOSFS_CORES);
    if (!d) {
        snprintf(status_msg, sizeof status_msg, "No preinstalled cores in the image");
        return -1;
    }
    struct dirent *e;
    uint64_t total = 0, done = 0, shown = 0;
    while ((e = readdir(d))) {                           /* pass 1: total size, for the progress bar */
        char sp[300];
        struct stat st;
        snprintf(sp, sizeof sp, RGOSFS_CORES "/%s", e->d_name);
        if (e->d_name[0] != '.' && !stat(sp, &st) && S_ISREG(st.st_mode)) total += (uint64_t)st.st_size;
    }
    rewinddir(d);
    if (!total) total = 1;
    while ((e = readdir(d))) {
        char sp[300], cp[300];
        struct stat st;
        snprintf(sp, sizeof sp, RGOSFS_CORES "/%s", e->d_name);
        if (e->d_name[0] == '.' || stat(sp, &st) || !S_ISREG(st.st_mode)) continue;
        snprintf(cp, sizeof cp, "%s/install/%s", cores_dir, e->d_name);
        int in = open(sp, O_RDONLY | O_CLOEXEC);
        int out = in < 0 ? -1 : open(cp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (out < 0) { if (in >= 0) close(in); pay_cores_failed++; continue; }
        int ok = 1;
        for (;;) {
            ssize_t r = read(in, pay_cp, sizeof pay_cp);
            if (r < 0 && errno == EINTR) continue;
            if (r <= 0) { ok = r == 0; break; }
            if (write(out, pay_cp, (size_t)r) != r) { ok = 0; break; }
            done += (uint64_t)r;
            if (pay_show && done - shown >= (4ULL << 20)) {          /* progress bar: writing is 0..70 % */
                shown = done;
                splash_prog = 0.7f * (float)done / (float)total;
                draw_ui(SC_SPLASH, 0);
                present(0);
            }
        }
        close(in);
        if (close(out)) ok = 0;
        if (!ok) { unlink(cp); pay_cores_failed++; }
    }
    closedir(d);
    return 0;
}

static int payload_load(void)
{
    if (!access(RGOSFS_MARK, F_OK)) {                    /* squashfs/ext4 partition: already there */
        if (access("/bin/retroarch", X_OK)) {
            snprintf(status_msg, sizeof status_msg, "RetroArch missing from the RG OS partition");
            return -1;
        }
        return pay_cores_ok ? rgosfs_cores_copy() : 0;
    }
    if (!pay_cores_ok && !access("/tmp/payload.ok", F_OK)) return 0;   /* already unpacked (a core preinstall pass re-reads it to stream the cores) */
    char disk[32], dev[48];
    uint64_t off = 0;
    if (payload_locate(disk, sizeof disk, &off)) {
        snprintf(status_msg, sizeof status_msg, "Payload partition not found");
        return -1;
    }
    snprintf(dev, sizeof dev, "/dev/%s", disk);
    pay_fd = open(dev, O_RDONLY | O_CLOEXEC);
    unsigned char h[16];
    if (pay_fd < 0 || pread(pay_fd, h, 16, (off_t)off) != 16 || memcmp(h, PAY_MAGIC, 8)) {
        snprintf(status_msg, sizeof status_msg, "No payload on SD card");
        goto fail;
    }
    uint64_t size = 0;
    for (int i = 7; i >= 0; i--) size = size << 8 | h[8 + i];
    if (!size || size > PAY_MAX) {
        snprintf(status_msg, sizeof status_msg, "Bad payload size");
        goto fail;
    }
    pay_pos = off + PAY_HDR;
    pay_end = pay_pos + size;
    pay_len = pay_at = 0;
    pay_base = pay_shown = pay_pos;
    pay_size = size;

    for (;;) {                                           /* newc cpio: 110 byte header, name, data */
        unsigned char hd[110], nm[256];
        if (pay_read(hd, sizeof hd) || memcmp(hd, "070701", 6)) goto bad;
        unsigned long mode = pay_hex(hd + 14), fsz = pay_hex(hd + 54), nsz = pay_hex(hd + 94);
        if (nsz < 2 || nsz > sizeof nm - 2) goto bad;
        nm[0] = '/';
        if (pay_read(nm + 1, nsz) || pay_read(NULL, (4 - (110 + nsz) % 4) % 4)) goto bad;
        if (!strcmp((char *)nm + 1, "TRAILER!!!")) break;
        if (strstr((char *)nm, "..")) goto bad;
        unsigned long rem = fsz;                         /* data bytes still unread */
        if ((mode & S_IFMT) == S_IFDIR) {
            mkdir((char *)nm, 0755);
        } else if ((mode & S_IFMT) == S_IFREG && !strncmp((char *)nm, "/cores-pre/", 11)) {
            char cp[260];
            snprintf(cp, sizeof cp, "%s/install/%s", cores_dir, (char *)nm + 11);
            int fd = pay_cores_ok ? open(cp, O_WRONLY | O_CREAT | O_TRUNC, 0644) : -1;
            if (pay_cores_ok && fd < 0) pay_cores_failed++;
            for (unsigned long left = fsz; left;) {
                size_t c = left > sizeof pay_cp ? sizeof pay_cp : left;
                if (pay_read(pay_cp, c)) { if (fd >= 0) close(fd); goto bad; }
                if (fd >= 0 && write(fd, pay_cp, c) != (ssize_t)c) { close(fd); unlink(cp); fd = -1; pay_cores_failed++; }
                left -= c;
                if (pay_show && pay_pos - pay_shown >= (4ULL << 20)) {   /* progress bar: writing is 0..70 % */
                    pay_shown = pay_pos;
                    splash_prog = 0.7f * (float)(pay_pos - pay_base) / (float)pay_size;
                    draw_ui(SC_SPLASH, 0);
                    present(0);
                }
            }
            if (fd >= 0) close(fd);
            rem = 0;
        } else if ((mode & S_IFMT) == S_IFREG) {
            int fd = open((char *)nm, O_WRONLY | O_CREAT | O_TRUNC, mode & 0777);
            if (fd < 0) goto bad;
            for (unsigned long left = fsz; left;) {
                size_t c = left > sizeof pay_cp ? sizeof pay_cp : left;
                if (pay_read(pay_cp, c) || write(fd, pay_cp, c) != (ssize_t)c) { close(fd); goto bad; }
                left -= c;
            }
            close(fd);
            rem = 0;
        }
        if (pay_read(NULL, rem + (4 - fsz % 4) % 4)) goto bad;   /* unread data + cpio padding */
    }
    close(pay_fd);
    pay_fd = -1;
    if (access("/bin/retroarch", X_OK)) goto bad;
    close(open("/tmp/payload.ok", O_WRONLY | O_CREAT, 0600));
    return 0;
bad:
    snprintf(status_msg, sizeof status_msg, "Payload unpack failed (%s)", strerror(errno));
    unlink("/bin/retroarch");                            /* never leave a half-unpacked tree looking usable */
fail:
    if (pay_fd >= 0) close(pay_fd);
    pay_fd = -1;
    return -1;
}

/* Preinstalled cores: build.sh packs the libretro buildbot packages into the payload (cores-pre/). The first launcher
 * start with SHARE mounted streams them to cores/install/, unpacks and moves them into cores/, then writes
 * cores/.preinstalled so the pass never runs again (a core deleted from SHARE stays deleted). */
static int cores_pre_done;
static void cores_preinstall(void)
{
    char mark[220], dir[220];
    if (cores_pre_done || !share_mounted) return;
    cores_pre_done = 1;                                  /* one try per launcher start */
    snprintf(mark, sizeof mark, "%s/.preinstalled", cores_dir);
    if (!access(mark, F_OK)) return;
    core_make_dirs();
    snprintf(dir, sizeof dir, "%s/install", cores_dir);
    pay_cores_ok = 1; pay_show = 1; pay_cores_failed = 0; splash_prog = 0;
    int r = payload_load();
    pay_cores_ok = 0; pay_show = 0;
    if (r < 0) { stage("core preinstall: payload: %s", status_msg); return; }
    int done = 0, bad = pay_cores_failed;
    for (int i = 0; i < NCORES; i++) {
        char zip[240], src[240], dst[240];
        snprintf(zip, sizeof zip, "%s/%s.zip", dir, CORES[i].file);
        if (access(zip, R_OK)) continue;
        core_pkg_path(CORES[i].file, src, sizeof src);
        core_path(CORES[i].file, dst, sizeof dst);
        splash_prog = 0.7f + 0.3f * (float)(i + 1) / NCORES;
        draw_ui(SC_SPLASH, 0);
        present(0);
        const char *const uz[] = {"/bin/unzip", "-o", "-qq", zip, "-d", dir, NULL};
        int ur = run_cmd(uz, NULL, 0, 300);
        unlink(zip);
        if (core_installed(i)) { unlink(src); continue; }
        if (ur == 0 && core_elf_ok(src) && (chmod(src, 0755), rename(src, dst) == 0)) done++;
        else { unlink(src); bad++; stage("core preinstall: %s failed", CORES[i].file); }
    }
    sync();
    stage("core preinstall: %d installed, %d failed", done, bad);
    snprintf(status_msg, sizeof status_msg, bad ? "Installed %d cores, %d failed" : "Installed %d cores", done, bad);
    if (!bad) close(open(mark, O_WRONLY | O_CREAT, 0644));
}

/* The pad MCUs are UARTs, RetroArch wants an input device: mirror the pad state into a uinput
 * gamepad (joydev numbering follows the key codes: SOUTH 0, EAST 1, NORTH 2, WEST 3, TL 4, TR 5,
 * TL2 6, TR2 7, SELECT 8, START 9, DPAD UP/DOWN/LEFT/RIGHT 10-13 - see /etc/retroarch.cfg). */
static const struct { int role, bit, code; } PADBTN[] = {
    {R_PADR, 5, BTN_SOUTH}, {R_PADR, 4, BTN_EAST}, {R_PADR, 2, BTN_NORTH}, {R_PADR, 3, BTN_WEST},
    {R_PADL, 0, BTN_TL}, {R_PADR, 0, BTN_TR}, {R_PADL, 1, BTN_TL2}, {R_PADR, 1, BTN_TR2},
    {R_PADR, 6, BTN_SELECT}, {R_PADR, 7, BTN_START},
    {R_PADL, 2, BTN_DPAD_UP}, {R_PADL, 5, BTN_DPAD_DOWN}, {R_PADL, 3, BTN_DPAD_LEFT}, {R_PADL, 4, BTN_DPAD_RIGHT},
};
#define NPADBTN ((int)(sizeof PADBTN / sizeof PADBTN[0]))
static const struct { int role, axis, code; } PADAX[] = {      /* joydev axes 0..3 in this order */
    {R_PADL, 0, ABS_X}, {R_PADL, 1, ABS_Y}, {R_PADR, 0, ABS_RX}, {R_PADR, 1, ABS_RY},
};
#define NPADAX ((int)(sizeof PADAX / sizeof PADAX[0]))
#if defined(RGOS_EVDEV_PAD)
#define EVPAD 1
#else
#define EVPAD 0
#endif
static unsigned uin_cur;
static int uin_axv[NPADAX];

static int uin_open(void)
{
    static const char *const nodes[] = {"/dev/uinput", "/dev/input/uinput", 0};
    for (int i = 0; nodes[i] && uin_fd < 0; i++) uin_fd = open(nodes[i], O_WRONLY | O_NONBLOCK);
    if (uin_fd < 0) return -1;
    ioctl(uin_fd, UI_SET_EVBIT, EV_KEY);
    for (int i = 0; i < NPADBTN; i++) ioctl(uin_fd, UI_SET_KEYBIT, PADBTN[i].code);
    /* The virtual pad advertises exactly the PADBTN buttons and PADAX axes, on every target: joydev
     * numbers buttons and axes by key/axis code, so this is what makes the fixed 0-13 / 0-3 indices in
     * /etc/retroarch.cfg right. On evdev targets the real pad is translated into this layout by
     * uin_ev_passthrough(); advertising every Linux code here would renumber everything. */
    struct uinput_user_dev u;
    memset(&u, 0, sizeof u);
    if (stick_fmt != SF_OFF || EVPAD) {
        ioctl(uin_fd, UI_SET_EVBIT, EV_ABS);
        for (int i = 0; i < NPADAX; i++) {
            ioctl(uin_fd, UI_SET_ABSBIT, PADAX[i].code);
            u.absmin[PADAX[i].code] = -STICK_MAX;
            u.absmax[PADAX[i].code] = STICK_MAX;
        }
    }
    snprintf(u.name, UINPUT_MAX_NAME_SIZE, "RGOS Pad");
    u.id.bustype = BUS_VIRTUAL; u.id.vendor = 0x474f; u.id.product = 0x0001; u.id.version = 1;
    if (write(uin_fd, &u, sizeof u) != (ssize_t)sizeof u || ioctl(uin_fd, UI_DEV_CREATE) < 0) {
        close(uin_fd);
        uin_fd = -1;
        return -1;
    }
    usleep(300 * 1000);                                  /* let /dev/input/js0 appear before RetroArch scans */
    return 0;
}

static void uin_emit(int type, int code, int val)
{
    struct input_event ev;
    memset(&ev, 0, sizeof ev);
    ev.type = (unsigned short)type; ev.code = (unsigned short)code; ev.value = val;
    ssize_t r = write(uin_fd, &ev, sizeof ev);
    (void)r;
}

#if defined(RGOS_EVDEV_PAD)
/* evdev targets (RG35XX H, ...): the real pad is translated into the same normalised layout the UART
 * pads use (PADBTN / PADAX), so one retroarch.cfg index table is right whatever codes the kernel driver
 * uses. Only the ten face/shoulder/start buttons, the D-pad and the four stick axes are forwarded:
 * stick clicks (THUMBL/THUMBR), MODE and the rest are dropped instead of landing on some other index. */
static unsigned evpad_src[NPADBTN];                      /* per button: bit 0 = key, bit 1 = hat / analog trigger */
static int evpad_on[NPADBTN], evpad_ax[NPADAX];
static unsigned char evpad_seen[(KEY_MAX + 8) / 8];      /* unmapped button codes already logged */

static void evpad_btn(int code, int src, int down)
{
    for (int i = 0; i < NPADBTN; i++) {
        if (PADBTN[i].code != code) continue;
        if (down) evpad_src[i] |= 1u << src; else evpad_src[i] &= ~(1u << src);
        int on = evpad_src[i] != 0;
        if (on != evpad_on[i]) { evpad_on[i] = on; uin_emit(EV_KEY, code, on); }
        return;
    }
}

static void evpad_axis(int ax, int v)
{
    if (ax & 1 ? flip_y : flip_x) v = -v;                /* Settings > Controller applies here too */
    if (v != evpad_ax[ax]) { evpad_ax[ax] = v; uin_emit(EV_ABS, PADAX[ax].code, v); }
}

static int evpad_scale(int dev, int code, int v)         /* per-device center/range + kernel flat deadzone */
{
    if (!ev_abs_valid[dev][code]) return 0;
    long lo = ev_abs_min[dev][code], hi = ev_abs_max[dev][code];
    long center = ev_abs_center[dev][code];
    long negative = center - lo, positive = hi - center;
    if (negative <= 0 || positive <= 0) return 0;
    long d = (long)v - center, side = d < 0 ? negative : positive;
    long magnitude = d < 0 ? -d : d;
    long dz = ev_abs_flat[dev][code];
    long software_dz = (negative < positive ? negative : positive) / 10;
    if (dz < software_dz) dz = software_dz;
    if (magnitude <= dz) return 0;
    long usable = side - dz;
    if (usable <= 0) return 0;
    long out = (magnitude - dz) * STICK_MAX / usable;
    if (out > STICK_MAX) out = STICK_MAX;
    return d < 0 ? -(int)out : (int)out;
}

static void uin_ev_passthrough(int dev, const struct input_event *e)
{
    if (uin_fd < 0 || !e) return;
    if (e->type == EV_KEY) {
        if (e->value == 2) return;                       /* auto-repeat */
        int mapped = -1;
        for (int mi = 0; mi < NPADBTN; mi++) if (evmap[mi] == e->code) { mapped = mi; break; }
        if (mapped < 0) {
            if (e->code == KEY_UP) mapped = 10; else if (e->code == KEY_DOWN) mapped = 11;
            else if (e->code == KEY_LEFT) mapped = 12; else if (e->code == KEY_RIGHT) mapped = 13;
        }
        if (mapped >= 0) evpad_btn(PADBTN[mapped].code, 0, e->value != 0);
        else if (e->code <= KEY_MAX && !(evpad_seen[e->code >> 3] & (1u << (e->code & 7)))) {
            evpad_seen[e->code >> 3] |= (unsigned char)(1u << (e->code & 7));
            glog("input: '%s' button 0x%x is not mapped to the RG OS pad (ignored)", ev_name[dev], e->code);
        }
    } else if (e->type == EV_ABS) {
        int c = e->code, v = e->value;
        int zstick = !ev_abs_valid[dev][ABS_RX] && ev_abs_valid[dev][ABS_Z] && ev_abs_valid[dev][ABS_RZ];
        if (c == ABS_HAT0X) { evpad_btn(PADBTN[12].code, 1, v < 0); evpad_btn(PADBTN[13].code, 1, v > 0); }
        else if (c == ABS_HAT0Y) { evpad_btn(PADBTN[10].code, 1, v < 0); evpad_btn(PADBTN[11].code, 1, v > 0); }
        else if (c == ev_axis_map[0]) evpad_axis(0, evpad_scale(dev, c, v) * ev_axis_sign[0]);
        else if (c == ev_axis_map[1]) evpad_axis(1, evpad_scale(dev, c, v) * ev_axis_sign[1]);
        else if (c == ev_axis_map[2] || (zstick && c == ABS_Z && ev_axis_map[2] == ABS_Z)) evpad_axis(2, evpad_scale(dev, c, v) * ev_axis_sign[2]);
        else if (c == ev_axis_map[3] || (zstick && c == ABS_RZ && ev_axis_map[3] == ABS_RZ)) evpad_axis(3, evpad_scale(dev, c, v) * ev_axis_sign[3]);
        else if (c == ABS_Z || c == ABS_BRAKE || c == ABS_RZ || c == ABS_GAS) {   /* analog triggers -> L2 / R2 */
            int right = c == ABS_RZ || c == ABS_GAS;
            if (c == ev_axis_map[2] || c == ev_axis_map[3]) return;
            if (ev_abs_valid[dev][c])
                evpad_btn(right ? BTN_TR2 : BTN_TL2, 1, v > ev_abs_min[dev][c] + (ev_abs_max[dev][c] - ev_abs_min[dev][c]) / 2);
        }
    } else if (e->type == EV_SYN && e->code == SYN_REPORT) {
        uin_emit(EV_SYN, SYN_REPORT, 0);
    }
}

static void evpad_log(void)                              /* what the kernel pad offers: makes a wrong mapping easy to diagnose */
{
    for (int i = 0; i < MAX_EV; i++) {
        if (ev_fd[i] <= 0 || !ev_is_pad[i]) continue;
        unsigned long bits[(KEY_MAX + 8 * sizeof(unsigned long)) / (8 * sizeof(unsigned long))];
        char kl[240], al[160];
        int kn = 0, an = 0;
        kl[0] = al[0] = 0;
        memset(bits, 0, sizeof bits);
        if (ioctl(ev_fd[i], EVIOCGBIT(EV_KEY, sizeof bits), bits) >= 0)
            for (int c = BTN_MISC; c <= KEY_MAX && kn < 220; c++)
                if (bits[c / (8 * sizeof(unsigned long))] & (1UL << (c % (8 * sizeof(unsigned long))))) kn += snprintf(kl + kn, sizeof kl - (size_t)kn, " %x", c);
        for (int a = 0; a < ABS_CNT && an < 140; a++)
            if (ev_abs_valid[i][a]) an += snprintf(al + an, sizeof al - (size_t)an, " %x[%d..%d]", a, ev_abs_min[i][a], ev_abs_max[i][a]);
        glog("input: pad event%d '%s' buttons:%s axes:%s", i, ev_name[i], kl, al);
    }
}
#else
static void uin_ev_passthrough(int dev, const struct input_event *e) { (void)dev; (void)e; }
static void evpad_log(void) {}
#endif

static void uin_sync(void)
{
    if (uin_fd < 0) return;
    unsigned now = 0;
    for (int i = 0; i < NPADBTN; i++)
        for (int k = 0; k < nports; k++)
            if (ports[k].fd >= 0 && ports[k].role == uart_role_map[i] && (ports[k].prev & (1u << uart_bit_map[i])))
                now |= 1u << i;
    int av[NPADAX] = {0}, axchg = 0;
    if (stick_fmt != SF_OFF)
        for (int i = 0; i < NPADAX; i++)
            for (int k = 0; k < nports; k++)
                if (ports[k].fd >= 0 && ports[k].role == uart_axis_role[i]) {
                    av[i] = (uart_axis_index[i] ? ports[k].sy : ports[k].sx) * uart_axis_sign[i];
                    break;
                }
    for (int i = 0; i < NPADAX; i++) axchg |= av[i] != uin_axv[i];
    unsigned diff = now ^ uin_cur;
    if (!diff && !axchg) return;
    for (int i = 0; i < NPADBTN; i++)
        if (diff & (1u << i)) uin_emit(EV_KEY, PADBTN[i].code, (now >> i) & 1);
    for (int i = 0; i < NPADAX; i++)
        if (av[i] != uin_axv[i]) { uin_emit(EV_ABS, PADAX[i].code, av[i]); uin_axv[i] = av[i]; }
    uin_emit(EV_SYN, SYN_REPORT, 0);
    uin_cur = now;
}

static void uin_release(void)
{
    uin_cur = ~0u;
    unsigned keep = 0;
    for (int i = 0; i < NPADBTN; i++) uin_emit(EV_KEY, PADBTN[i].code, 0);
    if (stick_fmt != SF_OFF || EVPAD)
        for (int i = 0; i < NPADAX; i++) { uin_emit(EV_ABS, PADAX[i].code, 0); uin_axv[i] = 0; }
#if defined(RGOS_EVDEV_PAD)
    memset(evpad_src, 0, sizeof evpad_src);
    memset(evpad_on, 0, sizeof evpad_on);
    memset(evpad_ax, 0, sizeof evpad_ax);
#endif
    uin_emit(EV_SYN, SYN_REPORT, 0);
    uin_cur = keep;
}

static pid_t game_pid = -1;

/* RetroArch's linuxraw joypad driver numbers pads by /dev/input/jsN. The handheld's own pad also has a
 * js node (and appears first), so a fixed index 0 can land on the raw device instead of the "RGOS Pad"
 * that carries the input-mapper layout. Find our pad's js number and write it to an --appendconfig file. */
static int rgos_pad_js_index(void)
{
    for (int tries = 0; tries < 10; tries++) {
        for (int n = 0; n < 16; n++) {
            char path[64], name[64] = "";
            snprintf(path, sizeof path, "/sys/class/input/js%d/device/name", n);
            FILE *f = fopen(path, "r");
            if (!f) continue;
            if (fgets(name, sizeof name, f)) name[strcspn(name, "\r\n")] = 0;
            fclose(f);
            if (!strcmp(name, "RGOS Pad")) return n;
        }
        usleep(100 * 1000);                              /* the js node can lag the uinput device */
    }
    return -1;
}

static int rgos_write_input_cfg(char *out, size_t n)
{
    int js = rgos_pad_js_index();
    if (js < 0) { glog("input: RGOS Pad has no /dev/input/js node, leaving joypad index at the config default"); return 0; }
    snprintf(out, n, "/tmp/rgos-input.cfg");
    FILE *f = fopen(out, "w");
    if (!f) { out[0] = 0; return 0; }
    fprintf(f, "input_player1_joypad_index = \"%d\"\n", js);
    fclose(f);
    glog("input: RGOS Pad is /dev/input/js%d, RetroArch player 1 pinned to it", js);
    return 1;
}

/* Suspend the whole Linux system, not just the frontend. The kernel freezes every
 * userspace process and device driver; a KEY_POWER wake event returns here. */
static int system_suspend(void)
{
    char path[352];
    int game_was_running = game_pid > 0;
    if (game_was_running) kill(game_pid, SIGSTOP);
    sync();

    /* Blank the panel before entering suspend; restore its exact prior level on resume. */
    int old = -1;
    if (bl_find(path, sizeof path)) {
        old = bl_get_raw(path);
        bl_set_raw(path, 0);
    }

    int fd = open("/sys/power/state", O_WRONLY | O_CLOEXEC);
    int ok = 0;
    if (fd >= 0) {
        ok = write(fd, "mem", 3) == 3;
        close(fd);
    }

    if (old >= 0) bl_set_raw(path, old);
    if (game_was_running) kill(game_pid, SIGCONT);
    return ok ? 0 : -1;
}

static int pad_held(int role, unsigned mask)
{
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0 && ports[i].role == role && (ports[i].prev & mask)) return 1;
    return 0;
}

/* force-quit combo: MENU (left MCU, bit 7) + START (right MCU, bit 7) held together */
static int quit_combo_held(void)
{
    int menu = 0, start = 0;
    for (int i = 0; i < nports; i++) {
        if (ports[i].fd < 0) continue;
        if (ports[i].role == R_PADL && (ports[i].prev & 0x80)) menu = 1;
        if (ports[i].role == R_PADR && (ports[i].prev & 0x80)) start = 1;
    }
#if defined(RGOS_EVDEV_PAD)
    if (ev_menu_held()) menu = 1;
    if (evpad_on[9]) start = 1;
#endif
    return menu && start;
}

static char ra_log[64];                                   /* where this game's RetroArch output goes */
static long game_t0;                                      /* now_ms() when the running game was started */

static int launch_game(int s, const char *rom)
{
    static const char *const dirs[] = {"/share/saves", "/share/states", "/share/bios", "/share/screenshots", 0};
    char path[256], core[200];
    core_path(SYSTEMS[s].core, core, sizeof core);
    if (access(core, R_OK) && share_mounted) {
        cores_pre_done = 0;                               /* core missing: retry the preinstall now (it is a no-op once .preinstalled exists) */
        cores_preinstall();
    }
    scr_stop();                                           /* a scrape in the background would fight the game for CPU and network */
    glog("launch: system '%s', rom '%s', core %s", SYSTEMS[s].dir, rom, core);
    if (payload_load() < 0) {                             /* first start: unpack RetroArch from the SD card */
        glog("launch failed: payload: %s (errno %d: %s)", status_msg, errno, strerror(errno));
        return -1;
    }
    if (access("/bin/retroarch", X_OK) || access(core, R_OK)) {
        snprintf(status_msg, sizeof status_msg, access("/bin/retroarch", X_OK) ? "RetroArch missing" : "Core not installed");
        glog("launch failed: /bin/retroarch %s, core %s %s", access("/bin/retroarch", X_OK) ? "missing/not executable" : "ok",
             core, access(core, R_OK) ? "missing/unreadable" : "ok");
        return -1;
    }
    for (int i = 0; dirs[i]; i++) mkdir(dirs[i], 0777);
    if (uin_fd < 0 && uin_open() < 0) {
        fprintf(stderr, "RG OS: no /dev/uinput, controls will not work\n");
        glog("warning: cannot open /dev/uinput (%s): controls will not work", strerror(errno));
    }
    evpad_log();
    if ((size_t)snprintf(path, sizeof path, SHARE_MNT "/roms/%s/%s", SYSTEMS[s].dir, rom) >= sizeof path) {
        glog("launch failed: rom path too long");
        return -1;
    }
    if (access(path, R_OK)) glog("warning: rom %s is not readable (%s)", path, strerror(errno));
    unlink(RGOS_QUITFX);

    /* RetroArch's stdout + stderr (it runs with --verbose) go to SHARE/logs/retroarch.log, or to RAM before SHARE is up */
    snprintf(ra_log, sizeof ra_log, "%s", share_mounted ? LOG_RA : LOG_RA_TMP);
    if (share_mounted) { mkdir(LOG_DIR, 0777); log_rotate(LOG_RA); }
    {
        char hdr[700];
        snprintf(hdr, sizeof hdr, "===== retroarch start: system %s, core %s, rom %s =====", SYSTEMS[s].dir, core, path);
        log_line(ra_log, hdr);
        snprintf(hdr, sizeof hdr, "env: RGOS_ASPECT=%s RGOS_FB=%s LD_LIBRARY_PATH=/lib:/lib64", SYSTEMS[s].aspect, fb_env);
        log_line(ra_log, hdr);
    }
    char input_cfg[64] = "";
    if (uin_fd >= 0) rgos_write_input_cfg(input_cfg, sizeof input_cfg);
    pid_t p = fork();
    if (p < 0) {
        glog("launch failed: fork: %s", strerror(errno));
        return -1;
    }
    if (p == 0) {
        int t = open("/dev/tty0", O_RDWR);                /* RetroArch's keyboard/tty layer wants a tty on stdin */
        if (t >= 0) dup2(t, 0);
        int lf = open(ra_log, O_WRONLY | O_CREAT | O_APPEND, 0666);
        if (lf < 0) lf = open(LOG_RA_TMP, O_WRONLY | O_CREAT | O_APPEND, 0666);
        if (lf >= 0) { dup2(lf, 1); dup2(lf, 2); }
        for (int fd = 3; fd < 64; fd++) close(fd);
        setenv("RGOS_ASPECT", SYSTEMS[s].aspect, 1);
        if (fb_env[0]) setenv("RGOS_FB", fb_env, 1);      /* same geometry/rotation as the launcher */
        setenv("HOME", "/tmp", 1);
        setenv("LD_LIBRARY_PATH", "/lib:/lib64", 1);      /* Buildroot's glibc may search lib64 only */
        if (input_cfg[0])
            execl("/bin/retroarch", "retroarch", "--verbose", "--config", "/etc/retroarch.cfg",
                  "--appendconfig", input_cfg, "-L", core, path, (char *)NULL);
        execl("/bin/retroarch", "retroarch", "--verbose", "--config", "/etc/retroarch.cfg", "-L", core, path,
              (char *)NULL);
        fprintf(stderr, "RG OS: exec /bin/retroarch failed: %s\n", strerror(errno));
        _exit(126);
    }
    game_pid = p;
    game_t0 = now_ms();
    glog("started retroarch pid %d, output in %s", (int)p, ra_log);
    status_msg[0] = 0;
    cur_sys = s;
    if (rom != cur_rom) snprintf(cur_rom, sizeof cur_rom, "%s", rom);
    hist_add(s, cur_rom);
    return 0;
}

static int launch_entry(const struct recent *e)         /* a favorites / history entry */
{
    if (!entry_exists(e)) { snprintf(status_msg, sizeof status_msg, "File not found"); return -1; }
    return launch_game(e->sys, e->rom);
}

static struct fbi front, back;
static int g_fd = -1;
static struct fb_var_screeninfo g_var;
static unsigned char *shadow;            /* what is on the panel now (cached RAM, cheap to compare) */
static int shadow_valid;
static long last_unblank = -100000;
static int fb_gone;          /* set when the kernel dropped our /dev/fb0 (display driver replaced it) */

/* The framebuffer is slow, uncached memory: only write the rows that differ from what is already
 * there. full = rewrite everything (first frame, and the periodic repair pass). */
static void present(int full)
{
    size_t st = (size_t)back.stride;
    int copied = 0;
    if (!shadow) shadow = malloc(st * back.h);
    if (!shadow || !shadow_valid) full = 1;
    for (int y = 0; y < back.h; y++) {
        unsigned char *b = back.p + y * st;
        if (!full && !memcmp(b, shadow + y * st, st)) continue;
        memcpy(front.p + y * st, b, st);
        if (shadow) memcpy(shadow + y * st, b, st);
        copied = 1;
    }
    if (shadow) shadow_valid = 1;
    if (!copied && !full) return;
    long t = now_ms();
    if (t - last_unblank >= 2000) { ioctl(g_fd, FBIOBLANK, FB_BLANK_UNBLANK); last_unblank = t; }
    if (ioctl(g_fd, FBIOPAN_DISPLAY, &g_var) < 0 && errno == ENODEV) fb_gone = 1;
}

/* Same, over what is on the panel right now. The panel memory is slow and uncached, so it is copied out in one
 * sequential pass instead of being read pixel by pixel in rotated order. */
static void quit_fx_fb(void);

/* Play the quit effect over `snap` (a copy of the last game frame, panel layout); leaves the panel black. */
static void quit_fx(const unsigned char *snap)
{
    if (!qfx_load(snap)) return;
    shadow_valid = 0;
    long t0 = now_ms(), ms;
    while ((ms = now_ms() - t0) < QFX_TOTAL_MS) { qfx_render(ms); present(0); }
    fill_rect(0, 0, LW, LH, RGB(0, 0, 0));
    present(0);
    qfx_free();
}

static void quit_fx_fb(void)
{
    size_t len = (size_t)front.stride * front.h;
    unsigned char *c = malloc(len);
    if (!c) return;
    memcpy(c, front.p, len);
    quit_fx(c);
    free(c);
}

/* SELECT + START (right pad, bits 6 and 7): RetroArch's own quit hotkey */
static int soft_quit_held(void)
{
    for (int i = 0; i < nports; i++)
        if (ports[i].fd >= 0 && ports[i].role == R_PADR && (ports[i].prev & 0xC0) == 0xC0) return 1;
    return 0;
}

/* ---- in-game menu ----
 * A click on MENU (pressed and released without START) freezes RetroArch with SIGSTOP and slides a panel
 * in from the left edge over the last game frame. The frame is saved first and put back on resume,
 * because RetroArch only repaints its own picture area. */
#define GM_N 3
static const char *const GM_LABEL[GM_N] = {"Resume", "Restart game", "Quit game"};
static unsigned char *gm_snap;
static int gm_sel, menu_prev, menu_used;
static long menu_down_ms;                             /* when MENU went down; a hold > 1 s is not a click */

static void gm_draw(int off)                          /* off = how much of the panel is visible */
{
    memcpy(back.p, gm_snap, (size_t)back.stride * back.h);
    int pw = LW * 32 / 100, x = off - pw;
    int rh = LH * 75 / 1000, rad = rh / 9 > 3 ? rh / 9 : 3, bd = LH >= 600 ? 2 : 1;
    GX = 0; CL0 = 0; CL1 = 1 << 20;
    for (int y = 0; y < LH; y++) fill_rect(x, y, pw, 1, bg_at(y));
    fill_rect(x, 0, pw, HDR_H, mixc(C_BG, C_BG_TOP, 0.55f));
    fill_rect(x, HDR_H - bd - 1, pw, bd, C_LINE);
    fill_rect(x, FTR_Y, pw, LH - FTR_Y, mixc(C_BG, C_BG_TOP, 0.35f));
    fill_rect(x, FTR_Y, pw, bd, C_LINE);
    fill_rect(x + pw - 3, 0, 3, LH, C_RING);
    ftext_c(FT_LABEL, x + pw / 2, STATUS_CY, "Menu", C_TITLE, mixc(C_BG, C_BG_TOP, 0.55f));
    int x0 = x + pw * 6 / 100, w = pw * 88 / 100 - 3, y0 = HDR_H + LH * 40 / 1000;
    for (int i = 0; i < GM_N; i++) {
        int y = y0 + i * rh, on = i == gm_sel;
        rgb pbg = bg_at(y + rh / 2), base = (i & 1) ? C_STRIPE : pbg;
        if (on) {
            rrect(x0 + 3, y + 3, w, rh - 1, rad, mixc(C_BG, RGB(0, 0, 0), 0.35f), pbg);
            rrect(x0, y, w, rh - 1, rad, C_RING, pbg);
            rrect(x0 + bd, y + bd, w - 2 * bd, rh - 1 - 2 * bd, rad > bd ? rad - bd : 1, C_SEL, C_RING);
        } else if (i & 1) fill_rect(x0, y, w, rh - 1, C_STRIPE);
        ftext_l(FT_BODY, x0 + rh * 40 / 100, y + rh / 2, GM_LABEL[i], on ? C_SEL_FG : C_DIM, on ? C_SEL : base);
    }
    draw_hints(x + pw * 6 / 100, FOOT_CY, "A=OK,B=Back");
    present(0);
}

static void gm_forget(void) { free(gm_snap); gm_snap = NULL; gm_open = 0; }

/* 0 = menu is open, -1 = could not pause (game keeps running), -2 = the game had already exited */
static int gm_start(void)
{
    int st = 0;
    size_t len = (size_t)back.stride * back.h;
    if (kill(game_pid, SIGSTOP)) return -1;
    pid_t w = waitpid(game_pid, &st, WUNTRACED);
    if (w == game_pid && !WIFSTOPPED(st)) { game_pid = -1; return -2; }
    gm_snap = malloc(len);
    if (!gm_snap) { kill(game_pid, SIGCONT); return -1; }
    memcpy(gm_snap, front.p, len);
    uin_release();                                    /* nothing the player holds may leak into the game */
    shadow_valid = 0;
    gm_open = 1;
    gm_sel = 0;
    for (int i = 1; i <= 5; i++) { gm_draw(LW * 30 / 100 * i / 5); }
    return 0;
}

static void gm_resume(void)
{
    memcpy(front.p, gm_snap, (size_t)back.stride * back.h);
    gm_forget();
    shadow_valid = 0;
    ioctl(g_fd, FBIOPAN_DISPLAY, &g_var);
    kill(game_pid, SIGCONT);
}

/* Some device kernels expose framebuffer geometry that differs from the physical panel scanout.
 * Trust fbdev by default; only use the portrait reinterpretation for a profile or explicit
 * rgos.fb=portrait override. rgos.fb=native always trusts the reported geometry, and
 * rgos.rot=0|90|180|270 can independently set the software rotation. */
struct disp { int w, h, stride, rot, forced; };

static struct disp disp_probe(const struct fb_var_screeninfo *v, const struct fb_fix_screeninfo *x)
{
    struct disp d = {(int)v->xres, (int)v->yres, (int)x->line_length, 0, 0};
    char val[16];
    int portrait = DEV_FB_PORTRAIT, bytes = (int)v->bits_per_pixel / 8;
    if (cmdline_arg("rgos.fb", val, sizeof val)) portrait = !strcmp(val, "portrait");
    if (portrait && d.w > d.h && bytes > 0) {
        int stride = (int)v->yres * bytes;                /* portrait width = fbdev height */
        size_t have = (size_t)x->line_length * v->yres_virtual, used = (size_t)v->yoffset * x->line_length;
        if (used + (size_t)stride * v->xres <= have) {    /* the portrait page must fit the mapping */
            d.w = (int)v->yres; d.h = (int)v->xres; d.stride = stride; d.forced = 1;
        }
    }
    d.rot = d.forced ? DEV_FB_ROT : (d.h > d.w ? 90 : 0);
    if (cmdline_arg("rgos.rot", val, sizeof val)) {
        int r = atoi(val);
        if (r == 0 || r == 90 || r == 180 || r == 270) d.rot = r;
    }
    snprintf(fb_env, sizeof fb_env, "%dx%d:%d:%d", d.w, d.h, d.stride, d.rot);
    snprintf(fb_note, sizeof fb_note, "%dx%d S%d R%d%s", d.w, d.h, d.stride, d.rot,
             d.forced ? " PORTRAIT" : "");
    return d;
}

int main(void)
{
    config_load();
    stage("launcher started, waiting for /dev/fb0");
    for (int i = 0; i < 600 && g_fd < 0; i++) {           /* wait up to ~2 min for the display */
        g_fd = open("/dev/fb0", O_RDWR);
        if (g_fd < 0) { usleep(200000); }
        else stage("/dev/fb0 opened after %d tries", i + 1);
    }
    if (g_fd < 0) { stage("no /dev/fb0 after 2 minutes: the display driver is not up"); hold(); }

    int tty = open("/dev/tty0", O_RDWR);                  /* stop the text console drawing over us */
    if (tty >= 0) ioctl(tty, KDSETMODE, KD_GRAPHICS);

    struct fb_fix_screeninfo x;
    if (ioctl(g_fd, FBIOGET_VSCREENINFO, &g_var) || ioctl(g_fd, FBIOGET_FSCREENINFO, &x)) { stage("FBIOGET_*SCREENINFO failed: %s", strerror(errno)); hold(); }
    struct fb_var_screeninfo v = g_var;
    size_t len = (size_t)x.line_length * v.yres_virtual;
    stage("fb0: %ux%u virtual %ux%u yoff %u bpp %u line %u mem %lu id '%.16s'", v.xres, v.yres, v.xres_virtual,
          v.yres_virtual, v.yoffset, v.bits_per_pixel, x.line_length, (unsigned long)len, x.id);
    unsigned char *m = mmap(0, len, PROT_READ | PROT_WRITE, MAP_SHARED, g_fd, 0);
    if (m == MAP_FAILED) { stage("mmap of fb0 failed: %s", strerror(errno)); hold(); }

    struct disp dp = disp_probe(&v, &x);
    front = (struct fbi){m + (size_t)v.yoffset * x.line_length, dp.w, dp.h, v.bits_per_pixel,
                         dp.stride, v.red.offset, v.red.length, v.green.offset, v.green.length,
                         v.blue.offset, v.blue.length};
    if (!front.rl || !front.gl || !front.bl) {            /* driver did not say: assume common layouts */
        if (front.bpp == 16) { front.ro = 11; front.rl = 5; front.go = 5; front.gl = 6; front.bo = 0; front.bl = 5; }
        else                 { front.ro = 16; front.rl = 8; front.go = 8; front.gl = 8; front.bo = 0; front.bl = 8; }
    }
    back = front;                                         /* draw off-screen, copy when done: no flicker */
    back.p = calloc(front.h, front.stride);
    if (!back.p) hold();
    begin_frame(&back, dp.rot);                           /* portrait panel held in landscape */

    draw_ui(SC_SPLASH, 0);                                /* splash for 5 s, then the launcher */
    present(1);
    stage("splash written to fb0 (%s)", fb_note);
    pad_power_on();                                       /* before the pad UARTs are opened */
    for (long t0 = now_ms(), el; (el = now_ms() - t0) < 5000;) {   /* the bar fills while the pads settle */
        splash_prog = (float)el / 5000.0f;
        draw_ui(SC_SPLASH, 0);
        present(0);
        usleep(40 * 1000);
    }

    long last_try = -100000, last_draw = -100000, last_log = 0, last_full = 0, last_frame = 0;
    int screen = SC_HOME, sel = 0, dirty = 1, raw_dirty = 0;
    int animating = 0, ui_prev = SC_HOME;                 /* animating: something on screen is still moving */
    unsigned long seen = 0, logged = 0;
    long follow_t = 0;                                    /* last LED follow step */
    int wifi_boot_done = 0;                               /* saved Wi-Fi state restored once the share is mounted */
    int wifi_retries = 0; long wifi_retry_t = 0;          /* that start can fail early in boot: try a few more times */

    for (;;) {
        long t = now_ms();
        if (led_dirty) led_apply();                       /* a saved or just chosen LED colour */
        if (t - last_try >= 2000) {                       /* ports and devices may show up late */
            port_scan();
            ev_scan();
            if (!tz_loaded && tz_tries < 30 && game_pid <= 0) { tz_tries++; tz_sync(); }
            if (share_mounted && tz_loaded && !mapper_done && !mapper_gave_up && !mapper_active && game_pid <= 0 && mapper_input_ready()) input_mapper_start();
            if (!cores_pre_done && share_mounted && game_pid <= 0) { cores_preinstall(); dirty = 1; }
            if (wifi_hotplug && share_mounted && game_pid <= 0 && screen != SC_PASS && screen != SC_SPLASH) {
                wifi_hotplug = 0;
                int keep = wifi_enabled;
                glog("wifi: interface changed (USB dongle plugged or removed), restarting Wi-Fi");
                if (wifi_on) wifi_stop();
                draw_msg("Wi-Fi adapter changed..."); present(1);
                if (wifi_start() != 0) {
                    snprintf(wifi_failed_if, sizeof wifi_failed_if, "%s", wifi_if);
                    if (keep) { wifi_enabled = 1; wifi_cfg_save(); }          /* keep the switch on for the next plug-in or boot */
                } else wifi_failed_if[0] = 0;
                wifi_status(); dirty = 1;
            }
            if (share_mounted && game_pid <= 0 && !wifi_boot_done) { wifi_boot_done = 1; wifi_resume(); wifi_retry_t = now_ms(); dirty = 1; }   /* saved switch is on: bring Wi-Fi up at startup */
            char wifi_late[24];
            if (wifi_boot_done && wifi_enabled && !wifi_on && wifi_retries < 6 && now_ms() - wifi_retry_t >= 10000 && game_pid <= 0 &&
                screen != SC_PASS && screen != SC_SPLASH && !wifi_pick_if(wifi_late, sizeof wifi_late)) {
                wifi_retries++;
                glog("wifi: still off after startup, retry %d on %s", wifi_retries, wifi_late);
                if (wifi_start() != 0) glog("wifi: retry failed: %s", status_msg);
                wifi_retry_t = now_ms(); dirty = 1;
            }
            last_try = t;
        }
        {                                                 /* Settings > Scraper: reap the finished run, follow its progress line */
            static long scr_poll_t;
            if (scr_pid > 0 && t - scr_poll_t >= 250) {
                scr_poll_t = t;
                if (scr_poll(screen == SC_SCRAPER) && screen == SC_SCRAPER) dirty = 1;
            }
        }

        struct pollfd pf[MAX_PORT + MAX_EV];
        int n = 0, pidx[MAX_PORT], evi[MAX_EV];
        for (int i = 0; i < MAX_PORT; i++) {
            pidx[i] = -1;
            if (i < nports && ports[i].fd >= 0) { pidx[i] = n; pf[n++] = (struct pollfd){ports[i].fd, POLLIN, 0}; }
        }
        for (int i = 0; i < MAX_EV; i++) {
            evi[i] = -1;
            if (ev_fd[i] > 0) { evi[i] = n; pf[n++] = (struct pollfd){ev_fd[i], POLLIN, 0}; }
        }
        if (game_pid > 0) animating = 0;
        int wait = animating || khold_key ? 16 : raw_dirty ? 250 : 1000;       /* ~60 frames/s only while an animation runs */
        if (led_follow && wait > 200) wait = 200;
        poll(pf, n, wait);
        if (led_follow && t - follow_t >= 200) { follow_t = t; led_follow_step(game_pid > 0 ? &front : &back); }

        if (game_pid <= 0) {                              /* display driver swapped fb0 under us: map the new one */
            struct fb_var_screeninfo cur;
            if (fb_gone || ioctl(g_fd, FBIOGET_VSCREENINFO, &cur) < 0 ||
                cur.xres != g_var.xres || cur.yres != g_var.yres || cur.bits_per_pixel != g_var.bits_per_pixel) {
                fprintf(stderr, "[RG OS] framebuffer changed, restarting launcher\n");
                exit(1);                                  /* /init starts a fresh launcher */
            }
        }
                
        for (int i = 0; i < nports; i++)
            if (pidx[i] >= 0 && ports[i].fd >= 0 && port_pump(&ports[i]) < 0) { close(ports[i].fd); ports[i].fd = -1; }
        for (int i = 0; i < MAX_EV; i++)
            if (evi[i] >= 0 && ev_fd[i] > 0) ev_pump(i);
        if (mapper_active) { mapper_watchdog(); dirty = 1; }
        if (game_pid > 0) khold_clear();                  /* RetroArch owns the pad; never carry a held direction back */
        else krepeat_tick();

        if (suspend_requested) {
            suspend_requested = 0;
            int slept = system_suspend();
            resume_quiet_until = now_ms() + 1500;        /* CLOCK_MONOTONIC stops in suspend, so this starts at resume: swallow the wake key press */
            suspend_requested = 0;
            bat_t = -100000;                             /* CLOCK_MONOTONIC stops in suspend: re-read the battery now */
            if (slept < 0)
                snprintf(status_msg, sizeof status_msg, "Sleep unavailable on this kernel");
            else
                snprintf(status_msg, sizeof status_msg, "Resumed");
            dirty = 1;
            raw_dirty = 1;
        }

        unsigned long sum = ev_total;
        for (int i = 0; i < nports; i++) sum += ports[i].rx;
        for (int i = 0; i < MAX_EV; i++) sum += ev_cnt[i];
        if (sum != seen) { seen = sum; raw_dirty = 1; }
        if (sum != logged && now_ms() - last_log >= 1000) { uart_log(); logged = sum; last_log = now_ms(); }

        if (game_pid > 0) {                               /* a game is running: RetroArch owns screen and pad */
            int st = 0, forced = 0, ended = 0, relaunch = 0, kk;
            int m = pad_held(R_PADL, 0x80) || ev_menu_held();
            int sbtn = pad_held(R_PADR, 0x80), click = 0;
#if defined(RGOS_EVDEV_PAD)
            if (evpad_on[9]) sbtn = 1;                    /* START on the evdev pad */
#endif
            if (m && !menu_prev) { menu_used = 0; menu_down_ms = now_ms(); }   /* a MENU click = short press + release, no START */
            if (m && sbtn) menu_used = 1;
            if (!m && menu_prev && !menu_used && now_ms() - menu_down_ms <= 1000) click = 1;
            menu_prev = m;

            pid_t w = waitpid(game_pid, &st, WNOHANG);
            if (w != game_pid && quit_combo_held()) {     /* MENU + START: force quit, no questions asked */
                kill(game_pid, SIGKILL);
                w = waitpid(game_pid, &st, 0);
                forced = 1;
            }
            int fx_done = 0;
            if (w != game_pid && !gm_open && !m && soft_quit_held()) {
                /* SELECT+START: RetroArch is about to quit by its own hotkey, and tearing down takes a moment in
                 * which the picture would just sit frozen. Start the effect right now instead: the video driver
                 * stops drawing once RGOS_QUITFX exists, we grab the frame it left, play the effect, and only then
                 * wait for the process (which is long gone by now). */
                int qf = open(RGOS_QUITFX, O_WRONLY | O_CREAT, 0600);
                if (qf >= 0) close(qf);
                usleep(60 * 1000);                    /* let a frame that is being drawn right now finish */
                quit_fx_fb();
                fx_done = 1;
                for (long t1 = now_ms(); w != game_pid && now_ms() - t1 < 3000;) {
                    w = waitpid(game_pid, &st, WNOHANG);
                    if (w != game_pid) usleep(10 * 1000);
                }
                if (w != game_pid) {                  /* did not quit: do not leave a blank panel behind */
                    kill(game_pid, SIGKILL);
                    w = waitpid(game_pid, &st, 0);
                    forced = 1;
                }
            }
            if (w == game_pid) {
                ended = 1;
            } else if (gm_open) {
                int act = -1, redraw = 0;
                while ((kk = kpop()) != K_NONE) {
                    if (kk == K_UP) { gm_sel = (gm_sel + GM_N - 1) % GM_N; redraw = 1; }
                    else if (kk == K_DOWN) { gm_sel = (gm_sel + 1) % GM_N; redraw = 1; }
                    else if (kk == K_A) act = gm_sel;
                    else if (kk == K_B) act = 0;
                }
                if (click) act = 0;
                if (act == 0) {
                    gm_resume();
                } else if (act > 0) {
                    kill(game_pid, SIGKILL);
                    waitpid(game_pid, &st, 0);
                    forced = ended = 1;
                    relaunch = (act == 1);
                } else if (redraw) {
                    gm_draw(LW * 30 / 100);
                }
            } else {
                while (kpop() != K_NONE) {}
                int r = click ? gm_start() : 1;
                if (r == -2) forced = ended = 1;
                else if (!gm_open) uin_sync();
            }

            if (ended) {
                /* quit (not a crash, not a failed start, not RESTART GAME): static, then the CRT switch-off */
                unlink(RGOS_QUITFX);
                if (!fx_done && !relaunch && (forced || (WIFEXITED(st) && !WEXITSTATUS(st)))) {
                    if (gm_open && gm_snap) quit_fx(gm_snap);     /* already a cached copy of the game frame */
                    else quit_fx_fb();
                }
                if (gm_open) gm_forget();
                {
                    char how[160], line[220];
                    if (forced) snprintf(how, sizeof how, "killed by the launcher (force quit / game menu / quit timeout)");
                    else if (WIFEXITED(st)) snprintf(how, sizeof how, "exited with code %d%s", WEXITSTATUS(st),
                             WEXITSTATUS(st) == 126 ? " (exec of /bin/retroarch failed)" :
                             WEXITSTATUS(st) == 127 ? " (dynamic loader: library or symbol missing)" : "");
                    else if (WIFSIGNALED(st)) snprintf(how, sizeof how, "died from signal %d (%s)%s", WTERMSIG(st),
                             strsignal(WTERMSIG(st)), WCOREDUMP(st) ? ", core dumped" : "");
                    else snprintf(how, sizeof how, "ended, raw wait status 0x%x", st);
                    snprintf(line, sizeof line, "retroarch pid %d %s after %ld ms", (int)game_pid, how, now_ms() - game_t0);
                    glog("%s", line);
                    if (ra_log[0]) { char e[240]; snprintf(e, sizeof e, "===== %s =====", line); log_line(ra_log, e); }
                    if (!forced && (!WIFEXITED(st) || WEXITSTATUS(st))) sync();      /* failure: make sure the logs reach the card */
                }
                game_pid = -1;
                if (!forced && (!WIFEXITED(st) || WEXITSTATUS(st))) {
                    snprintf(status_msg, sizeof status_msg, !WIFEXITED(st) ? "Game crashed" :
                             WEXITSTATUS(st) == 126 ? "Exec failed" :
                             WEXITSTATUS(st) == 127 ? "Loader error (libs)" : "Game exited with an error");
                    if (WIFEXITED(st) && WEXITSTATUS(st) == 1) {          /* RetroArch's own failure: the log says why */
                        char why[sizeof status_msg];
                        if (ra_fail_reason(ra_log, why, sizeof why)) {
                            snprintf(status_msg, sizeof status_msg, "%s", why);
                            glog("launch failed: %s", why);
                            relaunch = 0;                                  /* never loop a game that cannot start */
                        }
                    }
                }
                uin_release();
                if (!(relaunch && cur_sys >= 0 && launch_game(cur_sys, cur_rom) == 0)) {
                    shadow_valid = 0; last_full = 0; dirty = 1;
                }
            }
        }

        for (int k; (k = kpop()) != K_NONE;) {
            if (screen == SC_HOME) {
                if (sel >= hv_n) sel = hv_n - 1;
                int hb = hv[sel];                                              /* the button under the selection */
                if (k == K_LEFT) sel = (sel + hv_n - 1) % hv_n;
                else if (k == K_RIGHT) sel = (sel + 1) % hv_n;
                else if (!home_classic && (k == K_UP || k == K_DOWN)) sel = home_vmove(sel, k == K_DOWN ? 1 : -1);
                else if (k == K_DOWN) sel = sel + home_cols < hv_n ? sel + home_cols : sel % home_cols < hv_n ? sel % home_cols : 0;   /* next row, same column; the last row wraps to the first */
                else if (k == K_UP) {
                    int up = sel - home_cols;
                    if (up < 0) { up = sel; while (up + home_cols < hv_n) up += home_cols; }   /* first row wraps to the last row, same column */
                    sel = up;
                }
                else if (k == K_A) {
                    if (hb == HB_GAMES) { share_try_mount(); sys_refresh(); screen = SC_GAMES; }   /* mounting creates the roms folders */
                    else if (hb == HB_FAV || hb == HB_HIST) {
                        status_msg[0] = 0;
                        share_try_mount();
                        lists_load();
                        lists_prune();
                        if (hb == HB_FAV) { fav_sel = fav_top = 0; screen = SC_FAV; }
                        else { hist_sel = hist_top = 0; screen = SC_HIST; }
                    }
                    else if (hb == HB_SETTINGS) { status_msg[0] = 0; tz_sync(); screen = SC_SETTINGS; }
                    else {
                        int off = (hb == HB_POWER);
                        if (off) {
                            quit_fx(back.p);                  /* static + CRT switch-off over the menu (cached copy), panel ends black */
                        } else {
                            draw_msg("Restarting...");
                            present(1);
                        }
                        return off ? RGOS_EXIT_POWEROFF : RGOS_EXIT_REBOOT;   /* /init does the rest */
                    }
                }
            } else if (screen == SC_GAMES) {
                if (vis_n && k == K_UP) sys_pos = (sys_pos + vis_n - 1) % vis_n;
                else if (vis_n && k == K_DOWN) sys_pos = (sys_pos + 1) % vis_n;
                else if (vis_n && k == K_A) {
                    status_msg[0] = 0;
                    share_try_mount();
                    sys_sel = vis_sys[sys_pos];
                    scan_roms(sys_sel);
                    screen = SC_ROMS;
                } else if (k == K_B) screen = SC_HOME;
            } else if (screen == SC_ROMS) {
                if (k != K_A && k != K_FAV) status_msg[0] = 0;
                if (rom_n && k == K_FAV) fav_toggle(sys_sel, rom_name[rom_sel]);
                else if (rom_n && k == K_UP) rom_sel = (rom_sel + rom_n - 1) % rom_n;
                else if (rom_n && k == K_DOWN) rom_sel = (rom_sel + 1) % rom_n;
                else if (rom_n && k == K_LEFT) rom_sel = rom_sel >= 10 ? rom_sel - 10 : 0;
                else if (rom_n && k == K_RIGHT) rom_sel = rom_sel + 10 < rom_n ? rom_sel + 10 : rom_n - 1;
                else if (rom_n && k == K_A) {
                    draw_msg("Loading...");
                    present(1);
                    if (launch_game(sys_sel, rom_name[rom_sel]) == 0) break;
                } else if (k == K_B) { sys_refresh(); screen = SC_GAMES; }
            } else if (screen == SC_FAV) {
                if (k != K_A && k != K_FAV) status_msg[0] = 0;
                if (fav_n && k == K_UP) fav_sel = (fav_sel + fav_n - 1) % fav_n;
                else if (fav_n && k == K_DOWN) fav_sel = (fav_sel + 1) % fav_n;
                else if (fav_n && k == K_LEFT) fav_sel = fav_sel >= 10 ? fav_sel - 10 : 0;
                else if (fav_n && k == K_RIGHT) fav_sel = fav_sel + 10 < fav_n ? fav_sel + 10 : fav_n - 1;
                else if (fav_n && k == K_A) {
                    draw_msg("Loading...");
                    present(1);
                    if (launch_entry(&fav[fav_sel]) == 0) break;
                } else if (fav_n && k == K_FAV) {
                    fav_toggle(fav[fav_sel].sys, fav[fav_sel].rom);
                    if (fav_sel >= fav_n) fav_sel = fav_n ? fav_n - 1 : 0;
                } else if (k == K_B) { status_msg[0] = 0; screen = SC_HOME; }
            } else if (screen == SC_HIST) {
                if (k != K_A && k != K_FAV) status_msg[0] = 0;
                if (hist_n && k == K_UP) hist_sel = (hist_sel + hist_n - 1) % hist_n;
                else if (hist_n && k == K_DOWN) hist_sel = (hist_sel + 1) % hist_n;
                else if (hist_n && k == K_LEFT) hist_sel = hist_sel >= 10 ? hist_sel - 10 : 0;
                else if (hist_n && k == K_RIGHT) hist_sel = hist_sel + 10 < hist_n ? hist_sel + 10 : hist_n - 1;
                else if (hist_n && k == K_A) {
                    draw_msg("Loading...");
                    present(1);
                    struct recent e = hist[hist_sel];            /* hist[] is reordered by the launch */
                    if (launch_entry(&e) == 0) break;
                } else if (hist_n && k == K_FAV) fav_toggle(hist[hist_sel].sys, hist[hist_sel].rom);
                else if (k == K_B) { status_msg[0] = 0; screen = SC_HOME; }
            } else if (screen == SC_CONN) {
                if (k == K_UP) conn_sel = (conn_sel + NCONN - 1) % NCONN;
                else if (k == K_DOWN) conn_sel = (conn_sel + 1) % NCONN;
                else if (k == K_B) { status_msg[0] = 0; screen = SC_SETTINGS; }
                else if (k == K_A || ((k == K_LEFT || k == K_RIGHT) && conn_sel == 0)) {
                    status_msg[0] = 0;
                    if (conn_sel == 0) {
                        if (!share_try_mount()) snprintf(status_msg, sizeof status_msg, "SHARE partition not mounted");
                        else if (wifi_on) wifi_stop();
                        else { draw_msg("Starting Wi-Fi..."); present(1); wifi_start(); }
                    } else if (conn_sel == 1) {
                        if (!wifi_on) snprintf(status_msg, sizeof status_msg, "Turn Wi-Fi on first");
                        else { draw_msg("Scanning..."); present(1); if (wifi_scan() == 0 && ap_n) screen = SC_WIFI; }
                    } else if (conn_sel == 2) {
                        if (!wifi_on) snprintf(status_msg, sizeof status_msg, "Turn Wi-Fi on first");
                        else { draw_msg("Testing connection..."); present(1); wifi_test(); }
                    } else if (saved_ssid[0]) wifi_forget();
                }
            } else if (screen == SC_WIFI) {
                if (ap_n && k == K_UP) ap_sel = (ap_sel + ap_n - 1) % ap_n;
                else if (ap_n && k == K_DOWN) ap_sel = (ap_sel + 1) % ap_n;
                else if (k == K_B) { status_msg[0] = 0; screen = SC_CONN; }
                else if (k == K_FAV) { status_msg[0] = 0; draw_msg("Scanning..."); present(1); wifi_scan(); }
                else if (ap_n && k == K_A) {
                    struct ap a = aps[ap_sel];
                    status_msg[0] = 0;
                    if (!a.secured || (!strcmp(a.ssid, saved_ssid) && saved_psk[0])) {
                        draw_msg("Connecting..."); present(1);
                        wifi_connect(a.ssid, a.secured ? saved_psk : "");
                        screen = SC_CONN;
                    } else { kb_reset(a.ssid); screen = SC_PASS; }
                }
            } else if (screen == SC_PASS) {
                if (k == K_FAV) kb_page = (kb_page + 1) % 3;
                else if (k == K_B) kb_del();
                else if (k == K_A) {
                    int r = kb_press();
                    if (r == 1) { draw_msg("Connecting..."); present(1); wifi_connect(kb_ssid, kb_buf); kb_buf[0] = 0; screen = SC_CONN; }
                    else if (r == 2) { kb_buf[0] = 0; screen = SC_WIFI; }
                } else kb_move(k);
            } else if (screen == SC_SETTINGS) {
                if (k == K_UP) set_sel = (set_sel + NSET - 1) % NSET;
                else if (k == K_DOWN) set_sel = (set_sel + 1) % NSET;
                else if (k == K_A && set_sel == 0) { status_msg[0] = 0; screen = SC_GENERAL; }
                else if (k == K_A && set_sel == 1) { status_msg[0] = 0; screen = SC_CONTROLLER; }
                else if (k == K_A && set_sel == 2) { status_msg[0] = 0; screen = SC_CUSTOM; }
                else if (k == K_A && set_sel == 3) { status_msg[0] = 0; wifi_resume(); wifi_status(); conn_sel = conn_top = 0; screen = SC_CONN; }
                else if (k == K_A && set_sel == 4) { status_msg[0] = 0; scr_enter(); screen = SC_SCRAPER; }
                else if (k == K_B) { sel = home_pos(HB_SETTINGS); screen = SC_HOME; }   /* back on the Settings button, wherever the layout put it */
            } else if (screen == SC_SCRAPER) {
                if (k == K_UP) scr_sel = (scr_sel + NSCR - 1) % NSCR;
                else if (k == K_DOWN) scr_sel = (scr_sel + 1) % NSCR;
                else if (k == K_LEFT) scr_sel = scr_sel >= 5 ? scr_sel - 5 : 0;                     /* page through the system list */
                else if (k == K_RIGHT) scr_sel = scr_sel + 5 < NSCR ? scr_sel + 5 : NSCR - 1;
                else if (k == K_A) {
                    status_msg[0] = 0;
                    if (scr_sel < 2 && scr_pid <= 0 && wifi_on) wifi_status();       /* is the connection really still up? */
                    scr_press(scr_sel, wifi_ip[0] != 0);
                }
                else if (k == K_B) { status_msg[0] = 0; screen = SC_SETTINGS; }   /* a run in progress carries on in the background */
            } else if (screen == SC_GENERAL) {
                if (k == K_UP) gen_sel = (gen_sel + NGEN - 1) % NGEN;
                else if (k == K_DOWN) gen_sel = (gen_sel + 1) % NGEN;
                else if (k == K_A && gen_sel == 0) {
                    status_msg[0] = 0;
                    tz_sel = tz_index() < 0 ? 0 : tz_index();
                    screen = SC_TZ;
                } else if (k == K_A && gen_sel == 1) clock_toggle();
                else if (gen_sel == 2 && k == K_A) bright_change(-1, 1);
                else if (gen_sel == 2 && k == K_RIGHT) bright_change(1, 0);
                else if (gen_sel == 2 && k == K_LEFT) bright_change(-1, 0);
                else if (k == K_B) { status_msg[0] = 0; screen = SC_SETTINGS; }
            } else if (screen == SC_CONTROLLER) {
                if (k == K_UP) ctl_sel = (ctl_sel + NCTL - 1) % NCTL;
                else if (k == K_DOWN) ctl_sel = (ctl_sel + 1) % NCTL;
                else if (k == K_A) ctl_toggle(CTL_ID(ctl_sel));
                else if (k == K_B) { status_msg[0] = 0; screen = SC_SETTINGS; }
            } else if (screen == SC_CUSTOM) {
                if (k == K_UP) cust_sel = (cust_sel + NCUST - 1) % NCUST;
                else if (k == K_DOWN) cust_sel = (cust_sel + 1) % NCUST;
                else if (cust_sel == 0 && (k == K_A || k == K_RIGHT)) theme_change(1);
                else if (cust_sel == 0 && k == K_LEFT) theme_change(-1);
                else if (cust_sel == 1 && k == K_A) { status_msg[0] = 0; screen = SC_HOMELAYOUT; }
#if !defined(RGOS_EVDEV_PAD)
                else if (cust_sel == NCUST - 1 && k == K_A) led_follow_toggle();
                else if (cust_sel == NCUST - 2 && k == K_A) { led_split_toggle(); cust_sel = NCUST - 2; }   /* stay on the switch */
#endif
                else if (!led_follow && (cust_sel == 2 || (led_split && cust_sel == 3)) && (k == K_A || k == K_RIGHT)) led_change(cust_sel == 3, 1);
                else if (!led_follow && (cust_sel == 2 || (led_split && cust_sel == 3)) && k == K_LEFT) led_change(cust_sel == 3, -1);
                else if (k == K_B) { status_msg[0] = 0; screen = SC_SETTINGS; }
            } else if (screen == SC_HOMELAYOUT) {
                if (k == K_UP) hl_sel = (hl_sel + NHL - 1) % NHL;
                else if (k == K_DOWN) hl_sel = (hl_sel + 1) % NHL;
                else if (k == K_A) hl_toggle(hl_sel);
                else if (k == K_LEFT) hl_sel = hl_move(hl_sel, -1);
                else if (k == K_RIGHT) hl_sel = hl_move(hl_sel, 1);
                else if (k == K_B) { status_msg[0] = 0; screen = SC_CUSTOM; }
            } else if (screen == SC_TZ) {
                if (k == K_UP) tz_sel = (tz_sel + NTZ - 1) % NTZ;
                else if (k == K_DOWN) tz_sel = (tz_sel + 1) % NTZ;
                else if (k == K_LEFT) tz_sel = tz_sel >= 25 ? tz_sel - 25 : 0;
                else if (k == K_RIGHT) tz_sel = tz_sel + 25 < NTZ ? tz_sel + 25 : NTZ - 1;
                else if (k == K_A) { tz_choose(tz_sel); screen = SC_GENERAL; }
                else if (k == K_B) screen = SC_GENERAL;
            } else if (k == K_B) {
                screen = SC_HOME;
            }
            dirty = 1;
        }

        t = now_ms();
        if (game_pid <= 0 && (dirty || animating || (raw_dirty && t - last_draw >= 1000) || t - last_draw >= 5000)) {
            int full = t - last_full >= 5000;             /* periodic repair in case anything scribbles */
            if (full) last_full = t;
            if (screen != ui_prev) { ui_enter(ui_prev, screen); ui_prev = screen; }
            float real = (float)(t - last_frame) / 1000.0f;   /* a burst starts with a normal frame time, not the idle gap */
            ui_dt = animating && real < 0.05f ? real : animating ? 0.05f : 0.016f;
            last_frame = t;
            ui_busy = 0;
            draw_ui(screen, sel);
            animating = ui_busy;
            present(full);
            last_draw = t;
            dirty = raw_dirty = 0;
        }
    }
}
#endif
