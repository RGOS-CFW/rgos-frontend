/* scraper.h - Settings > Scraper: box art from the LaunchBox Games Database. Included by launcher.c.
 * LaunchBox has no API: the whole database is one Metadata.zip, kept in /share/scraper and searched as it
 * unpacks. The work runs in a forked child; its progress line is read back from SCR_STATUS.
 * Art preference per game: 3D box, then 3D cartridge, then flat box front, then cart front, then title
 * screenshot, then gameplay screenshot (SCR_TYPES); within a type North America beats World beats the rest.
 * Games that already have art in /share/boxart are never touched. */
#define SCR_DIR    SHARE_MNT "/scraper"
#define SCR_ZIP    SCR_DIR "/Metadata.zip"
#define SCR_SEL    SCR_DIR "/systems.txt"
#define SCR_STATUS "/tmp/scrape.status"
#define SCR_MAX    8192                                   /* games per run */

static const struct { const char *dir, *platform; } SCR_PLAT[] = {
    {"nes", "Nintendo Entertainment System"}, {"atari2600", "Atari 2600"}, {"atari5200", "Atari 5200"},
    {"atari7800", "Atari 7800"}, {"lynx", "Atari Lynx"}, {"gb", "Nintendo Game Boy"},
    {"gbc", "Nintendo Game Boy Color"}, {"gba", "Nintendo Game Boy Advance"}, {"c64", "Commodore 64"},
    {"colecovision", "ColecoVision"}, {"gamegear", "Sega Game Gear"}, {"mastersystem", "Sega Master System"},
    {"genesis", "Sega Genesis"}, {"snes", "Super Nintendo Entertainment System"}, {"wswan", "WonderSwan"},
    {"wswanc", "WonderSwan Color"}, {"cps1", "Arcade"}, {"cps2", "Arcade"}, {"cps3", "Arcade"}, {"fbneo", "Arcade"},
    {"mame", "Arcade"}, {"mame2003plus", "Arcade"}, {"neogeo", "SNK Neo Geo AES"}, {"ngp", "SNK Neo Geo Pocket"},
    {"ngpc", "SNK Neo Geo Pocket Color"}, {"pce", "NEC TurboGrafx-16"}, {"pico8", "PICO-8"},
    {"psx", "Sony Playstation"}, {"dreamcast", "Sega Dreamcast"},
};
/* best first: 3D art, then flat art, then screenshots */
static const char *const SCR_TYPES[] = {"Box - 3D", "Cart - 3D", "Box - Front", "Box - Front - Reconstructed",
    "Fanart - Box - Front", "Cart - Front", "Screenshot - Game Title", "Screenshot - Gameplay"};

struct want { const char *platform, *dir; char base[96], key[96], file[96]; long id; int rank; };

static pid_t scr_pid = -1;
static int scr_has_plat(const char *dir)                  /* does LaunchBox have this system's games? */
{
    for (size_t i = 0; i < sizeof SCR_PLAT / sizeof SCR_PLAT[0]; i++) if (!strcmp(SCR_PLAT[i].dir, dir)) return 1;
    return 0;
}
static unsigned long long scr_mask;                       /* selected systems, bit = SYSTEMS index */
static int scr_list[64], scr_n, scr_sel, scr_top;         /* systems that have games */

/* "Legend of Zelda, The - A Link (USA).sfc" and "The Legend of Zelda: A Link" give the same key */
static void scr_key(const char *s, char *out, size_t n)
{
    size_t o = 0, w = 0;
    char word[96];
    for (;; s++) {
        unsigned char c = (unsigned char)*s;
        if (c && c != '(' && c != '[' && (isalnum(c) || c >= 128 || c == '\'')) {
            if (c != '\'' && w < sizeof word - 1) word[w++] = (char)tolower(c);
            continue;
        }
        word[w] = 0;
        if (w && strcmp(word, "the") && o + w < n) { memcpy(out + o, word, w); o += w; }
        w = 0;
        if (c == '&' && o + 3 < n) { memcpy(out + o, "and", 3); o += 3; }
        if (!c || c == '(' || c == '[') break;
    }
    out[o] = 0;
}

static int scr_tag(const char *line, const char *tag, char *out, size_t n)   /* "<tag>value</tag>" on one line */
{
    while (*line == ' ' || *line == '\t') line++;
    size_t t = strlen(tag), o = 0;
    if (*line != '<' || strncmp(line + 1, tag, t) || line[1 + t] != '>') return 0;
    for (const char *p = line + t + 2; *p && *p != '<' && o + 1 < n; p++) {
        static const char *const ent[][2] = {{"&amp;", "&"}, {"&apos;", "'"}, {"&#39;", "'"}, {"&quot;", "\""}};
        int hit = 0;
        for (int i = 0; i < 4 && !hit; i++)
            if (!strncmp(p, ent[i][0], strlen(ent[i][0]))) { out[o++] = *ent[i][1]; p += strlen(ent[i][0]) - 1; hit = 1; }
        if (!hit) out[o++] = *p;
    }
    out[o] = 0;
    return 1;
}

static int scr_by_key(const void *a, const void *b)
{
    const struct want *x = a, *y = b;
    int c = strcmp(x->platform, y->platform);
    return c ? c : strcmp(x->key, y->key);
}
static int scr_by_id(const void *a, const void *b)
{
    long x = ((const struct want *)a)->id, y = ((const struct want *)b)->id;
    return x < y ? -1 : x > y;
}
static int scr_lower(const struct want *a, int n, const struct want *k, int (*cmp)(const void *, const void *))
{
    int lo = 0, hi = n;
    while (lo < hi) { int m = (lo + hi) / 2; if (cmp(&a[m], k) < 0) lo = m + 1; else hi = m; }
    return lo;
}

/* pass 1: give every wanted game its database id (w is sorted by platform + key) */
static void scr_games(FILE *f, struct want *w, int n)
{
    char line[1024], name[160] = "", plat[64] = "", id[24] = "";
    struct want k;
    while (fgets(line, sizeof line, f)) {
        scr_tag(line, "Name", name, sizeof name);
        scr_tag(line, "Platform", plat, sizeof plat);
        scr_tag(line, "DatabaseID", id, sizeof id);
        if (!strstr(line, "</Game>")) continue;
        k.platform = plat;
        scr_key(name, k.key, sizeof k.key);
        for (int i = scr_lower(w, n, &k, scr_by_key); i < n && !scr_by_key(&w[i], &k); i++)
            if (!w[i].id) w[i].id = atol(id);
        name[0] = plat[0] = id[0] = 0;
    }
}

/* pass 2: keep the best image of each id (w is sorted by id) */
static void scr_images(FILE *f, struct want *w, int n)
{
    char line[1024], id[24] = "", file[96] = "", type[48] = "", reg[48] = "";
    struct want k;
    const int ntypes = (int)(sizeof SCR_TYPES / sizeof SCR_TYPES[0]);
    while (fgets(line, sizeof line, f)) {
        scr_tag(line, "DatabaseID", id, sizeof id);
        scr_tag(line, "FileName", file, sizeof file);
        scr_tag(line, "Type", type, sizeof type);
        scr_tag(line, "Region", reg, sizeof reg);
        if (strstr(line, "</Game>")) id[0] = 0;
        if (!strstr(line, "</GameImage>")) continue;
        int t = 0;
        while (t < ntypes && strcmp(type, SCR_TYPES[t])) t++;
        int region = !strcmp(reg, "North America") || !strcmp(reg, "United States") ? 0 : !reg[0] || !strcmp(reg, "World") ? 1 : 2;
        int rank = t * 3 + region;
        k.id = atol(id);
        if (t < ntypes && k.id && file[0] && !strchr(file, '/'))
            for (int i = scr_lower(w, n, &k, scr_by_id); i < n && w[i].id == k.id; i++)
                if (!w[i].file[0] || rank < w[i].rank) { w[i].rank = rank; snprintf(w[i].file, sizeof w[i].file, "%s", file); }
        id[0] = file[0] = type[0] = reg[0] = 0;
    }
}

static void scr_say(const char *fmt, ...)                 /* one line, replaced atomically */
{
    FILE *f = fopen(SCR_STATUS ".new", "w");
    if (!f) return;
    va_list ap;
    va_start(ap, fmt); vfprintf(f, fmt, ap); va_end(ap);
    fclose(f);
    rename(SCR_STATUS ".new", SCR_STATUS);
}

/* download via dst.part, so no half files; progress != NULL: show the size so far in the status line while it runs */
static int scr_curl(const char *url, const char *dst, const char *progress)
{
    char part[640];
    snprintf(part, sizeof part, "%s.part", dst);
    pid_t p = fork();
    if (p == 0) {
        int nul = open("/dev/null", O_RDWR);
        if (nul >= 0) { dup2(nul, 0); dup2(nul, 1); dup2(nul, 2); }
        execl("/bin/curl", "curl", "-fsSL", "--cacert", CA_FILE, "--connect-timeout", "15", "--speed-time", "30",
              "--speed-limit", "100", "-o", part, url, (char *)NULL);
        _exit(127);
    }
    int st = -1, done = p < 0 ? -1 : 0;
    while (!done) {
        if (!progress) { done = waitpid(p, &st, 0) == p ? 1 : -1; break; }
        pid_t w = waitpid(p, &st, WNOHANG);
        if (w == p) { done = 1; break; }
        if (w < 0) { done = -1; break; }
        struct stat sb;
        if (!stat(part, &sb)) scr_say("%s %lld MB", progress, (long long)(sb.st_size >> 20));
        usleep(500000);
    }
    if (done < 0 || !WIFEXITED(st) || WEXITSTATUS(st) || rename(part, dst)) { unlink(part); return -1; }
    return 0;
}

/* the database's Metadata.xml, unpacked to a pipe (no shell involved); scr_unzip_end() = 0 when unzip finished cleanly */
static pid_t scr_up = -1;
static FILE *scr_unzip(void)
{
    int pf[2];
    if (pipe(pf)) return NULL;
    scr_up = fork();
    if (scr_up < 0) { close(pf[0]); close(pf[1]); return NULL; }
    if (!scr_up) {
        int nul = open("/dev/null", O_RDWR);
        dup2(pf[1], 1); close(pf[0]); close(pf[1]);
        if (nul >= 0) { dup2(nul, 0); dup2(nul, 2); }
        execl("/bin/unzip", "unzip", "-p", SCR_ZIP, "Metadata.xml", (char *)NULL);
        _exit(127);
    }
    close(pf[1]);
    FILE *f = fdopen(pf[0], "r");
    if (!f) { close(pf[0]); kill(scr_up, SIGKILL); waitpid(scr_up, NULL, 0); }
    return f;
}
static int scr_unzip_end(FILE *f)
{
    int st = -1;
    fclose(f);
    return waitpid(scr_up, &st, 0) == scr_up && WIFEXITED(st) && !WEXITSTATUS(st) ? 0 : -1;
}

static int scr_have_art(const char *dir, const char *base)
{
    static const char *const ext[] = {"png", "jpg", "jpeg", "bmp", "gif", "tga"};
    char p[320];
    for (int i = 0; i < 6; i++) {
        snprintf(p, sizeof p, SHARE_MNT "/boxart/%s/%s.%s", dir, base, ext[i]);
        if (!access(p, F_OK)) return 1;
    }
    return 0;
}

/* every ROM of the selected systems that has no art yet */
static int scr_collect(struct want *w)
{
    int n = 0;
    for (int s = 0; s < NSYS; s++) {
        if (!(scr_mask >> s & 1)) continue;
        const char *plat = NULL;
        for (size_t i = 0; i < sizeof SCR_PLAT / sizeof SCR_PLAT[0]; i++)
            if (!strcmp(SCR_PLAT[i].dir, SYSTEMS[s].dir)) plat = SCR_PLAT[i].platform;
        char path[160];
        snprintf(path, sizeof path, SHARE_MNT "/roms/%s", SYSTEMS[s].dir);
        DIR *d = plat ? opendir(path) : NULL;
        struct dirent *e;
        while (d && n < SCR_MAX && (e = readdir(d))) {
            if (e->d_name[0] == '.' || e->d_type == DT_DIR || strlen(e->d_name) >= sizeof w->base || !ext_ok(e->d_name, SYSTEMS[s].exts)) continue;
            struct want *g = &w[n];
            memset(g, 0, sizeof *g);
            g->platform = plat;
            g->dir = SYSTEMS[s].dir;
            strcpy(g->base, e->d_name);
            char *dot = strrchr(g->base, '.');
            if (dot) *dot = 0;
            scr_key(g->base, g->key, sizeof g->key);
            if (g->key[0] && !scr_have_art(g->dir, g->base) && !scr_have_art(g->dir, e->d_name)) n++;
        }
        if (d) closedir(d);
    }
    return n;
}

static void scr_work(int update_only)                    /* the child */
{
    mkdir(SCR_DIR, 0777);
    if (update_only || access(SCR_ZIP, R_OK)) {
        scr_say("Downloading database...");
        if (scr_curl("https://gamesdb.launchbox-app.com/Metadata.zip", SCR_ZIP, "Downloading database")) { scr_say("Database download failed"); return; }
        if (update_only) { scr_say("Database updated"); return; }
    }
    struct want *w = malloc(SCR_MAX * sizeof *w);
    if (!w) { scr_say("Out of memory"); return; }
    int n = scr_collect(w), found = 0;
    if (!n) { scr_say("No games are missing art"); return; }
    for (int pass = 0; pass < 2; pass++) {
        if (pass) scr_say("Finding art (a few minutes)...");
        else scr_say("Matching %d games (a few minutes)...", n);
        qsort(w, (size_t)n, sizeof *w, pass ? scr_by_id : scr_by_key);
        FILE *f = scr_unzip();
        if (!f) { scr_say("Cannot run unzip"); return; }
        (pass ? scr_images : scr_games)(f, w, n);
        if (scr_unzip_end(f)) { unlink(SCR_ZIP); scr_say("Database damaged: start again"); return; }
    }
    for (int i = 0; i < n; i++) {
        if (!w[i].file[0]) continue;
        const char *dot = strrchr(w[i].file, '.');
        char url[192], dst[320];
        if (!dot || strpbrk(w[i].file, " ?#%")) continue;
        scr_say("Downloading %d of %d", i + 1, n);
        mkdir(SHARE_MNT "/boxart", 0777);
        snprintf(dst, sizeof dst, SHARE_MNT "/boxart/%s", w[i].dir);
        mkdir(dst, 0777);
        snprintf(dst, sizeof dst, SHARE_MNT "/boxart/%s/%s%s", w[i].dir, w[i].base, !strcasecmp(dot, ".png") ? ".png" : ".jpg");
        snprintf(url, sizeof url, "https://images.launchbox-app.com/%s", w[i].file);
        if (!scr_curl(url, dst, NULL)) found++;
    }
    sync();
    scr_say("Done: %d of %d games got art", found, n);
}

/* ---- menu side ---- */
#define NSCR (3 + scr_n)                                  /* rows: start/stop, update database, all/none, then one per system */

__attribute__((unused)) static void scr_enter(void)
{
    scr_n = 0;
    for (int s = 0; s < NSYS && scr_n < 64; s++) if (scr_has_plat(SYSTEMS[s].dir) && sys_has_roms(s)) scr_list[scr_n++] = s;
    scr_mask = 0;
    char line[32];
    FILE *f = fopen(SCR_SEL, "r");
    while (f && fgets(line, sizeof line, f)) {
        line[strcspn(line, "\r\n")] = 0;
        for (int s = 0; s < NSYS; s++) if (!strcmp(line, SYSTEMS[s].dir)) scr_mask |= 1ull << s;
    }
    if (f) fclose(f);
    scr_sel = scr_top = 0;
    if (scr_pid <= 0 && (f = fopen(SCR_STATUS, "r"))) {   /* a run that ended while Settings was elsewhere: show how it went */
        if (!fgets(status_msg, sizeof status_msg, f)) status_msg[0] = 0;
        status_msg[strcspn(status_msg, "\r\n")] = 0;
        fclose(f);
    }
}

static void scr_store(void)
{
    mkdir(SCR_DIR, 0777);
    FILE *f = fopen(SCR_SEL, "w");
    if (!f) return;
    for (int s = 0; s < NSYS; s++) if (scr_mask >> s & 1) fprintf(f, "%s\n", SYSTEMS[s].dir);
    fclose(f);
}

static void scr_start(int update_only)
{
    unlink(SCR_STATUS);
    scr_say("Starting...");
    scr_pid = fork();
    if (scr_pid == 0) {
        setpgid(0, 0);                                    /* so Stop also ends curl / unzip */
        if (nice(10)) { }
        scr_work(update_only);
        _exit(0);
    }
    if (scr_pid > 0) setpgid(scr_pid, scr_pid);
}

static void scr_stop(void)                                /* silent: also used when a game starts */
{
    if (scr_pid <= 0) return;
    kill(-scr_pid, SIGKILL);
    waitpid(scr_pid, NULL, 0);
    scr_pid = -1;
}

/* Call every so often while a run is going: reaps the child when it is done. show: copy its progress line into the
 * toast (only on the Scraper screen, so it never replaces another screen's message). 1 = the screen needs a redraw. */
__attribute__((unused)) static int scr_poll(int show)
{
    if (scr_pid <= 0) return 0;
    int changed = 0;
    if (waitpid(scr_pid, NULL, WNOHANG) == scr_pid) { scr_pid = -1; changed = 1; }
    if (show) {
        char line[sizeof status_msg] = "";
        FILE *f = fopen(SCR_STATUS, "r");
        if (f) { if (!fgets(line, sizeof line, f)) line[0] = 0; fclose(f); }
        line[strcspn(line, "\r\n")] = 0;
        if (strcmp(line, status_msg)) { memcpy(status_msg, line, sizeof status_msg); changed = 1; }
    }
    return changed;
}

/* A on a row: 0 = start / stop, 1 = update database, 2 = all / none, then one switch per system */
__attribute__((unused)) static void scr_press(int row, int online)
{
    if (row >= 3) { scr_mask ^= 1ull << scr_list[row - 3]; scr_store(); return; }
    if (row == 2) {
        unsigned long long all = 0;
        for (int i = 0; i < scr_n; i++) all |= 1ull << scr_list[i];
        scr_mask = (scr_mask & all) == all ? 0 : all;
        scr_store();
        return;
    }
    if (scr_pid > 0) {
        if (row == 0) {
            scr_stop();
            snprintf(status_msg, sizeof status_msg, "Scraping stopped");
        }
    } else if (!share_mounted) snprintf(status_msg, sizeof status_msg, "SHARE partition not mounted");
    else if (!online) snprintf(status_msg, sizeof status_msg, "Connect to Wi-Fi first");
    else if (row == 0 && !scr_mask) snprintf(status_msg, sizeof status_msg, "Select a system first");
    else scr_start(row == 1);
}

static void scr_row(int i, struct row *r)
{
    int picked = 0;
    for (int k = 0; k < scr_n; k++) picked += (int)(scr_mask >> scr_list[k] & 1);
    if (i == 0) {
        snprintf(r->label, sizeof r->label, scr_pid > 0 ? "Stop scraping" : "Start scraping");
        if (scr_pid <= 0) snprintf(r->value, sizeof r->value, "%s", picked ? "3D box art first" : "Nothing selected");
    } else if (i == 1) {
        snprintf(r->label, sizeof r->label, "Update database");
        snprintf(r->value, sizeof r->value, "%s", access(SCR_ZIP, R_OK) ? "Not downloaded" : "Downloaded");
    } else if (i == 2) {
        snprintf(r->label, sizeof r->label, "Select all / none");
        snprintf(r->value, sizeof r->value, "%d of %d", picked, scr_n);
    } else {
        snprintf(r->label, sizeof r->label, "%s", SYSTEMS[scr_list[i - 3]].name);
        r->kind = RK_SWITCH;
        r->on = (int)(scr_mask >> scr_list[i - 3] & 1);
    }
}
