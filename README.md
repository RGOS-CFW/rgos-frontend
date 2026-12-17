# rgos-frontend

The RG OS frontend: `launcher.c` (launcher UI, game start, in-game menu, settings), `scraper.h` (Settings >
Scraper: LaunchBox box art, included by `launcher.c`), with its generated `font.h` / `tzdata.h`, `stb_image.h`
and the Inter font licence.

This repo is not built on its own. The [RGOS](https://github.com/RGOS-CFW/RGOS) build (`./build.sh`) clones it
(`scripts/fetch-frontend.sh`) and compiles it as the Buildroot package `rgos-launcher`, using the shared
`rgos.h` / `device.h` headers from the RGOS repo.

Build overrides (set when running RGOS `./build.sh`): `FRONTEND_REF=<branch|tag|sha>`, `FRONTEND_URL=<repo>`,
`FRONTEND_DIR=<local checkout>` for development without pushing.

Regenerate data: `python3 tools/gen_font.py [fontdir] > font.h`, `python3 tools/gen_tz.py`.
