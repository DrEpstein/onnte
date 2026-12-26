#define _GNU_SOURCE
#include <dirent.h>
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <strings.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>

#define LINE_MAX_LEN 2048

enum {
    K_NONE = 0,
    K_UP = 1000,
    K_DOWN,
    K_LEFT,
    K_RIGHT,
    K_PGUP,
    K_PGDN,
    K_HOME,
    K_END,
    K_ENTER,
    K_BACKSPACE,
    K_TAB,
    K_BTAB,
    K_ESC,
    K_CTRL_C,
    K_CTRL_U
};

enum {
    TAB_PKGS = 0,
    TAB_MIRRORS,
    TAB_MODULES,
    TAB_SETTINGS,
    TAB_COUNT
};

enum {
    PROMPT_NONE = 0,
    PROMPT_SEARCH,
    PROMPT_INSTALL_TARGET,
    PROMPT_ADD_MIRROR,
    PROMPT_ADD_MODULE
};

typedef struct {
    char *name;
    char *inst_ver;
    char *avail_ver;
    char *source;
    char *desc;
    long long size;
    int installed;
    int available;
} pkg_t;

typedef struct {
    char *name;
    char type;
    char *ext;
    char *ver;
    char *desc;
} mod_t;

typedef struct {
    char *key;
    char *val;
} kv_t;

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} fbuf_t;

static char g_home[PATH_MAX];
static char g_root[PATH_MAX];
static char g_mod_dir[PATH_MAX];
static char g_cache_dir[PATH_MAX];
static char g_cfg_file[PATH_MAX];
static char g_mod_db[PATH_MAX];
static char g_mir_db[PATH_MAX];
static char g_pkg_db[PATH_MAX];

static pkg_t *g_pkgs = NULL;
static size_t g_npkgs = 0;
static size_t g_cap_pkgs = 0;
static size_t g_inst_count = 0;
static size_t g_avail_count = 0;

static int *g_ht = NULL;
static size_t g_ht_cap = 0;

static int *g_filt = NULL;
static size_t g_nfilt = 0;
static size_t g_cap_filt = 0;

static char **g_mirrors = NULL;
static size_t g_nmir = 0;

static mod_t *g_mods = NULL;
static size_t g_nmod = 0;

static kv_t *g_cfgs = NULL;
static size_t g_ncfg = 0;

static struct termios g_orig_termios;
static int g_raw_on = 0;
static volatile sig_atomic_t g_resize = 0;
static int g_rows = 24;
static int g_cols = 80;

static int g_tab = TAB_PKGS;
static int g_pkg_mode = 0;
static int g_sel[TAB_COUNT] = { 0, 0, 0, 0 };
static int g_scroll[TAB_COUNT] = { 0, 0, 0, 0 };

static char g_search[128] = "";
static int g_prompt_mode = PROMPT_NONE;
static char g_prompt_buf[512] = "";
static size_t g_prompt_len = 0;
static int g_show_help = 0;
static char g_status[256] = "ready (? for help, c for config, u to update)";

static void copy_str(char *dst, size_t dst_sz, const char *src) {
    if (dst_sz == 0) return;
    size_t n = strlen(src);
    if (n >= dst_sz) n = dst_sz - 1;
    memcpy(dst, src, n);
    dst[n] = '\0';
}

static int join_path(char *dst, size_t dst_sz, const char *a, const char *b) {
    size_t la = strlen(a);
    size_t lb = strlen(b);
    int need_slash = (la > 0 && a[la - 1] != '/');
    if (la + (size_t)need_slash + lb >= dst_sz) return -1;
    memcpy(dst, a, la);
    size_t pos = la;
    if (need_slash) dst[pos++] = '/';
    memcpy(dst + pos, b, lb + 1);
    return 0;
}

static void trim_nl(char *s) {
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == '\n' || s[n - 1] == '\r')) s[--n] = '\0';
}

static int ci_strstr(const char *hay, const char *needle) {
    if (!needle[0]) return 1;
    if (!hay || !hay[0]) return 0;
    size_t nlen = strlen(needle);
    for (const char *p = hay; *p; p++) {
        size_t i = 0;
        while (i < nlen && p[i] && tolower((unsigned char)p[i]) == tolower((unsigned char)needle[i])) i++;
        if (i == nlen) return 1;
    }
    return 0;
}

static unsigned long long fnv_str(const char *s) {
    unsigned long long h = 14695981039346656037ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= (unsigned long long)*p;
        h *= 1099511628211ULL;
    }
    return h;
}

static void fmt_size(long long bytes, char *out, size_t out_sz) {
    if (bytes <= 0) copy_str(out, out_sz, "-");
    else if (bytes < 1024) snprintf(out, out_sz, "%lldB", bytes);
    else if (bytes < 1024 * 1024) snprintf(out, out_sz, "%.0fK", (double)bytes / 1024.0);
    else snprintf(out, out_sz, "%.1fM", (double)bytes / (1024.0 * 1024.0));
}

static void fb_free(fbuf_t *fb) {
    free(fb->data);
    fb->data = NULL;
    fb->len = 0;
    fb->cap = 0;
}

static void fb_reserve(fbuf_t *fb, size_t add) {
    if (fb->len + add + 1 <= fb->cap) return;
    size_t ncap = fb->cap ? fb->cap * 2 : 8192;
    while (ncap < fb->len + add + 1) ncap *= 2;
    char *nd = realloc(fb->data, ncap);
    if (!nd) return;
    fb->data = nd;
    fb->cap = ncap;
}

static void fb_adds(fbuf_t *fb, const char *s) {
    size_t n = strlen(s);
    fb_reserve(fb, n);
    if (!fb->data || fb->len + n + 1 > fb->cap) return;
    memcpy(fb->data + fb->len, s, n);
    fb->len += n;
    fb->data[fb->len] = '\0';
}

static void fb_pad(fbuf_t *fb, const char *s, int width) {
    if (width <= 0) return;
    int col = 0;
    const unsigned char *p = (const unsigned char *)(s ? s : "");
    while (*p && col < width) {
        unsigned char c = *p++;
        char ch = (c >= 32 && c < 127) ? (char)c : ' ';
        fb_reserve(fb, 1);
        if (fb->data && fb->len + 2 <= fb->cap) {
            fb->data[fb->len++] = ch;
            fb->data[fb->len] = '\0';
        }
        col++;
    }
    while (col < width) {
        fb_reserve(fb, 1);
        if (fb->data && fb->len + 2 <= fb->cap) {
            fb->data[fb->len++] = ' ';
            fb->data[fb->len] = '\0';
        }
        col++;
    }
}

static void fb_addf(fbuf_t *fb, const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n > 0) {
        fb_reserve(fb, (size_t)n);
        if (fb->data && fb->len + (size_t)n + 1 <= fb->cap) {
            vsnprintf(fb->data + fb->len, (size_t)n + 1, fmt, ap2);
            fb->len += (size_t)n;
        }
    }
    va_end(ap2);
}

static void write_all(int fd, const char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t w = write(fd, buf + off, len - off);
        if (w < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (w == 0) break;
        off += (size_t)w;
    }
}

static void get_term_size(void) {
    struct winsize ws;
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_row > 0 && ws.ws_col > 0) {
        g_rows = ws.ws_row;
        g_cols = ws.ws_col;
    } else {
        g_rows = 24;
        g_cols = 80;
    }
}

static void on_winch(int sig) {
    (void)sig;
    g_resize = 1;
}

static void disable_raw(void) {
    if (!g_raw_on) return;
    const char *seq = "\033[?25h\033[?1049l\033[0m";
    write_all(STDOUT_FILENO, seq, strlen(seq));
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &g_orig_termios);
    g_raw_on = 0;
}

static int enable_raw(void) {
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) return -1;
    if (tcgetattr(STDIN_FILENO, &g_orig_termios) != 0) return -1;
    struct termios raw = g_orig_termios;
    raw.c_iflag &= (tcflag_t)~(BRKINT | ICRNL | INPCK | ISTRIP | IXON);
    raw.c_lflag &= (tcflag_t)~(ECHO | ICANON | IEXTEN | ISIG);
    raw.c_cflag |= (tcflag_t)(CS8);
    raw.c_cc[VMIN] = 0;
    raw.c_cc[VTIME] = 1;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw) != 0) return -1;
    g_raw_on = 1;
    const char *seq = "\033[?1049h\033[?25l";
    write_all(STDOUT_FILENO, seq, strlen(seq));
    return 0;
}

static int read_byte_timeout(unsigned char *out) {
    return read(STDIN_FILENO, out, 1) == 1 ? 1 : 0;
}

static int read_key(void) {
    unsigned char c;
    ssize_t n = read(STDIN_FILENO, &c, 1);
    if (n <= 0) return K_NONE;
    if (c == 3) return K_CTRL_C;
    if (c == 21) return K_CTRL_U;
    if (c == '\r' || c == '\n') return K_ENTER;
    if (c == 127 || c == 8) return K_BACKSPACE;
    if (c == '\t') return K_TAB;
    if (c == 27) {
        unsigned char s1 = 0, s2 = 0;
        if (!read_byte_timeout(&s1)) return K_ESC;
        if (s1 == '[') {
            if (!read_byte_timeout(&s2)) return K_ESC;
            if (s2 == 'A') return K_UP;
            if (s2 == 'B') return K_DOWN;
            if (s2 == 'C') return K_RIGHT;
            if (s2 == 'D') return K_LEFT;
            if (s2 == 'Z') return K_BTAB;
            if (s2 == 'H') return K_HOME;
            if (s2 == 'F') return K_END;
            if (s2 >= '0' && s2 <= '9') {
                unsigned char s3 = 0;
                while (read_byte_timeout(&s3) && s3 != '~') {}
                if (s2 == '5') return K_PGUP;
                if (s2 == '6') return K_PGDN;
                if (s2 == '1') return K_HOME;
                if (s2 == '4') return K_END;
            }
            return K_NONE;
        }
        if (s1 == 'O') {
            if (!read_byte_timeout(&s2)) return K_ESC;
            if (s2 == 'A') return K_UP;
            if (s2 == 'B') return K_DOWN;
            if (s2 == 'C') return K_RIGHT;
            if (s2 == 'D') return K_LEFT;
            if (s2 == 'H') return K_HOME;
            if (s2 == 'F') return K_END;
            return K_NONE;
        }
        return K_ESC;
    }
    return (int)c;
}

static void free_pkgs(void) {
    for (size_t i = 0; i < g_npkgs; i++) {
        free(g_pkgs[i].name);
        free(g_pkgs[i].inst_ver);
        free(g_pkgs[i].avail_ver);
        free(g_pkgs[i].source);
        free(g_pkgs[i].desc);
    }
    free(g_pkgs);
    g_pkgs = NULL;
    g_npkgs = 0;
    g_cap_pkgs = 0;
    g_inst_count = 0;
    g_avail_count = 0;
    free(g_ht);
    g_ht = NULL;
    g_ht_cap = 0;
}

static void free_mirrors(void) {
    for (size_t i = 0; i < g_nmir; i++) free(g_mirrors[i]);
    free(g_mirrors);
    g_mirrors = NULL;
    g_nmir = 0;
}

static void free_mods(void) {
    for (size_t i = 0; i < g_nmod; i++) {
        free(g_mods[i].name);
        free(g_mods[i].ext);
        free(g_mods[i].ver);
        free(g_mods[i].desc);
    }
    free(g_mods);
    g_mods = NULL;
    g_nmod = 0;
}

static void free_cfgs(void) {
    for (size_t i = 0; i < g_ncfg; i++) {
        free(g_cfgs[i].key);
        free(g_cfgs[i].val);
    }
    free(g_cfgs);
    g_cfgs = NULL;
    g_ncfg = 0;
}

static void ht_grow(void) {
    size_t ncap = g_ht_cap ? g_ht_cap * 2 : 1024;
    int *nt = malloc(ncap * sizeof(int));
    if (!nt) return;
    for (size_t i = 0; i < ncap; i++) nt[i] = -1;
    for (size_t i = 0; i < g_npkgs; i++) {
        size_t pos = (size_t)(fnv_str(g_pkgs[i].name) & (ncap - 1));
        while (nt[pos] != -1) pos = (pos + 1) & (ncap - 1);
        nt[pos] = (int)i;
    }
    free(g_ht);
    g_ht = nt;
    g_ht_cap = ncap;
}

static int pkg_find_or_add(const char *name, const char *src) {
    if (!g_ht || (g_npkgs + 1) * 10 >= g_ht_cap * 6) ht_grow();
    if (!g_ht) return -1;
    size_t pos = (size_t)(fnv_str(name) & (g_ht_cap - 1));
    while (g_ht[pos] != -1) {
        int idx = g_ht[pos];
        const char *have = g_pkgs[idx].source;
        if (strcmp(g_pkgs[idx].name, name) == 0 && (!have || !have[0] || strcmp(have, src) == 0)) return idx;
        pos = (pos + 1) & (g_ht_cap - 1);
    }
    if (g_npkgs == g_cap_pkgs) {
        size_t ncap = g_cap_pkgs ? g_cap_pkgs * 2 : 256;
        pkg_t *np = realloc(g_pkgs, ncap * sizeof(*np));
        if (!np) return -1;
        g_pkgs = np;
        g_cap_pkgs = ncap;
    }
    int idx = (int)g_npkgs++;
    memset(&g_pkgs[idx], 0, sizeof(pkg_t));
    g_pkgs[idx].name = strdup(name);
    g_pkgs[idx].source = strdup(src);
    g_ht[pos] = idx;
    return idx;
}

static void replace_str(char **dst, const char *val) {
    free(*dst);
    *dst = strdup(val ? val : "");
}

static void load_installed_pkgs(void) {
    FILE *fp = fopen(g_pkg_db, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0]) continue;
        char *f[5] = { line, "", "", "0", "" };
        char *p = line;
        for (int i = 1; i < 5 && (p = strchr(p, '|')) != NULL; i++) {
            *p++ = '\0';
            f[i] = p;
        }
        int idx = pkg_find_or_add(f[0], f[4]);
        if (idx < 0) continue;
        if (!g_pkgs[idx].installed) g_inst_count++;
        g_pkgs[idx].installed = 1;
        replace_str(&g_pkgs[idx].inst_ver, f[3]);
    }
    fclose(fp);
}

static void flush_avail(const char *name, const char *ver, long long sz, const char *src, const char *desc) {
    if (!name || !name[0]) return;
    int idx = pkg_find_or_add(name, src);
    if (idx < 0) return;
    if (!g_pkgs[idx].available) g_avail_count++;
    g_pkgs[idx].available = 1;
    if (!g_pkgs[idx].source || !g_pkgs[idx].source[0]) replace_str(&g_pkgs[idx].source, src);
    if (g_pkgs[idx].avail_ver && strverscmp(ver, g_pkgs[idx].avail_ver) < 0) return;
    replace_str(&g_pkgs[idx].avail_ver, ver && ver[0] ? ver : "0");
    if (sz > 0) g_pkgs[idx].size = sz;
    if (desc && desc[0]) replace_str(&g_pkgs[idx].desc, desc);
}

static const char *field(const char *line, const char *key) {
    size_t n = strlen(key);
    if (strncasecmp(line, key, n) != 0 || line[n] != ':') return NULL;
    line += n + 1;
    while (*line == ' ') line++;
    return line;
}

static void split_cpv(const char *cpv, char *name, size_t nsz, char *ver, size_t vsz) {
    const char *slash = strrchr(cpv, '/');
    const char *base = slash ? slash + 1 : cpv;
    const char *cut = NULL;
    for (const char *p = base; *p; p++) {
        if (*p != '-' || !isdigit((unsigned char)p[1])) continue;
        const char *q = p + 1;
        while (isdigit((unsigned char)*q) || *q == '.') q++;
        if (islower((unsigned char)*q)) q++;
        if (!*q || *q == '_' || *q == '-') {
            cut = p;
            break;
        }
    }
    snprintf(name, nsz, "%.*s", cut ? (int)(cut - base) : (int)strlen(base), base);
    copy_str(ver, vsz, cut ? cut + 1 : "0");
}

static void load_index(const char *path, const char *src) {
    FILE *fp = fopen(path, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    char name[128] = "", ver[128] = "", desc[256] = "";
    long long sz = 0;
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        const char *v;
        if (!line[0]) {
            flush_avail(name, ver, sz, src, desc);
            name[0] = ver[0] = desc[0] = '\0';
            sz = 0;
        } else if ((v = field(line, "CPV"))) split_cpv(v, name, sizeof(name), ver, sizeof(ver));
        else if ((v = field(line, "Package")) || (v = field(line, "Name"))) copy_str(name, sizeof(name), v);
        else if ((v = field(line, "Version"))) copy_str(ver, sizeof(ver), v);
        else if ((v = field(line, "Size"))) sz = strtoll(v, NULL, 10);
        else if ((v = field(line, "Description")) || (v = field(line, "Summary")) || (v = field(line, "DESC")))
            copy_str(desc, sizeof(desc), v);
    }
    flush_avail(name, ver, sz, src, desc);
    fclose(fp);
}

static void load_indexes(void) {
    static const char suffix[] = "-Packages";
    struct dirent **list = NULL;
    int n = scandir(g_cache_dir, &list, NULL, alphasort);
    for (int i = 0; i < n; i++) {
        size_t len = strlen(list[i]->d_name);
        size_t sl = sizeof(suffix) - 1;
        char path[PATH_MAX], src[64];
        if (len > sl && strcmp(list[i]->d_name + len - sl, suffix) == 0 &&
            join_path(path, sizeof(path), g_cache_dir, list[i]->d_name) == 0) {
            snprintf(src, sizeof(src), "%.*s", (int)(len - sl), list[i]->d_name);
            load_index(path, src);
        }
        free(list[i]);
    }
    free(list);
}

static int cmp_pkg(const void *a, const void *b) {
    const pkg_t *pa = (const pkg_t *)a;
    const pkg_t *pb = (const pkg_t *)b;
    if (pa->installed != pb->installed) return pb->installed - pa->installed;
    return strcmp(pa->name, pb->name);
}

static void load_mirrors(void) {
    free_mirrors();
    FILE *fp = fopen(g_mir_db, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        char **nm = realloc(g_mirrors, (g_nmir + 1) * sizeof(char *));
        if (!nm) break;
        g_mirrors = nm;
        g_mirrors[g_nmir++] = strdup(line);
    }
    fclose(fp);
}

static void load_modules(void) {
    free_mods();
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0]) continue;
        char *f1 = line;
        char *f2 = strchr(f1, '|');
        if (!f2) continue;
        *f2++ = '\0';
        char *f3 = strchr(f2, '|');
        char *ext = "-";
        char *ver = "0";
        char *desc = "-";
        if (f3) {
            *f3++ = '\0';
            ext = f3;
            char *f4 = strchr(f3, '|');
            if (f4) {
                *f4++ = '\0';
                ver = f4;
                char *f5 = strchr(f4, '|');
                if (f5) {
                    *f5++ = '\0';
                    desc = f5;
                }
            }
        }
        mod_t *nm = realloc(g_mods, (g_nmod + 1) * sizeof(*nm));
        if (!nm) break;
        g_mods = nm;
        g_mods[g_nmod].name = strdup(f1);
        g_mods[g_nmod].type = f2[0];
        g_mods[g_nmod].ext = strdup(ext);
        g_mods[g_nmod].ver = strdup(ver);
        g_mods[g_nmod].desc = strdup(desc);
        g_nmod++;
    }
    fclose(fp);
}

static void load_cfgs(void) {
    free_cfgs();
    FILE *fp = fopen(g_cfg_file, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        char *eq = strchr(line, '=');
        if (!eq) continue;
        *eq++ = '\0';
        kv_t *nc = realloc(g_cfgs, (g_ncfg + 1) * sizeof(*nc));
        if (!nc) break;
        g_cfgs = nc;
        g_cfgs[g_ncfg].key = strdup(line);
        g_cfgs[g_ncfg].val = strdup(eq);
        g_ncfg++;
    }
    fclose(fp);
}

static void rebuild_filter(void) {
    g_nfilt = 0;
    for (size_t i = 0; i < g_npkgs; i++) {
        pkg_t *p = &g_pkgs[i];
        if (g_pkg_mode == 1 && !p->installed) continue;
        if (g_pkg_mode == 2 && !p->available) continue;
        if (g_search[0]) {
            if (!ci_strstr(p->name, g_search) && !ci_strstr(p->desc ? p->desc : "", g_search)) continue;
        }
        if (g_nfilt == g_cap_filt) {
            size_t ncap = g_cap_filt ? g_cap_filt * 2 : 512;
            int *nf = realloc(g_filt, ncap * sizeof(int));
            if (!nf) break;
            g_filt = nf;
            g_cap_filt = ncap;
        }
        g_filt[g_nfilt++] = (int)i;
    }
}

static int tab_count(int tab) {
    if (tab == TAB_PKGS) return (int)g_nfilt;
    if (tab == TAB_MIRRORS) return (int)g_nmir;
    if (tab == TAB_MODULES) return (int)g_nmod;
    return (int)g_ncfg + 4;
}

static void clamp_sel(void) {
    for (int t = 0; t < TAB_COUNT; t++) {
        int n = tab_count(t);
        if (n <= 0) {
            g_sel[t] = 0;
            g_scroll[t] = 0;
        } else {
            if (g_sel[t] >= n) g_sel[t] = n - 1;
            if (g_sel[t] < 0) g_sel[t] = 0;
        }
    }
}

static void load_all(void) {
    free_pkgs();
    load_installed_pkgs();
    load_indexes();
    free(g_ht);
    g_ht = NULL;
    g_ht_cap = 0;
    if (g_npkgs > 1) qsort(g_pkgs, g_npkgs, sizeof(pkg_t), cmp_pkg);
    load_mirrors();
    load_modules();
    load_cfgs();
    rebuild_filter();
    clamp_sel();
}

static void run_external(char *const argv[], const char *env_action, int wait_enter) {
    disable_raw();
    const char *clr = "\033[2J\033[H";
    write_all(STDOUT_FILENO, clr, strlen(clr));
    if (wait_enter) {
        fputs(">>>", stdout);
        for (int i = 0; argv[i]; i++) printf(" %s", argv[i]);
        fputs("\n\n", stdout);
        fflush(stdout);
    }

    void (*old_int)(int) = signal(SIGINT, SIG_IGN);
    pid_t pid = fork();
    if (pid == 0) {
        signal(SIGINT, SIG_DFL);
        if (env_action && env_action[0]) setenv("NNT_ACTION", env_action, 1);
        execvp(argv[0], argv);
        perror(argv[0]);
        _exit(127);
    }
    int status = 0;
    int rc = -1;
    if (pid > 0 && waitpid(pid, &status, 0) >= 0) {
        rc = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    }
    signal(SIGINT, old_int);

    if (wait_enter) {
        printf("\n[exit %d] Press Enter to return...", rc);
        fflush(stdout);
        char tmp[16];
        if (!fgets(tmp, sizeof(tmp), stdin)) {}
    }

    enable_raw();
    load_all();
    snprintf(g_status, sizeof(g_status), "command finished (exit %d)", rc);
}

static void pkg_cmd(const pkg_t *p, char *op) {
    char spec[256];
    copy_str(spec, sizeof(spec), p->name);
    int add = op[0] == '+';
    for (size_t i = 0; add && i < g_nmod; i++) {
        if (g_mods[i].type == 'p' && p->source && strcmp(g_mods[i].name, p->source) == 0) {
            snprintf(spec, sizeof(spec), "%s:%s", p->source, p->name);
            break;
        }
    }
    char *argv[] = { "nnt", spec, op, NULL };
    run_external(argv, NULL, 1);
}

static void open_config_module(void) {
    char p[PATH_MAX];
    if (join_path(p, sizeof(p), g_mod_dir, "config") == 0 && access(p, X_OK) == 0) {
        char *argv[] = { p, NULL };
        run_external(argv, "run", 0);
        copy_str(g_status, sizeof(g_status), "returned from config");
    } else {
        copy_str(g_status, sizeof(g_status), "config f-module missing (register via: nnt ./config +modular)");
    }
}

static void render_help_overlay(fbuf_t *fb) {
    const char *lines[] = {
        " onnte TUI keybindings ",
        "--------------------------------------------------",
        " 1-4 / Tab / Shift-Tab   switch tabs",
        " Up/Down / j/k / PgUp/Dn navigate list",
        " /                       search packages (live)",
        " a                       cycle All/Installed/Avail",
        " Enter / i / +           install / run f-module",
        " d / -                   remove selected item",
        " =                       verify selected item",
        " V                       verify all mirrors",
        " b                       build package (+build)",
        " I                       install custom file/name",
        " u / U                   nnt update / nnt upgrade",
        " c                       open config TUI module",
        " r                       reload databases",
        " q / Ctrl-C              quit",
        "--------------------------------------------------",
        " Press any key to close "
    };
    int nlines = (int)(sizeof(lines) / sizeof(lines[0]));
    int bw = 52;
    int top = (g_rows - nlines) / 2;
    int left = (g_cols - bw) / 2;
    if (top < 1) top = 1;
    if (left < 1) left = 1;
    for (int i = 0; i < nlines; i++) {
        fb_addf(fb, "\033[%d;%dH\033[44;97m", top + i + 1, left + 1);
        fb_pad(fb, lines[i], bw);
        fb_adds(fb, "\033[0m");
    }
}

static void render(void) {
    get_term_size();
    fbuf_t fb = { 0 };
    fb_adds(&fb, "\033[H\033[?25l");

    if (g_rows < 10 || g_cols < 50) {
        fb_adds(&fb, "\033[2J\033[HTerminal too small");
        write_all(STDOUT_FILENO, fb.data, fb.len);
        fb_free(&fb);
        return;
    }

    const char *tnames[TAB_COUNT] = { "1 Packages", "2 Mirrors", "3 Modules", "4 Settings" };
    fb_adds(&fb, "\033[44;97;1m onnte ");
    for (int i = 0; i < TAB_COUNT; i++) {
        if (i == g_tab) fb_adds(&fb, "\033[47;30;1m");
        else fb_adds(&fb, "\033[44;97m");
        fb_addf(&fb, " %s ", tnames[i]);
    }
    fb_adds(&fb, "\033[44;97m");
    int used = 7 + 12 + 11 + 11 + 12;
    char stats[160];
    snprintf(stats, sizeof(stats), "inst:%zu avail:%zu mod:%zu mir:%zu ", g_inst_count, g_avail_count, g_nmod, g_nmir);
    int slen = (int)strlen(stats);
    for (int i = used; i < g_cols - slen; i++) fb_adds(&fb, " ");
    if (g_cols - used >= slen) fb_adds(&fb, stats);
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[2K\033[33m");
    char sub[256];
    if (g_tab == TAB_PKGS) {
        const char *mnames[3] = { "All", "Installed", "Available" };
        snprintf(sub, sizeof(sub), " View: %s | Showing: %zu | Filter: %s",
                 mnames[g_pkg_mode], g_nfilt, g_search[0] ? g_search : "(none)");
    } else if (g_tab == TAB_MIRRORS) {
        snprintf(sub, sizeof(sub), " Mirrors (%s) | a: add  d: remove  =: check  V: check all", g_mir_db);
    } else if (g_tab == TAB_MODULES) {
        snprintf(sub, sizeof(sub), " Modules (%s) | a: add  d: remove  =: check  Enter: run f-module", g_mod_db);
    } else {
        snprintf(sub, sizeof(sub), " Settings (%s) | Enter/e: open config TUI  u: update  U: upgrade  R: reset", g_cfg_file);
    }
    fb_pad(&fb, sub, g_cols);
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[2K\033[2m");
    for (int i = 0; i < g_cols; i++) fb_adds(&fb, "-");
    fb_adds(&fb, "\033[0m\r\n");

    int list_h = g_rows - 6;
    if (list_h < 1) list_h = 1;
    int total = tab_count(g_tab);
    int sel = g_sel[g_tab];
    int scr = g_scroll[g_tab];
    if (sel < scr) scr = sel;
    if (sel >= scr + list_h) scr = sel - list_h + 1;
    if (scr < 0) scr = 0;
    g_scroll[g_tab] = scr;

    for (int r = 0; r < list_h; r++) {
        int idx = scr + r;
        fb_adds(&fb, "\033[2K");
        if (idx < total) {
            int is_sel = (idx == sel);
            if (is_sel) fb_adds(&fb, "\033[7;1m");

            if (g_tab == TAB_PKGS) {
                pkg_t *p = &g_pkgs[g_filt[idx]];
                const char *st = "[ ]";
                if (p->installed && p->available && p->inst_ver && p->avail_ver &&
                    strcmp(p->inst_ver, p->avail_ver) != 0) st = "[U]";
                else if (p->installed) st = "[I]";
                if (!is_sel) {
                    if (st[1] == 'I') fb_adds(&fb, "\033[32m");
                    else if (st[1] == 'U') fb_adds(&fb, "\033[33m");
                    else fb_adds(&fb, "\033[2m");
                }
                fb_addf(&fb, " %s ", st);
                if (!is_sel) fb_adds(&fb, "\033[0m");
                char ver_buf[96];
                if (p->installed && p->available && p->inst_ver && p->avail_ver &&
                    strcmp(p->inst_ver, p->avail_ver) != 0) {
                    snprintf(ver_buf, sizeof(ver_buf), "%s->%s", p->inst_ver, p->avail_ver);
                } else if (p->installed) {
                    copy_str(ver_buf, sizeof(ver_buf), p->inst_ver ? p->inst_ver : "0");
                } else {
                    copy_str(ver_buf, sizeof(ver_buf), p->avail_ver ? p->avail_ver : "0");
                }
                char sz_buf[24];
                fmt_size(p->size, sz_buf, sizeof(sz_buf));
                int name_w = 24;
                int ver_w = 18;
                int src_w = 8;
                int sz_w = 6;
                int desc_w = g_cols - 6 - name_w - ver_w - src_w - sz_w - 4;
                fb_pad(&fb, p->name, name_w);
                fb_adds(&fb, " ");
                fb_pad(&fb, ver_buf, ver_w);
                fb_adds(&fb, " ");
                fb_pad(&fb, p->source ? p->source : "-", src_w);
                fb_adds(&fb, " ");
                fb_pad(&fb, sz_buf, sz_w);
                if (desc_w > 4) {
                    fb_adds(&fb, " ");
                    fb_pad(&fb, p->desc ? p->desc : "", desc_w);
                }
            } else if (g_tab == TAB_MIRRORS) {
                fb_adds(&fb, " * ");
                fb_pad(&fb, g_mirrors[idx], g_cols - 3);
            } else if (g_tab == TAB_MODULES) {
                mod_t *m = &g_mods[idx];
                char tbuf[8];
                snprintf(tbuf, sizeof(tbuf), "[%c]", m->type);
                fb_adds(&fb, " ");
                fb_adds(&fb, tbuf);
                fb_adds(&fb, " ");
                int nw = 16, ew = 12, vw = 8;
                int dw = g_cols - 6 - nw - ew - vw - 3;
                fb_pad(&fb, m->name, nw);
                fb_adds(&fb, " ");
                fb_pad(&fb, m->ext, ew);
                fb_adds(&fb, " ");
                fb_pad(&fb, m->ver, vw);
                if (dw > 4) {
                    fb_adds(&fb, " ");
                    fb_pad(&fb, m->desc, dw);
                }
            } else {
                if ((size_t)idx < g_ncfg) {
                    fb_adds(&fb, "   ");
                    fb_pad(&fb, g_cfgs[idx].key, 16);
                    fb_adds(&fb, " = ");
                    fb_pad(&fb, g_cfgs[idx].val, g_cols - 22);
                } else {
                    const char *acts[4] = {
                        "[Action] Open interactive config TUI (make.conf editor)",
                        "[Action] Run nnt update (sync mirror indexes)",
                        "[Action] Run nnt upgrade (upgrade outdated packages)",
                        "[Action] Run nnt reset (wipe all onnte state)"
                    };
                    size_t ai = (size_t)idx - g_ncfg;
                    fb_adds(&fb, " > ");
                    fb_pad(&fb, acts[ai], g_cols - 3);
                }
            }
            fb_adds(&fb, "\033[0m");
        } else if (total == 0 && r == 1) {
            fb_adds(&fb, "\033[2m   (empty)\033[0m");
        }
        fb_adds(&fb, "\r\n");
    }

    fb_adds(&fb, "\033[2K\033[2m");
    for (int i = 0; i < g_cols; i++) fb_adds(&fb, "-");
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[2K");
    if (g_prompt_mode != PROMPT_NONE) {
        const char *plbl = " Input: ";
        if (g_prompt_mode == PROMPT_SEARCH) plbl = " Search: ";
        else if (g_prompt_mode == PROMPT_INSTALL_TARGET) plbl = " Package or file (+): ";
        else if (g_prompt_mode == PROMPT_ADD_MIRROR) plbl = " Mirror URL (+mirror): ";
        else if (g_prompt_mode == PROMPT_ADD_MODULE) plbl = " Module path (+modular): ";
        fb_adds(&fb, "\033[1;36m");
        fb_adds(&fb, plbl);
        fb_adds(&fb, "\033[0m");
        int max_vis = g_cols - (int)strlen(plbl) - 2;
        if (max_vis < 4) max_vis = 4;
        const char *shown = g_prompt_buf;
        if ((int)g_prompt_len > max_vis) shown = g_prompt_buf + (g_prompt_len - (size_t)max_vis);
        fb_adds(&fb, shown);
        fb_adds(&fb, "_");
    } else {
        fb_adds(&fb, "\033[32m ");
        fb_pad(&fb, g_status, g_cols - 1);
        fb_adds(&fb, "\033[0m");
    }
    fb_adds(&fb, "\r\n");

    fb_adds(&fb, "\033[40;37m");
    const char *bar = g_prompt_mode == PROMPT_SEARCH
        ? " Type to filter live | Enter: keep filter | Esc: clear"
        : (g_prompt_mode != PROMPT_NONE
           ? " Enter: submit | Esc: cancel | Ctrl-U: clear"
           : " /: search | a: filter | +/-: inst/rem | =: check | u/U: upd/upg | c: cfg | ?: help | q: quit");
    fb_pad(&fb, bar, g_cols);
    fb_adds(&fb, "\033[0m");

    if (g_show_help) render_help_overlay(&fb);
    if (fb.data) write_all(STDOUT_FILENO, fb.data, fb.len);
    fb_free(&fb);
}

static void handle_prompt_key(int k) {
    if (k == K_ESC || k == K_CTRL_C) {
        if (g_prompt_mode == PROMPT_SEARCH) {
            g_search[0] = '\0';
            rebuild_filter();
            clamp_sel();
            copy_str(g_status, sizeof(g_status), "search cleared");
        }
        g_prompt_mode = PROMPT_NONE;
        g_prompt_buf[0] = '\0';
        g_prompt_len = 0;
        return;
    }
    if (k == K_ENTER) {
        int mode = g_prompt_mode;
        char val[512];
        copy_str(val, sizeof(val), g_prompt_buf);
        g_prompt_mode = PROMPT_NONE;
        g_prompt_buf[0] = '\0';
        g_prompt_len = 0;
        if (mode == PROMPT_SEARCH) {
            snprintf(g_status, sizeof(g_status), "filter '%s' (%zu matches)", g_search, g_nfilt);
        } else if (val[0]) {
            if (mode == PROMPT_INSTALL_TARGET) {
                char *argv[] = { "nnt", val, "+", NULL };
                run_external(argv, NULL, 1);
            } else if (mode == PROMPT_ADD_MIRROR) {
                char *argv[] = { "nnt", val, "+mirror", NULL };
                run_external(argv, NULL, 1);
            } else if (mode == PROMPT_ADD_MODULE) {
                char *argv[] = { "nnt", val, "+modular", NULL };
                run_external(argv, NULL, 1);
            }
        }
        return;
    }
    if (k == K_BACKSPACE) {
        if (g_prompt_len > 0) g_prompt_buf[--g_prompt_len] = '\0';
    } else if (k == K_CTRL_U) {
        g_prompt_len = 0;
        g_prompt_buf[0] = '\0';
    } else if (k >= 32 && k < 127 && g_prompt_len + 1 < sizeof(g_prompt_buf)) {
        g_prompt_buf[g_prompt_len++] = (char)k;
        g_prompt_buf[g_prompt_len] = '\0';
    }
    if (g_prompt_mode == PROMPT_SEARCH) {
        copy_str(g_search, sizeof(g_search), g_prompt_buf);
        rebuild_filter();
        g_sel[TAB_PKGS] = 0;
        g_scroll[TAB_PKGS] = 0;
        clamp_sel();
    }
}

static void start_prompt(int mode, const char *initial) {
    g_prompt_mode = mode;
    copy_str(g_prompt_buf, sizeof(g_prompt_buf), initial ? initial : "");
    g_prompt_len = strlen(g_prompt_buf);
}

int main(void) {
    const char *action = getenv("NNT_ACTION");
    if (action && strcmp(action, "info") == 0) {
        puts("f");
        puts("name=tui");
        puts("ext=-");
        puts("ver=1.0");
        puts("desc=Interactive TUI manager for packages, mirrors, modules, and config");
        return 0;
    }

    const char *home = getenv("NNT_HOME");
    const char *root = getenv("NNT_ROOT");
    const char *cache = getenv("NNT_CACHE");
    const char *mir = getenv("NNT_MIRRORS");
    const char *pkg = getenv("NNT_PACKAGES");
    copy_str(g_home, sizeof(g_home), (home && home[0]) ? home : "/var/lib/onnte");
    copy_str(g_root, sizeof(g_root), (root && root[0]) ? root : "/");
    if (join_path(g_mod_dir, sizeof(g_mod_dir), g_home, "modules") != 0 ||
        join_path(g_cfg_file, sizeof(g_cfg_file), g_home, "onnte.conf") != 0 ||
        join_path(g_mod_db, sizeof(g_mod_db), g_home, "modules.db") != 0) {
        fputs("tui: path too long\n", stderr);
        return 1;
    }
    if (cache && cache[0]) copy_str(g_cache_dir, sizeof(g_cache_dir), cache);
    else if (join_path(g_cache_dir, sizeof(g_cache_dir), g_home, "cache") != 0) return 1;
    if (mir && mir[0]) copy_str(g_mir_db, sizeof(g_mir_db), mir);
    else if (join_path(g_mir_db, sizeof(g_mir_db), g_home, "mirrors.db") != 0) return 1;
    if (pkg && pkg[0]) copy_str(g_pkg_db, sizeof(g_pkg_db), pkg);
    else if (join_path(g_pkg_db, sizeof(g_pkg_db), g_home, "packages.db") != 0) return 1;

    load_all();
    if (enable_raw() != 0) {
        fputs("tui: interactive TTY required\n", stderr);
        free_pkgs();
        free_mirrors();
        free_mods();
        free_cfgs();
        free(g_filt);
        return 1;
    }
    atexit(disable_raw);

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_winch;
    sigaction(SIGWINCH, &sa, NULL);

    render();
    while (1) {
        if (g_resize) {
            g_resize = 0;
            render();
        }
        int k = read_key();
        if (k == K_NONE) continue;

        if (g_show_help) {
            g_show_help = 0;
            render();
            continue;
        }
        if (g_prompt_mode != PROMPT_NONE) {
            handle_prompt_key(k);
            render();
            continue;
        }

        int total = tab_count(g_tab);
        int list_h = g_rows - 6;
        if (list_h < 1) list_h = 1;

        if (k == 'q' || k == K_CTRL_C) break;
        else if (k == '?' || k == 'h') g_show_help = 1;
        else if (k == '1') g_tab = TAB_PKGS;
        else if (k == '2') g_tab = TAB_MIRRORS;
        else if (k == '3') g_tab = TAB_MODULES;
        else if (k == '4') g_tab = TAB_SETTINGS;
        else if (k == K_TAB || k == K_RIGHT || k == 'l') g_tab = (g_tab + 1) % TAB_COUNT;
        else if (k == K_BTAB || k == K_LEFT) g_tab = (g_tab + TAB_COUNT - 1) % TAB_COUNT;
        else if (k == K_UP || k == 'k') { if (g_sel[g_tab] > 0) g_sel[g_tab]--; }
        else if (k == K_DOWN || k == 'j') { if (g_sel[g_tab] + 1 < total) g_sel[g_tab]++; }
        else if (k == K_PGUP) { g_sel[g_tab] -= list_h; clamp_sel(); }
        else if (k == K_PGDN) { g_sel[g_tab] += list_h; clamp_sel(); }
        else if (k == K_HOME) g_sel[g_tab] = 0;
        else if (k == K_END) { g_sel[g_tab] = total > 0 ? total - 1 : 0; }
        else if (k == 'r') {
            load_all();
            copy_str(g_status, sizeof(g_status), "reloaded");
        } else if (k == 'c' || (g_tab == TAB_SETTINGS && k == 'e')) {
            open_config_module();
        } else if (k == 'u') {
            char *argv[] = { "nnt", "update", NULL };
            run_external(argv, NULL, 1);
        } else if (k == 'U') {
            char *argv[] = { "nnt", "upgrade", NULL };
            run_external(argv, NULL, 1);
        } else if (g_tab == TAB_PKGS) {
            if (k == '/') {
                start_prompt(PROMPT_SEARCH, g_search);
            } else if (k == 'a') {
                g_pkg_mode = (g_pkg_mode + 1) % 3;
                rebuild_filter();
                g_sel[TAB_PKGS] = 0;
                g_scroll[TAB_PKGS] = 0;
                clamp_sel();
            } else if (k == 'I') {
                start_prompt(PROMPT_INSTALL_TARGET, "");
            } else if (total > 0) {
                pkg_t *p = &g_pkgs[g_filt[g_sel[TAB_PKGS]]];
                if (k == K_ENTER || k == '+' || k == 'i') {
                    pkg_cmd(p, "+");
                } else if (k == '-' || k == 'd') {
                    if (p->installed) {
                        char *argv[] = { "nnt", p->name, "-", NULL };
                        run_external(argv, NULL, 1);
                    } else {
                        copy_str(g_status, sizeof(g_status), "package is not installed");
                    }
                } else if (k == '=') {
                    char *argv[] = { "nnt", p->name, "=", NULL };
                    run_external(argv, NULL, 1);
                } else if (k == 'b') {
                    pkg_cmd(p, "+build");
                }
            }
        } else if (g_tab == TAB_MIRRORS) {
            if (k == 'a' || k == '+' || k == 'i') {
                start_prompt(PROMPT_ADD_MIRROR, "https://");
            } else if (k == 'V') {
                char *argv[] = { "nnt", "=mirror", NULL };
                run_external(argv, NULL, 1);
            } else if (total > 0) {
                char *url = g_mirrors[g_sel[TAB_MIRRORS]];
                if (k == 'd' || k == '-') {
                    char *argv[] = { "nnt", url, "-mirror", NULL };
                    run_external(argv, NULL, 1);
                } else if (k == '=' || k == K_ENTER) {
                    char *argv[] = { "nnt", url, "=mirror", NULL };
                    run_external(argv, NULL, 1);
                }
            }
        } else if (g_tab == TAB_MODULES) {
            if (k == 'a' || k == '+' || k == 'i') {
                start_prompt(PROMPT_ADD_MODULE, "./");
            } else if (total > 0) {
                mod_t *m = &g_mods[g_sel[TAB_MODULES]];
                if (k == 'd' || k == '-') {
                    char *argv[] = { "nnt", m->name, "-modular", NULL };
                    run_external(argv, NULL, 1);
                } else if (k == '=') {
                    char *argv[] = { "nnt", m->name, "=modular", NULL };
                    run_external(argv, NULL, 1);
                } else if (k == K_ENTER) {
                    if (m->type == 'f') {
                        char mp[PATH_MAX];
                        if (join_path(mp, sizeof(mp), g_mod_dir, m->name) == 0 && access(mp, X_OK) == 0) {
                            int wait_ent = (strcmp(m->name, "config") == 0) ? 0 : 1;
                            char *argv[] = { mp, NULL };
                            run_external(argv, "run", wait_ent);
                        }
                    } else {
                        snprintf(g_status, sizeof(g_status), "module '%s' is type '%c' (not runnable)", m->name, m->type);
                    }
                }
            }
        } else if (g_tab == TAB_SETTINGS) {
            if (k == 'R') {
                char *argv[] = { "nnt", "reset", NULL };
                run_external(argv, NULL, 1);
            } else if (k == K_ENTER || k == ' ') {
                size_t idx = (size_t)g_sel[TAB_SETTINGS];
                if (idx < g_ncfg) {
                    open_config_module();
                } else {
                    size_t ai = idx - g_ncfg;
                    if (ai == 0) open_config_module();
                    else if (ai == 1) { char *argv[] = { "nnt", "update", NULL }; run_external(argv, NULL, 1); }
                    else if (ai == 2) { char *argv[] = { "nnt", "upgrade", NULL }; run_external(argv, NULL, 1); }
                    else if (ai == 3) { char *argv[] = { "nnt", "reset", NULL }; run_external(argv, NULL, 1); }
                }
            }
        }

        render();
    }

    disable_raw();
    free_pkgs();
    free_mirrors();
    free_mods();
    free_cfgs();
    free(g_filt);
    return 0;
}
