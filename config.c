#define _POSIX_C_SOURCE 200809L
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
#include <termios.h>
#include <unistd.h>

#define MAX_VAL_LEN  1024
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
    K_ESC,
    K_CTRL_C,
    K_CTRL_S,
    K_CTRL_U
};

enum {
    T_HEADER = 0,
    T_BOOL,
    T_CYCLE,
    T_TEXT
};

typedef struct {
    int type;
    const char *key;
    const char *label;
    const char *desc;
    const char *def_val;
    const char *presets[6];
    char val[MAX_VAL_LEN];
} cfg_item_t;

typedef struct {
    char *line;
} extra_line_t;

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} fbuf_t;

static cfg_item_t g_items[] = {
    { T_HEADER, "", "Core & Build (active in nnt)", "", "", { NULL }, "" },
    { T_CYCLE, "cc", "C compiler", "Compiler passed to modules via NNT_CC (Space cycles, Enter edits)", "cc", { "cc", "gcc", "clang", "tcc", NULL }, "" },
    { T_TEXT, "cflags", "CFLAGS", "Compiler flags passed via NNT_CFLAGS (e.g. -O2 -pipe -march=native)", "-O2", { NULL }, "" },
    { T_CYCLE, "jobs", "Parallel jobs", "Build parallelism passed via NNT_JOBS", "4", { "1", "2", "4", "8", "16", NULL }, "" },
    { T_BOOL, "verify", "Verify hashes", "Check FNV-1a hashes during package verification (=)", "1", { NULL }, "" },
    { T_BOOL, "hooks", "Run c-hooks", "Execute registered c-modules on install/remove events", "1", { NULL }, "" },
    { T_BOOL, "confirm", "Confirm prompt", "Ask [y/N] before install, remove, upgrade, and reset", "1", { NULL }, "" },
    { T_BOOL, "verbose", "Verbose output", "Print detailed progress and resolution lines", "1", { NULL }, "" },
    { T_HEADER, "", "make.conf & Module Defaults (saved in onnte.conf)", "", "", { NULL }, "" },
    { T_CYCLE, "cxx", "C++ compiler", "Stored in onnte.conf for custom build modules", "c++", { "c++", "g++", "clang++", NULL }, "" },
    { T_TEXT, "cxxflags", "CXXFLAGS", "Stored C++ flags for custom build modules", "-O2", { NULL }, "" },
    { T_TEXT, "ldflags", "LDFLAGS", "Stored linker flags for custom build modules", "", { NULL }, "" },
    { T_TEXT, "use", "USE flags", "Space-separated feature flags for source/ebuild modules", "", { NULL }, "" },
    { T_CYCLE, "apt_suite", "APT suite", "Target Debian suite (blank = module default)", "", { "", "trixie", "bookworm", "sid", NULL }, "" },
    { T_CYCLE, "apt_comp", "APT component", "Debian repository component (blank = module default)", "", { "", "main", "contrib", "non-free", NULL }, "" },
    { T_CYCLE, "apt_arch", "APT arch", "Debian architecture override (blank = auto-detect)", "", { "", "amd64", "arm64", "armhf", "i386", NULL }, "" }
};

static const int g_nitems = (int)(sizeof(g_items) / sizeof(g_items[0]));

static char g_home[PATH_MAX];
static char g_cfg_file[PATH_MAX];
static extra_line_t *g_extras = NULL;
static size_t g_nextras = 0;

static struct termios g_orig_termios;
static int g_raw_on = 0;
static volatile sig_atomic_t g_resize = 0;
static int g_rows = 24;
static int g_cols = 80;

static int g_sel = 1;
static int g_scroll = 0;
static int g_dirty = 0;
static int g_warn_quit = 0;
static int g_edit_mode = 0;
static char g_edit_buf[MAX_VAL_LEN];
static size_t g_edit_len = 0;
static char g_status[256];
static int g_status_err = 0;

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

static int mkdir_p(const char *path, mode_t mode) {
    char tmp[PATH_MAX];
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof(tmp)) return -1;
    memcpy(tmp, path, len + 1);
    if (len > 1 && tmp[len - 1] == '/') tmp[len - 1] = '\0';
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, mode) != 0 && errno != EEXIST) return -1;
            *p = '/';
        }
    }
    if (mkdir(tmp, mode) != 0 && errno != EEXIST) return -1;
    return 0;
}

static void fb_free(fbuf_t *fb) {
    free(fb->data);
    fb->data = NULL;
    fb->len = 0;
    fb->cap = 0;
}

static void fb_reserve(fbuf_t *fb, size_t add) {
    if (fb->len + add + 1 <= fb->cap) return;
    size_t ncap = fb->cap ? fb->cap * 2 : 4096;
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

static void fb_pad(fbuf_t *fb, const char *s, int width) {
    if (width <= 0) return;
    int col = 0;
    const unsigned char *p = (const unsigned char *)s;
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
    atexit(disable_raw);
    return 0;
}

static int read_byte_timeout(unsigned char *out) {
    ssize_t n = read(STDIN_FILENO, out, 1);
    if (n == 1) return 1;
    return 0;
}

static int read_key(void) {
    unsigned char c;
    ssize_t n = read(STDIN_FILENO, &c, 1);
    if (n <= 0) return K_NONE;
    if (c == 3) return K_CTRL_C;
    if (c == 19) return K_CTRL_S;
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

static void free_extras(void) {
    for (size_t i = 0; i < g_nextras; i++) free(g_extras[i].line);
    free(g_extras);
    g_extras = NULL;
    g_nextras = 0;
}

static void push_extra(const char *line) {
    extra_line_t *ne = realloc(g_extras, (g_nextras + 1) * sizeof(*ne));
    if (!ne) return;
    g_extras = ne;
    g_extras[g_nextras].line = strdup(line);
    if (g_extras[g_nextras].line) g_nextras++;
}

static void set_defaults(void) {
    for (int i = 0; i < g_nitems; i++) {
        if (g_items[i].type == T_HEADER) continue;
        copy_str(g_items[i].val, sizeof(g_items[i].val), g_items[i].def_val);
    }
}

static void load_config(void) {
    free_extras();
    set_defaults();
    FILE *fp = fopen(g_cfg_file, "r");
    if (!fp) {
        snprintf(g_status, sizeof(g_status), "new config (press s to save %s)", g_cfg_file);
        g_status_err = 0;
        g_dirty = 0;
        return;
    }
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0]) continue;
        if (line[0] == '#') {
            push_extra(line);
            continue;
        }
        char *eq = strchr(line, '=');
        if (!eq) {
            push_extra(line);
            continue;
        }
        *eq = '\0';
        const char *k = line;
        const char *v = eq + 1;
        int matched = 0;
        for (int i = 0; i < g_nitems; i++) {
            if (g_items[i].type != T_HEADER && strcmp(g_items[i].key, k) == 0) {
                copy_str(g_items[i].val, sizeof(g_items[i].val), v);
                matched = 1;
                break;
            }
        }
        if (!matched) {
            *eq = '=';
            push_extra(line);
        }
    }
    fclose(fp);
    g_dirty = 0;
    g_warn_quit = 0;
    snprintf(g_status, sizeof(g_status), "loaded %s", g_cfg_file);
    g_status_err = 0;
}

static void save_config(void) {
    if (mkdir_p(g_home, 0755) != 0 && errno != EEXIST) {
        snprintf(g_status, sizeof(g_status), "save failed: %s (run with sudo)", strerror(errno));
        g_status_err = 1;
        return;
    }
    char tmp[PATH_MAX];
    size_t cl = strlen(g_cfg_file);
    if (cl + 5 >= sizeof(tmp)) {
        copy_str(g_status, sizeof(g_status), "save failed: path too long");
        g_status_err = 1;
        return;
    }
    memcpy(tmp, g_cfg_file, cl);
    memcpy(tmp + cl, ".tmp", 5);

    FILE *fp = fopen(tmp, "w");
    if (!fp) {
        snprintf(g_status, sizeof(g_status), "save failed: %s (run with sudo)", strerror(errno));
        g_status_err = 1;
        return;
    }
    for (int i = 0; i < g_nitems; i++) {
        if (g_items[i].type == T_HEADER) continue;
        fprintf(fp, "%s=%s\n", g_items[i].key, g_items[i].val);
    }
    for (size_t i = 0; i < g_nextras; i++) {
        fprintf(fp, "%s\n", g_extras[i].line);
    }
    if (fclose(fp) != 0) {
        unlink(tmp);
        snprintf(g_status, sizeof(g_status), "save failed: %s", strerror(errno));
        g_status_err = 1;
        return;
    }
    if (rename(tmp, g_cfg_file) != 0) {
        unlink(tmp);
        snprintf(g_status, sizeof(g_status), "save failed: %s (run with sudo)", strerror(errno));
        g_status_err = 1;
        return;
    }
    g_dirty = 0;
    g_warn_quit = 0;
    snprintf(g_status, sizeof(g_status), "saved %s", g_cfg_file);
    g_status_err = 0;
}

static void move_sel(int dir) {
    int i = g_sel;
    for (int step = 0; step < g_nitems; step++) {
        i += dir;
        if (i < 0) i = 0;
        if (i >= g_nitems) i = g_nitems - 1;
        if (g_items[i].type != T_HEADER) {
            g_sel = i;
            break;
        }
        if (i == 0 || i == g_nitems - 1) break;
    }
}

static void cycle_item(cfg_item_t *it, int dir) {
    if (it->type == T_BOOL) {
        copy_str(it->val, sizeof(it->val), strcmp(it->val, "0") == 0 ? "1" : "0");
        g_dirty = 1;
        g_warn_quit = 0;
        return;
    }
    if (it->type != T_CYCLE) return;
    int n = 0;
    while (it->presets[n]) n++;
    if (n == 0) return;
    int cur = -1;
    for (int i = 0; i < n; i++) {
        if (strcmp(it->presets[i], it->val) == 0) {
            cur = i;
            break;
        }
    }
    int next = (cur < 0) ? 0 : (cur + dir + n) % n;
    copy_str(it->val, sizeof(it->val), it->presets[next]);
    g_dirty = 1;
    g_warn_quit = 0;
}

static void start_edit(cfg_item_t *it) {
    g_edit_mode = 1;
    copy_str(g_edit_buf, sizeof(g_edit_buf), it->val);
    g_edit_len = strlen(g_edit_buf);
    g_warn_quit = 0;
}

static void ensure_scroll(int list_h) {
    if (list_h < 1) list_h = 1;
    if (g_sel < g_scroll) g_scroll = g_sel;
    if (g_sel == 1 && g_scroll == 1) g_scroll = 0;
    if (g_sel >= g_scroll + list_h) g_scroll = g_sel - list_h + 1;
    if (g_scroll < 0) g_scroll = 0;
}

static void render(void) {
    get_term_size();
    fbuf_t fb = { 0 };
    fb_adds(&fb, "\033[H\033[?25l");

    if (g_rows < 10 || g_cols < 42) {
        fb_adds(&fb, "\033[2J\033[HTerminal too small");
        write_all(STDOUT_FILENO, fb.data, fb.len);
        fb_free(&fb);
        return;
    }

    int list_h = g_rows - 6;
    ensure_scroll(list_h);

    fb_adds(&fb, "\033[44;97;1m");
    char hdr[256];
    snprintf(hdr, sizeof(hdr), " onnte config  |  %s%s", g_cfg_file, g_dirty ? " [modified]" : "");
    fb_pad(&fb, hdr, g_cols);
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[2m");
    for (int i = 0; i < g_cols; i++) fb_adds(&fb, "-");
    fb_adds(&fb, "\033[0m\r\n");

    for (int r = 0; r < list_h; r++) {
        int idx = g_scroll + r;
        fb_adds(&fb, "\033[2K");
        if (idx < g_nitems) {
            cfg_item_t *it = &g_items[idx];
            if (it->type == T_HEADER) {
                fb_adds(&fb, "\033[1;33m");
                char hline[256];
                snprintf(hline, sizeof(hline), " --- %s ---", it->label);
                fb_pad(&fb, hline, g_cols);
                fb_adds(&fb, "\033[0m");
            } else {
                int selected = (idx == g_sel);
                if (selected) fb_adds(&fb, "\033[7;1m");
                char val_disp[MAX_VAL_LEN + 16];
                if (it->type == T_BOOL) {
                    copy_str(val_disp, sizeof(val_disp), strcmp(it->val, "0") == 0 ? "[ ]" : "[x]");
                } else if (it->val[0] == '\0') {
                    copy_str(val_disp, sizeof(val_disp), "(default)");
                } else if (it->type == T_CYCLE) {
                    snprintf(val_disp, sizeof(val_disp), "< %s >", it->val);
                } else {
                    copy_str(val_disp, sizeof(val_disp), it->val);
                }
                int key_w = 12;
                int lbl_w = 20;
                int val_w = g_cols - key_w - lbl_w - 6;
                if (val_w < 8) val_w = 8;
                fb_adds(&fb, selected ? " > " : "   ");
                fb_pad(&fb, it->key, key_w);
                fb_adds(&fb, " ");
                fb_pad(&fb, it->label, lbl_w);
                fb_adds(&fb, " ");
                fb_pad(&fb, val_disp, val_w);
                fb_adds(&fb, "\033[0m");
            }
        }
        fb_adds(&fb, "\r\n");
    }

    fb_adds(&fb, "\033[2K\033[2m");
    for (int i = 0; i < g_cols; i++) fb_adds(&fb, "-");
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[2K");
    if (g_edit_mode) {
        cfg_item_t *it = &g_items[g_sel];
        char prefix[96];
        snprintf(prefix, sizeof(prefix), " Edit %s: ", it->key);
        int plen = (int)strlen(prefix);
        int max_vis = g_cols - plen - 2;
        if (max_vis < 4) max_vis = 4;
        const char *shown = g_edit_buf;
        if ((int)g_edit_len > max_vis) shown = g_edit_buf + (g_edit_len - (size_t)max_vis);
        fb_adds(&fb, "\033[1;36m");
        fb_adds(&fb, prefix);
        fb_adds(&fb, "\033[0m");
        fb_adds(&fb, shown);
        fb_adds(&fb, "_");
    } else {
        fb_adds(&fb, "\033[36m");
        char dline[320];
        snprintf(dline, sizeof(dline), " %s", g_items[g_sel].desc);
        fb_pad(&fb, dline, g_cols);
        fb_adds(&fb, "\033[0m");
    }
    fb_adds(&fb, "\r\n");

    fb_adds(&fb, "\033[2K");
    if (g_status_err) fb_adds(&fb, "\033[1;31m");
    else fb_adds(&fb, "\033[1;32m");
    char sline[320];
    snprintf(sline, sizeof(sline), " %s", g_status);
    fb_pad(&fb, sline, g_cols);
    fb_adds(&fb, "\033[0m\r\n");

    fb_adds(&fb, "\033[40;37m");
    const char *help = g_edit_mode
        ? " Enter: apply  |  Esc: cancel  |  Ctrl-U: clear"
        : " Up/Down: move | Space/Left/Right: toggle/cycle | Enter: edit | s: save | r: reload | d: defaults | q: quit";
    fb_pad(&fb, help, g_cols);
    fb_adds(&fb, "\033[0m");

    if (fb.data) write_all(STDOUT_FILENO, fb.data, fb.len);
    fb_free(&fb);
}

int main(void) {
    const char *action = getenv("NNT_ACTION");
    if (action && strcmp(action, "info") == 0) {
        puts("f");
        puts("name=config");
        puts("ext=-");
        puts("ver=1.0");
        puts("desc=Interactive TUI config editor (make.conf style)");
        return 0;
    }

    const char *home = getenv("NNT_HOME");
    copy_str(g_home, sizeof(g_home), (home && home[0]) ? home : "/var/lib/onnte");
    if (join_path(g_cfg_file, sizeof(g_cfg_file), g_home, "onnte.conf") != 0) {
        fputs("config: path too long\n", stderr);
        return 1;
    }

    load_config();
    if (enable_raw() != 0) {
        fputs("config: interactive TTY required\n", stderr);
        free_extras();
        return 1;
    }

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

        if (g_edit_mode) {
            if (k == K_ESC || k == K_CTRL_C) {
                g_edit_mode = 0;
                copy_str(g_status, sizeof(g_status), "edit cancelled");
                g_status_err = 0;
            } else if (k == K_ENTER) {
                g_edit_mode = 0;
                copy_str(g_items[g_sel].val, sizeof(g_items[g_sel].val), g_edit_buf);
                g_dirty = 1;
                snprintf(g_status, sizeof(g_status), "updated %s (press s to save)", g_items[g_sel].key);
                g_status_err = 0;
            } else if (k == K_BACKSPACE) {
                if (g_edit_len > 0) g_edit_buf[--g_edit_len] = '\0';
            } else if (k == K_CTRL_U) {
                g_edit_len = 0;
                g_edit_buf[0] = '\0';
            } else if (k >= 32 && k < 127 && g_edit_len + 1 < sizeof(g_edit_buf)) {
                g_edit_buf[g_edit_len++] = (char)k;
                g_edit_buf[g_edit_len] = '\0';
            }
            render();
            continue;
        }

        if (k != 'q' && k != K_ESC) g_warn_quit = 0;

        if (k == K_UP || k == 'k') {
            move_sel(-1);
        } else if (k == K_DOWN || k == 'j') {
            move_sel(1);
        } else if (k == K_HOME) {
            g_sel = 1;
            if (g_items[g_sel].type == T_HEADER) move_sel(1);
        } else if (k == K_END) {
            g_sel = g_nitems - 1;
            if (g_items[g_sel].type == T_HEADER) move_sel(-1);
        } else if (k == ' ' || k == K_RIGHT || k == 'l') {
            cfg_item_t *it = &g_items[g_sel];
            if (it->type == T_BOOL || it->type == T_CYCLE) {
                cycle_item(it, 1);
                snprintf(g_status, sizeof(g_status), "%s=%s (press s to save)", it->key, it->val);
                g_status_err = 0;
            } else if (k == ' ') {
                start_edit(it);
            }
        } else if (k == K_LEFT || k == 'h') {
            cfg_item_t *it = &g_items[g_sel];
            if (it->type == T_BOOL || it->type == T_CYCLE) {
                cycle_item(it, -1);
                snprintf(g_status, sizeof(g_status), "%s=%s (press s to save)", it->key, it->val);
                g_status_err = 0;
            }
        } else if (k == K_ENTER) {
            cfg_item_t *it = &g_items[g_sel];
            if (it->type == T_BOOL) {
                cycle_item(it, 1);
                snprintf(g_status, sizeof(g_status), "%s=%s (press s to save)", it->key, it->val);
                g_status_err = 0;
            } else {
                start_edit(it);
            }
        } else if (k == 's' || k == K_CTRL_S) {
            save_config();
        } else if (k == 'r') {
            load_config();
        } else if (k == 'd') {
            set_defaults();
            g_dirty = 1;
            g_warn_quit = 0;
            copy_str(g_status, sizeof(g_status), "defaults loaded (press s to save)");
            g_status_err = 0;
        } else if (k == 'q' || k == K_ESC || k == K_CTRL_C) {
            if (g_dirty && !g_warn_quit && k != K_CTRL_C) {
                g_warn_quit = 1;
                copy_str(g_status, sizeof(g_status), "unsaved changes! press s to save or q again to discard");
                g_status_err = 1;
            } else {
                break;
            }
        }
        render();
    }

    disable_raw();
    free_extras();
    return 0;
}
