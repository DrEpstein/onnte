#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/file.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#define LINE_MAX_LEN 2048
#define MAX_EXT_LEN  64
#define MAX_NAME_LEN 128
#define MAX_VER_LEN  128
#define MAX_DESC_LEN 256
#define MAX_VAL_LEN  256

typedef struct {
    char name[MAX_NAME_LEN];
    char ver[MAX_VER_LEN];
    char status[32];
    char mod_path[PATH_MAX];
    long long size;
} plan_item_t;

static char g_cur_resolve_mod[PATH_MAX];

typedef struct {
    plan_item_t *items;
    size_t len;
    size_t cap;
} plan_list_t;

typedef void (*line_cb_t)(const char *line, void *ctx);

static char g_home[PATH_MAX];
static char g_root[PATH_MAX];
static char g_mod_dir[PATH_MAX];
static char g_data_dir[PATH_MAX];
static char g_man_dir[PATH_MAX];
static char g_cache_dir[PATH_MAX];
static char g_cfg_file[PATH_MAX];
static char g_mod_db[PATH_MAX];
static char g_mir_db[PATH_MAX];
static char g_pkg_db[PATH_MAX];

static char g_cfg_cc[MAX_VAL_LEN];
static char g_cfg_cflags[MAX_VAL_LEN];
static char g_cfg_jobs[32];
static int g_cfg_verify = 1;
static int g_cfg_hooks = 1;
static int g_cfg_confirm = 1;
static int g_cfg_verbose = 1;
static int g_auto_yes = 0;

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

static int join_path_ext(char *dst, size_t dst_sz, const char *a, const char *b, const char *ext) {
    size_t la = strlen(a);
    size_t lb = strlen(b);
    size_t le = strlen(ext);
    int need_slash = (la > 0 && a[la - 1] != '/');
    if (la + (size_t)need_slash + lb + le >= dst_sz) return -1;
    memcpy(dst, a, la);
    size_t pos = la;
    if (need_slash) dst[pos++] = '/';
    memcpy(dst + pos, b, lb);
    pos += lb;
    memcpy(dst + pos, ext, le + 1);
    return 0;
}

static void trim_nl(char *s) {
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == '\n' || s[n - 1] == '\r')) s[--n] = '\0';
}

static const char *base_name(const char *path) {
    const char *s = strrchr(path, '/');
    return s ? s + 1 : path;
}

static int is_op(char c) {
    return c == '+' || c == '-' || c == ':' || c == '?' || c == '=';
}

static int ends_with(const char *s, const char *suffix) {
    size_t sl = strlen(s);
    size_t xl = strlen(suffix);
    if (xl == 0 || xl > sl) return 0;
    return strcmp(s + sl - xl, suffix) == 0;
}

static int is_regular_file(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

static int is_real_root(void) {
    const char *p = g_root;
    if (!p[0]) return 1;
    while (*p) {
        if (*p != '/') return 0;
        p++;
    }
    return 1;
}

static double now_sec(void) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (double)tv.tv_sec + (double)tv.tv_usec / 1000000.0;
}

static void fmt_size(long long bytes, char *out, size_t out_sz) {
    if (bytes <= 0) copy_str(out, out_sz, "?");
    else if (bytes < 1024) snprintf(out, out_sz, "%lld B", bytes);
    else if (bytes < 1024 * 1024) snprintf(out, out_sz, "%.1f KB", (double)bytes / 1024.0);
    else snprintf(out, out_sz, "%.2f MB", (double)bytes / (1024.0 * 1024.0));
}

static void plan_free(plan_list_t *pl) {
    free(pl->items);
    pl->items = NULL;
    pl->len = 0;
    pl->cap = 0;
}

static int plan_push(plan_list_t *pl, const plan_item_t *it) {
    for (size_t i = 0; i < pl->len; i++) {
        if (strcmp(pl->items[i].name, it->name) == 0) {
            if (strcmp(pl->items[i].status, "install") != 0 &&
                strcmp(pl->items[i].status, "upgrade") != 0 &&
                (strcmp(it->status, "install") == 0 || strcmp(it->status, "upgrade") == 0)) {
                pl->items[i] = *it;
            }
            return 0;
        }
    }
    if (pl->len == pl->cap) {
        size_t ncap = pl->cap ? pl->cap * 2 : 16;
        plan_item_t *ni = realloc(pl->items, ncap * sizeof(*ni));
        if (!ni) return -1;
        pl->items = ni;
        pl->cap = ncap;
    }
    pl->items[pl->len++] = *it;
    return 0;
}

static void parse_plan_line(const char *line, void *ctx) {
    plan_list_t *pl = (plan_list_t *)ctx;
    if (strncmp(line, "PLAN|", 5) != 0) {
        if (g_cfg_verbose && strncmp(line, "INFO ", 5) == 0) printf("  %s\n", line + 5);
        return;
    }
    char buf[LINE_MAX_LEN];
    copy_str(buf, sizeof(buf), line + 5);
    char *f1 = buf;
    char *f2 = strchr(f1, '|');
    if (!f2) return;
    *f2++ = '\0';
    char *f3 = strchr(f2, '|');
    if (!f3) return;
    *f3++ = '\0';
    char *f4 = strchr(f3, '|');
    if (!f4) return;
    *f4++ = '\0';

    plan_item_t it;
    memset(&it, 0, sizeof(it));
    copy_str(it.name, sizeof(it.name), f1);
    copy_str(it.ver, sizeof(it.ver), f2);
    it.size = strtoll(f3, NULL, 10);
    copy_str(it.status, sizeof(it.status), f4);
    copy_str(it.mod_path, sizeof(it.mod_path), g_cur_resolve_mod);
    plan_push(pl, &it);
}

static void init_paths(void) {
    const char *home = getenv("NNT_HOME");
    const char *root = getenv("NNT_ROOT");
    copy_str(g_home, sizeof(g_home), (home && home[0]) ? home : "/var/lib/onnte");
    copy_str(g_root, sizeof(g_root), (root && root[0]) ? root : "/");
    join_path(g_mod_dir, sizeof(g_mod_dir), g_home, "modules");
    join_path(g_data_dir, sizeof(g_data_dir), g_home, "data");
    join_path(g_man_dir, sizeof(g_man_dir), g_home, "manifests");
    join_path(g_cache_dir, sizeof(g_cache_dir), g_home, "cache");
    join_path(g_cfg_file, sizeof(g_cfg_file), g_home, "onnte.conf");
    join_path(g_mod_db, sizeof(g_mod_db), g_home, "modules.db");
    join_path(g_mir_db, sizeof(g_mir_db), g_home, "mirrors.db");
    join_path(g_pkg_db, sizeof(g_pkg_db), g_home, "packages.db");
}

static int require_root(int need_root_fs) {
    if (geteuid() == 0) return 0;
    if (need_root_fs && is_real_root()) {
        fputs("nnt: root required (run with sudo or set NNT_ROOT)\n", stderr);
        return 1;
    }
    if (strcmp(g_home, "/var/lib/onnte") == 0) {
        fputs("nnt: root required (run with sudo or set NNT_HOME)\n", stderr);
        return 1;
    }
    return 0;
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

static void save_config(void) {
    FILE *fp = fopen(g_cfg_file, "w");
    if (!fp) return;
    fprintf(fp, "cc=%s\n", g_cfg_cc);
    fprintf(fp, "cflags=%s\n", g_cfg_cflags);
    fprintf(fp, "jobs=%s\n", g_cfg_jobs);
    fprintf(fp, "verify=%d\n", g_cfg_verify);
    fprintf(fp, "hooks=%d\n", g_cfg_hooks);
    fprintf(fp, "confirm=%d\n", g_cfg_confirm);
    fprintf(fp, "verbose=%d\n", g_cfg_verbose);
    fclose(fp);
}

static void load_config(void) {
    copy_str(g_cfg_cc, sizeof(g_cfg_cc), "cc");
    copy_str(g_cfg_cflags, sizeof(g_cfg_cflags), "-O2");
    copy_str(g_cfg_jobs, sizeof(g_cfg_jobs), "4");
    g_cfg_verify = 1;
    g_cfg_hooks = 1;
    g_cfg_confirm = 1;
    g_cfg_verbose = 1;

    FILE *fp = fopen(g_cfg_file, "r");
    if (!fp) {
        save_config();
        return;
    }
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        if (strncmp(line, "cc=", 3) == 0) copy_str(g_cfg_cc, sizeof(g_cfg_cc), line + 3);
        else if (strncmp(line, "cflags=", 7) == 0) copy_str(g_cfg_cflags, sizeof(g_cfg_cflags), line + 7);
        else if (strncmp(line, "jobs=", 5) == 0) copy_str(g_cfg_jobs, sizeof(g_cfg_jobs), line + 5);
        else if (strncmp(line, "verify=", 7) == 0) g_cfg_verify = atoi(line + 7) ? 1 : 0;
        else if (strncmp(line, "hooks=", 6) == 0) g_cfg_hooks = atoi(line + 6) ? 1 : 0;
        else if (strncmp(line, "confirm=", 8) == 0) g_cfg_confirm = atoi(line + 8) ? 1 : 0;
        else if (strncmp(line, "verbose=", 8) == 0) g_cfg_verbose = atoi(line + 8) ? 1 : 0;
    }
    fclose(fp);
}

static int ensure_dirs(void) {
    return mkdir_p(g_home, 0755) ||
           mkdir_p(g_mod_dir, 0755) ||
           mkdir_p(g_data_dir, 0755) ||
           mkdir_p(g_man_dir, 0755) ||
           mkdir_p(g_cache_dir, 0755);
}

static int confirm_prompt(const char *msg) {
    if (g_auto_yes || !g_cfg_confirm) {
        if (g_cfg_verbose) puts("[auto-yes] proceeding");
        return 1;
    }
    if (!isatty(STDIN_FILENO)) {
        fputs("nnt: non-interactive stdin, pass -y to confirm\n", stderr);
        return 0;
    }
    printf("%s [y/N]: ", msg);
    fflush(stdout);
    char buf[64];
    if (!fgets(buf, sizeof(buf), stdin)) return 0;
    trim_nl(buf);
    return (buf[0] == 'y' || buf[0] == 'Y');
}

static int file_hash(const char *path, char *out, size_t out_sz) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    uint64_t h = 14695981039346656037ULL;
    unsigned char buf[8192];
    ssize_t n;
    while ((n = read(fd, buf, sizeof(buf))) > 0) {
        for (ssize_t i = 0; i < n; i++) {
            h ^= (uint64_t)buf[i];
            h *= 1099511628211ULL;
        }
    }
    close(fd);
    if (n < 0) return -1;
    snprintf(out, out_sz, "%016llx", (unsigned long long)h);
    return 0;
}

static int copy_file(const char *src, const char *dst, mode_t mode) {
    char tmp[PATH_MAX];
    if (snprintf(tmp, sizeof(tmp), "%s.nntXXXXXX", dst) >= (int)sizeof(tmp)) return -1;
    int in = open(src, O_RDONLY);
    if (in < 0) return -1;
    int out = mkstemp(tmp);
    if (out < 0) {
        close(in);
        return -1;
    }
    char buf[8192];
    ssize_t n;
    int bad = 0;
    while (!bad && (n = read(in, buf, sizeof(buf))) != 0) {
        if (n < 0) {
            if (errno != EINTR) bad = 1;
            continue;
        }
        for (ssize_t off = 0; off < n; ) {
            ssize_t w = write(out, buf + off, (size_t)(n - off));
            if (w < 0 && errno == EINTR) continue;
            if (w <= 0) {
                bad = 1;
                break;
            }
            off += w;
        }
    }
    close(in);
    if (fchmod(out, mode & 07777) != 0 || fsync(out) != 0) bad = 1;
    if (close(out) != 0) bad = 1;
    if (!bad && rename(tmp, dst) != 0) bad = 1;
    if (bad) unlink(tmp);
    return bad ? -1 : 0;
}

static int rm_rf(const char *path) {
    struct stat st;
    if (lstat(path, &st) != 0) return errno == ENOENT ? 0 : -1;
    if (S_ISDIR(st.st_mode)) {
        DIR *d = opendir(path);
        if (!d) return -1;
        struct dirent *ent;
        char child[PATH_MAX];
        while ((ent = readdir(d)) != NULL) {
            if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
            if (join_path(child, sizeof(child), path, ent->d_name) != 0) {
                closedir(d);
                return -1;
            }
            if (rm_rf(child) != 0) {
                closedir(d);
                return -1;
            }
        }
        closedir(d);
        return rmdir(path);
    }
    return unlink(path);
}

static void prune_empty_parents(const char *full_path) {
    char p[PATH_MAX];
    copy_str(p, sizeof(p), full_path);
    size_t rlen = strlen(g_root);
    while (1) {
        char *slash = strrchr(p, '/');
        if (!slash || slash == p) break;
        *slash = '\0';
        if (strlen(p) <= rlen) break;
        if (rmdir(p) != 0) break;
    }
}

static void maybe_run_ldconfig(int saw_so) {
    if (!saw_so || !is_real_root() || geteuid() != 0) return;
    pid_t pid = fork();
    if (pid < 0) return;
    if (pid == 0) {
        execlp("ldconfig", "ldconfig", (char *)NULL);
        execl("/sbin/ldconfig", "/sbin/ldconfig", (char *)NULL);
        execl("/usr/sbin/ldconfig", "/usr/sbin/ldconfig", (char *)NULL);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) >= 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0) {
        if (g_cfg_verbose) puts("[ldconfig] shared library cache updated");
    }
}

static int db_list(const char *path, const char *query) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    char line[LINE_MAX_LEN];
    int found = 0;
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0]) continue;
        if (!query || strstr(line, query)) {
            puts(line);
            found++;
        }
    }
    fclose(fp);
    return found;
}

static int db_remove_prefix(const char *path, const char *key, char sep) {
    FILE *in = fopen(path, "r");
    if (!in) return 0;
    char tmp_path[PATH_MAX];
    if (join_path_ext(tmp_path, sizeof(tmp_path), path, "", ".tmp") != 0) {
        fclose(in);
        return -1;
    }
    size_t pl = strlen(path);
    if (pl + 5 >= sizeof(tmp_path)) {
        fclose(in);
        return -1;
    }
    memcpy(tmp_path, path, pl);
    memcpy(tmp_path + pl, ".tmp", 5);
    FILE *out = fopen(tmp_path, "w");
    if (!out) {
        fclose(in);
        return -1;
    }
    char line[LINE_MAX_LEN];
    size_t klen = strlen(key);
    int removed = 0;
    while (fgets(line, sizeof(line), in)) {
        int match = 0;
        if (sep == '\0') {
            char copy[LINE_MAX_LEN];
            copy_str(copy, sizeof(copy), line);
            trim_nl(copy);
            match = (strcmp(copy, key) == 0);
        } else {
            match = (strncmp(line, key, klen) == 0 && line[klen] == sep);
        }
        if (match) removed++;
        else fputs(line, out);
    }
    fclose(in);
    fclose(out);
    if (rename(tmp_path, path) != 0) return -1;
    return removed;
}

static void setup_module_env(const char *action,
                             const char *target,
                             const char *targets_nl,
                             const char *stage,
                             const char *event) {
    setenv("NNT_ACTION", action ? action : "", 1);
    setenv("NNT_TARGET", target ? target : "", 1);
    setenv("NNT_TARGETS", targets_nl ? targets_nl : "", 1);
    setenv("NNT_STAGE", stage ? stage : "", 1);
    setenv("NNT_EVENT", event ? event : "", 1);
    setenv("NNT_ROOT", g_root, 1);
    setenv("NNT_HOME", g_home, 1);
    setenv("NNT_DATA", g_data_dir, 1);
    setenv("NNT_CACHE", g_cache_dir, 1);
    setenv("NNT_MIRRORS", g_mir_db, 1);
    setenv("NNT_PACKAGES", g_pkg_db, 1);
    setenv("NNT_VERBOSE", g_cfg_verbose ? "1" : "0", 1);
    setenv("NNT_PROGRESS", "1", 1);
    setenv("NNT_CC", g_cfg_cc, 1);
    setenv("NNT_CFLAGS", g_cfg_cflags, 1);
    setenv("NNT_JOBS", g_cfg_jobs, 1);
}

static int run_module(const char *mod_path,
                      const char *action,
                      const char *target,
                      const char *stage,
                      const char *event,
                      char *out_type,
                      char *out_name,
                      char *out_ext,
                      char *out_ver,
                      char *out_desc,
                      int passthrough) {
    int pfd[2] = {-1, -1};
    if (!passthrough && pipe(pfd) != 0) return -1;

    pid_t pid = fork();
    if (pid < 0) {
        if (!passthrough) {
            close(pfd[0]);
            close(pfd[1]);
        }
        return -1;
    }

    if (pid == 0) {
        if (!passthrough) {
            close(pfd[0]);
            if (dup2(pfd[1], STDOUT_FILENO) < 0) _exit(126);
            close(pfd[1]);
        }
        setup_module_env(action, target, "", stage, event);
        execl(mod_path, mod_path, (char *)NULL);
        _exit(127);
    }

    if (!passthrough) {
        close(pfd[1]);
        FILE *fp = fdopen(pfd[0], "r");
        if (!fp) {
            close(pfd[0]);
            waitpid(pid, NULL, 0);
            return -1;
        }
        char line[LINE_MAX_LEN];
        int first = 1;
        while (fgets(line, sizeof(line), fp)) {
            trim_nl(line);
            if (first) {
                if (out_type) *out_type = line[0];
                first = 0;
                continue;
            }
            if (out_name && strncmp(line, "name=", 5) == 0) copy_str(out_name, MAX_NAME_LEN, line + 5);
            else if (out_ext && strncmp(line, "ext=", 4) == 0) copy_str(out_ext, MAX_EXT_LEN, line + 4);
            else if (out_ver && strncmp(line, "ver=", 4) == 0) copy_str(out_ver, MAX_VER_LEN, line + 4);
            else if (out_desc && strncmp(line, "desc=", 5) == 0) copy_str(out_desc, MAX_DESC_LEN, line + 5);
        }
        fclose(fp);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return -1;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

static void draw_progress(int is_tty, int frame, int pct, int idx, int total, const char *label) {
    if (!is_tty) return;
    static const char *stars[4] = {
        "\033[1;33m✦\033[0m",
        "\033[0;33m✧\033[0m",
        "\033[1;37m★\033[0m",
        "\033[2;33m·\033[0m"
    };
    char short_lbl[56];
    copy_str(short_lbl, sizeof(short_lbl), label);
    int overall = pct;
    if (overall < 0) overall = 0;
    if (overall > 100) overall = 100;
    if (total > 1) {
        overall = ((idx - 1) * 100 + overall) / total;
        fprintf(stderr, "\r\033[K%s %3d%% [%d/%d] %s", stars[frame & 3], overall, idx, total, short_lbl);
    } else {
        fprintf(stderr, "\r\033[K%s %3d%% %s", stars[frame & 3], overall, short_lbl);
    }
    fflush(stderr);
}

static void clear_progress(int is_tty) {
    if (!is_tty) return;
    fputs("\r\033[K", stderr);
    fflush(stderr);
}

static void handle_progress_out_line(const char *line,
                                     int is_tty,
                                     int *cur_pct,
                                     char *cur_label,
                                     size_t cur_label_sz,
                                     char *out_ver,
                                     size_t out_ver_sz,
                                     line_cb_t on_line,
                                     void *ctx) {
    if (strncmp(line, "PROG ", 5) == 0) {
        char *end = NULL;
        long p = strtol(line + 5, &end, 10);
        if (p >= 0 && p <= 100) *cur_pct = (int)p;
        while (end && *end == ' ') end++;
        if (end && *end) copy_str(cur_label, cur_label_sz, end);
        return;
    }
    if (strncmp(line, "META ver=", 9) == 0) {
        if (out_ver && out_ver_sz > 0) copy_str(out_ver, out_ver_sz, line + 9);
        return;
    }
    if (on_line) {
        clear_progress(is_tty);
        on_line(line, ctx);
        return;
    }
    if (strncmp(line, "INFO ", 5) == 0) {
        clear_progress(is_tty);
        printf("[info] %s\n", line + 5);
        fflush(stdout);
    } else if (g_cfg_verbose && line[0]) {
        clear_progress(is_tty);
        puts(line);
        fflush(stdout);
    }
}

static int run_module_progress(const char *mod_path,
                               const char *action,
                               const char *target,
                               const char *targets_nl,
                               const char *stage,
                               const char *event,
                               int idx,
                               int total,
                               const char *label_default,
                               char *out_ver,
                               size_t out_ver_sz,
                               line_cb_t on_line,
                               void *ctx) {
    int out_p[2], err_p[2];
    if (pipe(out_p) != 0) return -1;
    if (pipe(err_p) != 0) {
        close(out_p[0]);
        close(out_p[1]);
        return -1;
    }

    pid_t pid = fork();
    if (pid < 0) {
        close(out_p[0]);
        close(out_p[1]);
        close(err_p[0]);
        close(err_p[1]);
        return -1;
    }
    if (pid == 0) {
        close(out_p[0]);
        close(err_p[0]);
        if (dup2(out_p[1], STDOUT_FILENO) < 0) _exit(126);
        if (dup2(err_p[1], STDERR_FILENO) < 0) _exit(126);
        close(out_p[1]);
        close(err_p[1]);
        setup_module_env(action, target, targets_nl, stage, event);
        execl(mod_path, mod_path, (char *)NULL);
        _exit(127);
    }
    close(out_p[1]);
    close(err_p[1]);

    int is_tty = isatty(STDERR_FILENO);
    int cur_pct = 0;
    int frame = 0;
    char cur_label[128];
    copy_str(cur_label, sizeof(cur_label), label_default ? label_default : action);

    double t0 = now_sec();
    char obuf[LINE_MAX_LEN], ebuf[LINE_MAX_LEN];
    size_t olen = 0, elen = 0;
    int ofd = out_p[0], efd = err_p[0];

    draw_progress(is_tty, frame++, cur_pct, idx, total, cur_label);

    while (ofd >= 0 || efd >= 0) {
        fd_set rfds;
        FD_ZERO(&rfds);
        int maxfd = -1;
        if (ofd >= 0) {
            FD_SET(ofd, &rfds);
            if (ofd > maxfd) maxfd = ofd;
        }
        if (efd >= 0) {
            FD_SET(efd, &rfds);
            if (efd > maxfd) maxfd = efd;
        }
        struct timeval tv = {0, 90000};
        int ready = select(maxfd + 1, &rfds, NULL, NULL, &tv);
        if (ready < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (ready == 0) {
            draw_progress(is_tty, frame++, cur_pct, idx, total, cur_label);
            continue;
        }
        if (ofd >= 0 && FD_ISSET(ofd, &rfds)) {
            char tmp[512];
            ssize_t n = read(ofd, tmp, sizeof(tmp));
            if (n <= 0) {
                close(ofd);
                ofd = -1;
            } else {
                for (ssize_t i = 0; i < n; i++) {
                    if (tmp[i] == '\n') {
                        obuf[olen] = '\0';
                        trim_nl(obuf);
                        handle_progress_out_line(obuf, is_tty, &cur_pct,
                                                 cur_label, sizeof(cur_label),
                                                 out_ver, out_ver_sz, on_line, ctx);
                        olen = 0;
                    } else if (olen + 1 < sizeof(obuf)) {
                        obuf[olen++] = tmp[i];
                    }
                }
            }
        }
        if (efd >= 0 && FD_ISSET(efd, &rfds)) {
            char tmp[512];
            ssize_t n = read(efd, tmp, sizeof(tmp));
            if (n <= 0) {
                close(efd);
                efd = -1;
            } else {
                for (ssize_t i = 0; i < n; i++) {
                    if (tmp[i] == '\n') {
                        ebuf[elen] = '\0';
                        trim_nl(ebuf);
                        if (ebuf[0]) {
                            clear_progress(is_tty);
                            fprintf(stderr, "%s\n", ebuf);
                        }
                        elen = 0;
                    } else if (elen + 1 < sizeof(ebuf)) {
                        ebuf[elen++] = tmp[i];
                    }
                }
            }
        }
        draw_progress(is_tty, frame++, cur_pct, idx, total, cur_label);
    }

    if (olen > 0) {
        obuf[olen] = '\0';
        trim_nl(obuf);
        handle_progress_out_line(obuf, is_tty, &cur_pct,
                                 cur_label, sizeof(cur_label),
                                 out_ver, out_ver_sz, on_line, ctx);
    }
    if (elen > 0) {
        ebuf[elen] = '\0';
        trim_nl(ebuf);
        if (ebuf[0]) {
            clear_progress(is_tty);
            fprintf(stderr, "%s\n", ebuf);
        }
    }

    int status = 0;
    int rc = -1;
    if (waitpid(pid, &status, 0) >= 0) {
        rc = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    }

    double elapsed = now_sec() - t0;
    if (is_tty) {
        clear_progress(is_tty);
        if (rc == 0) {
            int done_pct = (total > 1) ? (idx * 100) / total : 100;
            if (total > 1) {
                fprintf(stderr, "\033[1;32m★\033[0m %3d%% [%d/%d] %s (%.1fs)\n",
                        done_pct, idx, total, label_default ? label_default : action, elapsed);
            } else {
                fprintf(stderr, "\033[1;32m★\033[0m 100%% %s (%.1fs)\n",
                        label_default ? label_default : action, elapsed);
            }
        } else if (rc != 2) {
            fprintf(stderr, "\033[1;31m✦\033[0m fail %s (exit %d, %.1fs)\n",
                    label_default ? label_default : action, rc, elapsed);
        }
    }
    return rc;
}

static void run_c_hooks(const char *event, const char *target) {
    if (!g_cfg_hooks) return;
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8];
        if (sscanf(line, "%127[^|]|%7[^|]", name, type) == 2 && type[0] == 'c') {
            char p[PATH_MAX];
            if (join_path(p, sizeof(p), g_mod_dir, name) == 0) {
                run_module(p, "hook", target, "", event, NULL, NULL, NULL, NULL, NULL, 1);
            }
        }
    }
    fclose(fp);
}

static int find_module_by_ext(const char *pkg_path, char *out_mod_path) {
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return 0;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8], ext[MAX_EXT_LEN];
        if (sscanf(line, "%127[^|]|%7[^|]|%63[^|]", name, type, ext) == 3) {
            if (type[0] == 'p' && strcmp(ext, "-") != 0 && ends_with(pkg_path, ext)) {
                if (join_path(out_mod_path, PATH_MAX, g_mod_dir, name) == 0) {
                    fclose(fp);
                    return 1;
                }
            }
        }
    }
    fclose(fp);
    return 0;
}

static int find_default_p_module(char *out_mod_path) {
    if (join_path(out_mod_path, PATH_MAX, g_mod_dir, "apt") == 0 && access(out_mod_path, X_OK) == 0) {
        return 1;
    }
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return 0;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8];
        if (sscanf(line, "%127[^|]|%7[^|]", name, type) == 2 && type[0] == 'p') {
            if (join_path(out_mod_path, PATH_MAX, g_mod_dir, name) == 0 && access(out_mod_path, X_OK) == 0) {
                fclose(fp);
                return 1;
            }
        }
    }
    fclose(fp);
    return 0;
}

static int split_mod_prefix(const char *target, char *out_mod, char *out_pkg) {
    const char *colon = strchr(target, ':');
    if (!colon || colon == target || !colon[1]) return 0;
    if (memchr(target, '/', (size_t)(colon - target))) return 0;
    size_t mlen = (size_t)(colon - target);
    if (mlen >= MAX_NAME_LEN) return 0;
    memcpy(out_mod, target, mlen);
    out_mod[mlen] = '\0';
    copy_str(out_pkg, MAX_NAME_LEN, colon + 1);
    return 1;
}

static int collect_p_modules(char mods[][PATH_MAX], int max_mods) {
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return 0;
    int n = 0;
    char oep_path[PATH_MAX] = {0};
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp) && n < max_mods) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8];
        if (sscanf(line, "%127[^|]|%7[^|]", name, type) != 2 || type[0] != 'p') continue;
        char p[PATH_MAX];
        if (join_path(p, sizeof(p), g_mod_dir, name) != 0 || access(p, X_OK) != 0) continue;
        if (strcmp(name, "oep") == 0) copy_str(oep_path, sizeof(oep_path), p);
        else copy_str(mods[n++], PATH_MAX, p);
    }
    fclose(fp);
    if (oep_path[0] && n < max_mods) {
        for (int i = n; i > 0; i--) copy_str(mods[i], PATH_MAX, mods[i - 1]);
        copy_str(mods[0], PATH_MAX, oep_path);
        n++;
    }
    return n;
}

static int find_f_module(const char *cmd, char *out_mod_path) {
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) return 0;
    char line[LINE_MAX_LEN];
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8];
        if (sscanf(line, "%127[^|]|%7[^|]", name, type) == 2) {
            if (type[0] == 'f' && strcmp(name, cmd) == 0) {
                if (join_path(out_mod_path, PATH_MAX, g_mod_dir, name) == 0) {
                    fclose(fp);
                    return 1;
                }
            }
        }
    }
    fclose(fp);
    return 0;
}

static int replace_link(const char *to, const char *dst) {
    char tmp[PATH_MAX];
    if (snprintf(tmp, sizeof(tmp), "%s.nnt-link", dst) >= (int)sizeof(tmp)) return -1;
    unlink(tmp);
    if (symlink(to, tmp) != 0) return -1;
    if (rename(tmp, dst) != 0) {
        unlink(tmp);
        return -1;
    }
    return 0;
}

static int manifest_path(char *out, const char *pname, const char *suffix) {
    char safe[PATH_MAX];
    if (!pname[0] || pname[0] == '.' || strlen(pname) >= sizeof(safe)) return -1;
    strcpy(safe, pname);
    for (char *p = safe; *p; p++) if (*p == '/') *p = '%';
    return join_path_ext(out, PATH_MAX, g_man_dir, safe, suffix);
}

typedef struct {
    char **v;
    size_t n, cap;
} strv_t;

static int strv_push(strv_t *a, const char *s) {
    if (a->n == a->cap) {
        size_t cap = a->cap ? a->cap * 2 : 256;
        char **v = realloc(a->v, cap * sizeof(*v));
        if (!v) return -1;
        a->v = v;
        a->cap = cap;
    }
    if (!(a->v[a->n] = strdup(s))) return -1;
    a->n++;
    return 0;
}

static void strv_free(strv_t *a) {
    for (size_t i = 0; i < a->n; i++) free(a->v[i]);
    free(a->v);
    memset(a, 0, sizeof(*a));
}

static int cmp_rel(const void *a, const void *b) {
    const char *x = *(char *const *)a, *y = *(char *const *)b;
    size_t lx = strcspn(x, "|"), ly = strcspn(y, "|");
    int c = memcmp(x, y, lx < ly ? lx : ly);
    return c ? c : (lx > ly) - (lx < ly);
}

static int manifest_read(const char *path, strv_t *out) {
    FILE *fp = fopen(path, "r");
    if (!fp) return errno == ENOENT ? 0 : -1;
    char line[PATH_MAX + 64];
    int rc = 0;
    while (!rc && fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (line[0]) rc = strv_push(out, line);
    }
    fclose(fp);
    if (out->n) qsort(out->v, out->n, sizeof(*out->v), cmp_rel);
    return rc;
}

static int has_rel(const strv_t *a, const char *entry) {
    return a->n && bsearch(&entry, a->v, a->n, sizeof(*a->v), cmp_rel) != NULL;
}

static int find_conflicts(const char *own, const strv_t *files) {
    DIR *d = opendir(g_man_dir);
    if (!d) return -1;
    struct dirent *ent;
    int bad = 0;
    while (bad >= 0 && (ent = readdir(d)) != NULL) {
        size_t len = strlen(ent->d_name);
        if (len < 6 || strcmp(ent->d_name + len - 5, ".list") != 0) continue;
        char p[PATH_MAX];
        if (join_path(p, sizeof(p), g_man_dir, ent->d_name) != 0) continue;
        if (strcmp(p, own) == 0) continue;
        strv_t other = {0};
        if (manifest_read(p, &other) != 0) bad = -1;
        for (size_t i = 0; bad >= 0 && i < other.n; i++) {
            if (!has_rel(files, other.v[i])) continue;
            fprintf(stderr, "nnt: conflict: /%.*s belongs to %.*s\n",
                    (int)strcspn(other.v[i], "|"), other.v[i], (int)(len - 5), ent->d_name);
            bad++;
        }
        strv_free(&other);
    }
    closedir(d);
    return bad;
}

static int same_as_new(const struct stat *st, const strv_t *files) {
    for (size_t i = 0; i < files->n; i++) {
        char rel[PATH_MAX], full[PATH_MAX];
        struct stat n;
        snprintf(rel, sizeof(rel), "%.*s", (int)strcspn(files->v[i], "|"), files->v[i]);
        if (join_path(full, sizeof(full), g_root, rel) == 0 && lstat(full, &n) == 0 &&
            n.st_dev == st->st_dev && n.st_ino == st->st_ino) return 1;
    }
    return 0;
}

static void remove_stale(const strv_t *old, const strv_t *files, int *saw_so) {
    for (size_t i = 0; i < old->n; i++) {
        if (has_rel(files, old->v[i])) continue;
        char rel[PATH_MAX], full[PATH_MAX];
        struct stat st;
        snprintf(rel, sizeof(rel), "%.*s", (int)strcspn(old->v[i], "|"), old->v[i]);
        if (join_path(full, sizeof(full), g_root, rel) != 0 || lstat(full, &st) != 0) continue;
        if (same_as_new(&st, files)) continue;
        if (strstr(rel, ".so")) *saw_so = 1;
        if (unlink(full) == 0) prune_empty_parents(full);
    }
}

static int stage_scan(const char *stage, const char *rel, strv_t *out) {
    char dir[PATH_MAX];
    if (!rel[0]) copy_str(dir, sizeof(dir), stage);
    else if (join_path(dir, sizeof(dir), stage, rel) != 0) return -1;
    DIR *d = opendir(dir);
    if (!d) return -1;
    struct dirent *ent;
    int rc = 0;
    while (!rc && (ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char next[PATH_MAX], full[PATH_MAX];
        struct stat st;
        if (strpbrk(ent->d_name, "|\n\r")) rc = -1;
        else if (rel[0] ? join_path(next, sizeof(next), rel, ent->d_name) != 0
                        : (copy_str(next, sizeof(next), ent->d_name), 0)) rc = -1;
        else if (join_path(full, sizeof(full), stage, next) != 0 || lstat(full, &st) != 0) rc = -1;
        else if (S_ISDIR(st.st_mode)) rc = stage_scan(stage, next, out);
        else {
            char h[32] = "link", line[PATH_MAX + 64];
            if (!S_ISLNK(st.st_mode) && file_hash(full, h, sizeof(h)) != 0) rc = -1;
            snprintf(line, sizeof(line), "%s|%s", next, h);
            if (!rc) rc = strv_push(out, line);
        }
    }
    closedir(d);
    return rc;
}

static int write_manifest(const char *path, const strv_t *a, const strv_t *extra) {
    char tmp[PATH_MAX];
    if (snprintf(tmp, sizeof(tmp), "%s.tmp", path) >= (int)sizeof(tmp)) return -1;
    FILE *fp = fopen(tmp, "w");
    if (!fp) return -1;
    for (size_t i = 0; i < a->n; i++) fprintf(fp, "%s\n", a->v[i]);
    for (size_t i = 0; extra && i < extra->n; i++)
        if (!has_rel(a, extra->v[i])) fprintf(fp, "%s\n", extra->v[i]);
    int bad = ferror(fp) || fflush(fp) || fsync(fileno(fp));
    if (fclose(fp) || bad || rename(tmp, path) != 0) {
        unlink(tmp);
        return -1;
    }
    return 0;
}

static int lock_state(void) {
    char p[PATH_MAX];
    if (join_path(p, sizeof(p), g_home, ".lock") != 0) return -1;
    int fd = open(p, O_RDWR | O_CREAT | O_CLOEXEC, 0644);
    if (fd < 0) {
        perror("nnt: lock");
        return -1;
    }
    if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
        fputs("nnt: another nnt is running\n", stderr);
        close(fd);
        return -1;
    }
    return 0;
}

static int stage_deploy_rec(const char *stage_root, const char *rel, FILE *manifest, int *file_count, int *saw_so) {
    char src[PATH_MAX];
    if (rel[0]) {
        if (join_path(src, sizeof(src), stage_root, rel) != 0) return -1;
    } else {
        copy_str(src, sizeof(src), stage_root);
    }

    DIR *d = opendir(src);
    if (!d) return -1;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char next_rel[PATH_MAX];
        if (rel[0]) {
            if (join_path(next_rel, sizeof(next_rel), rel, ent->d_name) != 0) {
                closedir(d);
                return -1;
            }
        } else {
            copy_str(next_rel, sizeof(next_rel), ent->d_name);
        }

        char full_src[PATH_MAX];
        char full_dst[PATH_MAX];
        if (join_path(full_src, sizeof(full_src), stage_root, next_rel) != 0 ||
            join_path(full_dst, sizeof(full_dst), g_root, next_rel) != 0) {
            closedir(d);
            return -1;
        }

        struct stat st;
        if (lstat(full_src, &st) != 0) {
            closedir(d);
            return -1;
        }
        if (S_ISDIR(st.st_mode)) {
            if (mkdir_p(full_dst, st.st_mode & 0777) != 0) {
                closedir(d);
                return -1;
            }
            if (stage_deploy_rec(stage_root, next_rel, manifest, file_count, saw_so) != 0) {
                closedir(d);
                return -1;
            }
        } else {
            char parent[PATH_MAX];
            copy_str(parent, sizeof(parent), full_dst);
            char *slash = strrchr(parent, '/');
            if (slash && slash != parent) {
                *slash = '\0';
                mkdir_p(parent, 0755);
            }
            if (S_ISLNK(st.st_mode)) {
                char ltarget[PATH_MAX];
                ssize_t lsz = readlink(full_src, ltarget, sizeof(ltarget) - 1);
                if (lsz < 0) {
                    closedir(d);
                    return -1;
                }
                ltarget[lsz] = '\0';
                if (replace_link(ltarget, full_dst) != 0) {
                    closedir(d);
                    return -1;
                }
                if (manifest) fprintf(manifest, "%s|link\n", next_rel);
            } else {
                if (copy_file(full_src, full_dst, st.st_mode) != 0) {
                    closedir(d);
                    return -1;
                }
                char h[32] = "0";
                if (file_hash(full_dst, h, sizeof(h)) != 0) copy_str(h, sizeof(h), "0");
                if (manifest) fprintf(manifest, "%s|%s\n", next_rel, h);
            }
            if (strstr(next_rel, ".so")) *saw_so = 1;
            (*file_count)++;
        }
    }
    closedir(d);
    return 0;
}

static int check_url_exists(const char *url) {
    if (strncmp(url, "file://", 7) == 0) {
        return access(url + 7, R_OK) == 0 ? 0 : 1;
    }
    pid_t pid = fork();
    if (pid < 0) return 1;
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            dup2(devnull, STDOUT_FILENO);
            dup2(devnull, STDERR_FILENO);
            close(devnull);
        }
        execlp("curl", "curl", "-sfIL", "--max-time", "5", url, (char *)NULL);
        execlp("wget", "wget", "-q", "--spider", "--timeout=5", url, (char *)NULL);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return 1;
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : 1;
}

static void print_help(void) {
    puts("onnte (nnt) v2.0");
    puts("usage:");
    puts("  nnt [flags] <target...> <+|-|:|?|=>[subsys]");
    puts("  nnt [flags] update | upgrade | reset | config | tui | help");
    puts("  nnt man [user|module|pkg]");
    puts("  nnt <f-module> [args...]");
    puts("flags:");
    puts("  -y, --yes       skip confirmation prompt");
    puts("  -v, --verbose   verbose output");
    puts("  -q, --quiet     minimal output");
    puts("subsys:");
    puts("  (empty)   packages");
    puts("  mirror    mirror list");
    puts("  modular   p/c/f modules");
    puts("  build     compile from source via p-module");
    puts("ops:");
    puts("  + add/install   - remove   : list   ? search   = verify");
}

static void print_man(const char *topic) {
    if (!topic || !topic[0] || strcmp(topic, "user") == 0) {
        puts("ONNTE(1) - User Manual");
        puts("  nnt update                 sync package indexes from mirrors");
        puts("  nnt upgrade [-y]           upgrade outdated packages + missing deps");
        puts("  nnt pkg + [-y]             resolve deps, confirm, install");
        puts("  nnt pkg - [-y]             confirm and remove package + prune dirs");
        puts("  nnt :                      list installed packages");
        puts("  nnt [pkg] =                verify manifest hashes and symlinks");
        puts("  nnt <url> +mirror          add mirror");
        puts("  nnt :mirror / =mirror      list or check mirrors");
        puts("  nnt ./mod +modular         register p/c/f module");
        puts("  nnt src.tar.gz +build      compile from source");
        puts("  nnt config [set k v]       view/edit cc, cflags, jobs, verify, hooks, confirm, verbose");
        puts("  nnt tui                    launch TUI");
        puts("  nnt reset [-y]             wipe state and reinitialize");
        puts("ENV: NNT_HOME, NNT_ROOT, NNT_APT_SUITE, NNT_APT_COMP, NNT_APT_ARCH, NNT_APT_FORCE_DEPS");
        return;
    }
    if (strcmp(topic, "module") == 0) {
        puts("ONNTE-MODULE(7) - Module Developer Manual");
        puts("NNT_ACTION=info -> stdout line 1: p | c | f, then name=, ext=, ver=, desc=");
        puts("p-module actions:");
        puts("  update    sync indexes; emit PROG <0..100> <msg> and INFO <msg>");
        puts("  resolve   read NNT_TARGETS (newline-sep); emit PLAN|<pkg>|<ver>|<bytes>|<status>");
        puts("            status: install | upgrade | have | host | reinstall");
        puts("  outdated  emit PLAN|<pkg>|<old->new>|<bytes>|upgrade");
        puts("  install   unpack NNT_TARGET into NNT_STAGE; emit PROG ... and META ver=<ver>");
        puts("  build     build into NNT_STAGE (exit 2 = binary only)");
        puts("ENV: NNT_ACTION NNT_TARGET NNT_TARGETS NNT_STAGE NNT_EVENT NNT_ROOT NNT_HOME");
        puts("     NNT_DATA NNT_CACHE NNT_MIRRORS NNT_PACKAGES NNT_VERBOSE NNT_PROGRESS");
        puts("     NNT_CC NNT_CFLAGS NNT_JOBS");
        return;
    }
    if (strcmp(topic, "pkg") == 0) {
        puts("ONNTE-PKG(5) - Package Author Guide");
        puts("Extract payload into $NNT_STAGE mirroring target filesystem layout.");
        puts("onnte preserves symlinks, tracks FNV-1a 64-bit hashes, prunes empty dirs,");
        puts("and runs ldconfig automatically when .so files are installed or removed.");
        return;
    }
    fprintf(stderr, "nnt: unknown man topic '%s' (user, module, pkg)\n", topic);
}

static int handle_modular(char op, int count, char **targets) {
    if (op == '+') {
        if (count < 1) {
            fputs("nnt: module path required\n", stderr);
            return 1;
        }
        for (int i = 0; i < count; i++) {
            char type = 0;
            char name[MAX_NAME_LEN] = {0};
            char ext[MAX_EXT_LEN] = {0};
            char ver[MAX_VER_LEN] = {0};
            char desc[MAX_DESC_LEN] = {0};
            int rc = run_module(targets[i], "info", targets[i], "", "",
                                &type, name, ext, ver, desc, 0);
            if (rc != 0) {
                fprintf(stderr, "nnt: %s exited %d\n", targets[i], rc);
                return 1;
            }
            if (type != 'p' && type != 'c' && type != 'f') {
                fprintf(stderr, "nnt: invalid module type '%c'\n", type);
                return 1;
            }
            if (!name[0]) copy_str(name, sizeof(name), base_name(targets[i]));
            if (!ext[0]) copy_str(ext, sizeof(ext), "-");
            if (!ver[0]) copy_str(ver, sizeof(ver), "0");
            if (!desc[0]) copy_str(desc, sizeof(desc), "-");

            char dst[PATH_MAX];
            if (join_path(dst, sizeof(dst), g_mod_dir, name) != 0) return 1;
            if (copy_file(targets[i], dst, 0755) != 0) {
                perror("nnt: copy module");
                return 1;
            }
            db_remove_prefix(g_mod_db, name, '|');
            FILE *fp = fopen(g_mod_db, "a");
            if (!fp) {
                perror("nnt: modules.db");
                return 1;
            }
            fprintf(fp, "%s|%c|%s|%s|%s\n", name, type, ext, ver, desc);
            fclose(fp);
            printf("[ok] %s (%c, ext=%s, ver=%s) %s\n", name, type, ext, ver, desc);
        }
        return 0;
    }
    if (op == '-') {
        for (int i = 0; i < count; i++) {
            char dst[PATH_MAX];
            if (join_path(dst, sizeof(dst), g_mod_dir, targets[i]) != 0) return 1;
            unlink(dst);
            int r = db_remove_prefix(g_mod_db, targets[i], '|');
            printf("[%s] %s\n", r > 0 ? "removed" : "not found", targets[i]);
        }
        return 0;
    }
    if (op == ':') {
        if (!db_list(g_mod_db, NULL)) puts("(no modules)");
        return 0;
    }
    if (op == '?') {
        if (count < 1) return 1;
        if (!db_list(g_mod_db, targets[0])) puts("(not found)");
        return 0;
    }
    if (op == '=') {
        if (count < 1) return 1;
        for (int i = 0; i < count; i++) {
            char p[PATH_MAX];
            if (join_path(p, sizeof(p), g_mod_dir, targets[i]) != 0) return 1;
            char type = 0;
            int rc = run_module(p, "info", p, "", "", &type, NULL, NULL, NULL, NULL, 0);
            if (rc == 0 && (type == 'p' || type == 'c' || type == 'f')) {
                printf("[ok] %s (%c)\n", targets[i], type);
            } else {
                printf("[bad] %s\n", targets[i]);
            }
        }
        return 0;
    }
    return 1;
}

static int handle_mirror(char op, int count, char **targets) {
    if (op == '+') {
        if (count < 1) return 1;
        for (int i = 0; i < count; i++) {
            db_remove_prefix(g_mir_db, targets[i], '\0');
            FILE *fp = fopen(g_mir_db, "a");
            if (!fp) return 1;
            fprintf(fp, "%s\n", targets[i]);
            fclose(fp);
            printf("[ok] mirror %s\n", targets[i]);
        }
        return 0;
    }
    if (op == '-') {
        for (int i = 0; i < count; i++) {
            int r = db_remove_prefix(g_mir_db, targets[i], '\0');
            printf("[%s] %s\n", r > 0 ? "removed" : "not found", targets[i]);
        }
        return 0;
    }
    if (op == ':') {
        if (!db_list(g_mir_db, NULL)) puts("(no mirrors)");
        return 0;
    }
    if (op == '?') {
        if (count < 1) return 1;
        if (!db_list(g_mir_db, targets[0])) puts("(not found)");
        return 0;
    }
    if (op == '=') {
        if (count == 0) {
            FILE *fp = fopen(g_mir_db, "r");
            if (!fp) {
                puts("(no mirrors)");
                return 0;
            }
            char line[LINE_MAX_LEN];
            while (fgets(line, sizeof(line), fp)) {
                trim_nl(line);
                if (!line[0]) continue;
                printf("[%s] %s\n", check_url_exists(line) == 0 ? "ok" : "fail", line);
            }
            fclose(fp);
            return 0;
        }
        for (int i = 0; i < count; i++) {
            printf("[%s] %s\n", check_url_exists(targets[i]) == 0 ? "ok" : "fail", targets[i]);
        }
        return 0;
    }
    return 1;
}

static int deploy_single(const char *mod_path,
                         const char *target,
                         const char *ver_hint,
                         const char *action,
                         int idx,
                         int total,
                         int *saw_so_any) {
    int is_local = is_regular_file(target);
    const char *pname = is_local ? base_name(target) : target;

    run_c_hooks("pre_install", pname);

    size_t hlen = strlen(g_home);
    char stage_tmpl[PATH_MAX];
    if (hlen + 13 >= sizeof(stage_tmpl)) return 1;
    memcpy(stage_tmpl, g_home, hlen);
    memcpy(stage_tmpl + hlen, "/stageXXXXXX", 13);

    char *stage = mkdtemp(stage_tmpl);
    if (!stage) {
        perror("nnt: mkdtemp");
        return 1;
    }

    char resolved_ver[MAX_VER_LEN];
    copy_str(resolved_ver, sizeof(resolved_ver), ver_hint ? ver_hint : "0");

    char lbl[128];
    snprintf(lbl, sizeof(lbl), "%s %s", strcmp(action, "build") == 0 ? "build" : "install", pname);

    int rc = run_module_progress(mod_path, action, target, "", stage, "",
                                 idx, total, lbl,
                                 resolved_ver, sizeof(resolved_ver),
                                 NULL, NULL);
    if (rc == 2 && strcmp(action, "build") == 0) {
        rm_rf(stage);
        puts("package is only available in binary form");
        return 1;
    }
    if (rc != 0) {
        rm_rf(stage);
        fprintf(stderr, "nnt: %s failed for %s (exit %d)\n", action, pname, rc);
        return 1;
    }

    char man_path[PATH_MAX];
    strv_t old = {0}, files = {0};
    int file_count = 0;
    int saw_so = 0;
    int ok = manifest_path(man_path, pname, ".list") == 0 &&
             manifest_read(man_path, &old) == 0 &&
             stage_scan(stage, "", &files) == 0;
    if (ok && files.n) qsort(files.v, files.n, sizeof(*files.v), cmp_rel);
    if (ok && !files.n) {
        fprintf(stderr, "nnt: %s produced no files\n", pname);
        ok = 0;
    }
    ok = ok && find_conflicts(man_path, &files) == 0 &&
         write_manifest(man_path, &files, &old) == 0;
    if (ok && stage_deploy_rec(stage, "", NULL, &file_count, &saw_so) != 0) {
        fputs("nnt: partial install; all files are still listed in the manifest\n", stderr);
        ok = 0;
    }
    if (ok) {
        remove_stale(&old, &files, &saw_so);
        ok = write_manifest(man_path, &files, NULL) == 0;
    }
    rm_rf(stage);
    strv_free(&old);
    strv_free(&files);
    if (saw_so) *saw_so_any = 1;
    if (!ok) {
        fprintf(stderr, "nnt: deploy failed for %s\n", pname);
        return 1;
    }

    char pkghash[32] = "0";
    if (is_local) file_hash(target, pkghash, sizeof(pkghash));

    db_remove_prefix(g_pkg_db, pname, '|');
    FILE *pf = fopen(g_pkg_db, "a");
    if (pf) {
        fprintf(pf, "%s|%s|%s|%s|%s\n", pname, action, pkghash, resolved_ver[0] ? resolved_ver : "0", base_name(mod_path));
        fclose(pf);
    }

    run_c_hooks("post_install", pname);
    if (g_cfg_verbose) {
        printf("[%s] %s %s (%d files)\n",
               strcmp(action, "build") == 0 ? "built" : "installed",
               pname,
               resolved_ver[0] ? resolved_ver : "",
               file_count);
    }
    return 0;
}

static int print_plan_and_confirm(const plan_list_t *pl, plan_list_t *todo, const char *verb) {
    int n_inst = 0, n_upg = 0, n_host = 0, n_have = 0;
    long long total_bytes = 0;
    char szbuf[32];

    for (size_t i = 0; i < pl->len; i++) {
        const plan_item_t *it = &pl->items[i];
        fmt_size(it->size, szbuf, sizeof(szbuf));
        if (strcmp(it->status, "host") == 0) {
            n_host++;
            if (g_cfg_verbose) printf("  [host]    %s %s (host dpkg)\n", it->name, it->ver);
        } else if (strcmp(it->status, "have") == 0) {
            n_have++;
            if (g_cfg_verbose) printf("  [have]    %s %s (installed)\n", it->name, it->ver);
        } else if (strcmp(it->status, "upgrade") == 0) {
            n_upg++;
            if (it->size > 0) total_bytes += it->size;
            printf("  [upgrade] %s %s (%s)\n", it->name, it->ver, szbuf);
            plan_push(todo, it);
        } else {
            n_inst++;
            if (it->size > 0) total_bytes += it->size;
            printf("  [%s] %s %s (%s)\n",
                   strcmp(it->status, "reinstall") == 0 ? "reinst " : "install",
                   it->name, it->ver, szbuf);
            plan_push(todo, it);
        }
    }

    if (todo->len == 0) {
        puts("nothing to do (all packages already satisfied)");
        return 0;
    }

    fmt_size(total_bytes, szbuf, sizeof(szbuf));
    printf("\nPlan: %d install, %d upgrade, %d host-satisfied, %d installed | total download ~%s\n",
           n_inst, n_upg, n_host, n_have, szbuf);

    char prompt[64];
    snprintf(prompt, sizeof(prompt), "Proceed to %s %zu package(s)?", verb, todo->len);
    if (!confirm_prompt(prompt)) {
        puts("aborted");
        return -1;
    }
    return 1;
}

static int resolve_one_target(const char *raw_target,
                              const char *action,
                              plan_list_t *resolved) {
    char explicit_mod[MAX_NAME_LEN] = {0};
    char pkg_name[MAX_NAME_LEN] = {0};
    const char *target = raw_target;

    char candidates[32][PATH_MAX];
    int ncand = 0;

    if (split_mod_prefix(raw_target, explicit_mod, pkg_name)) {
        if (join_path(candidates[0], PATH_MAX, g_mod_dir, explicit_mod) == 0 &&
            access(candidates[0], X_OK) == 0) {
            ncand = 1;
            target = pkg_name;
        } else {
            fprintf(stderr, "nnt: module '%s' not found\n", explicit_mod);
            return 1;
        }
    } else if (find_module_by_ext(raw_target, candidates[0])) {
        ncand = 1;
    } else {
        ncand = collect_p_modules(candidates, 32);
    }

    if (ncand == 0) {
        fputs("nnt: no p-module installed (register one with +modular)\n", stderr);
        return 1;
    }

    for (int i = 0; i < ncand; i++) {
        plan_list_t tmp = {0};
        copy_str(g_cur_resolve_mod, sizeof(g_cur_resolve_mod), candidates[i]);
        int rrc = run_module_progress(candidates[i], "resolve", target, target, "", "",
                                      1, 1, "resolving dependencies",
                                      NULL, 0, parse_plan_line, &tmp);
        if (rrc == 0 && tmp.len > 0) {
            for (size_t j = 0; j < tmp.len; j++) plan_push(resolved, &tmp.items[j]);
            plan_free(&tmp);
            return 0;
        }
        if (rrc == 2 && strcmp(action, "install") == 0 && ncand == 1) {
            plan_item_t it;
            memset(&it, 0, sizeof(it));
            copy_str(it.name, sizeof(it.name), target);
            copy_str(it.ver, sizeof(it.ver), "0");
            copy_str(it.status, sizeof(it.status), "install");
            copy_str(it.mod_path, sizeof(it.mod_path), candidates[i]);
            plan_push(resolved, &it);
            plan_free(&tmp);
            return 0;
        }
        plan_free(&tmp);
    }

    fprintf(stderr, "nnt: package '%s' not found in any p-module\n", raw_target);
    return 1;
}

static int install_targets_with_plan(int count, char **targets, const char *action) {
    if (count < 1) return 1;

    plan_list_t resolved = {0};
    for (int i = 0; i < count; i++) {
        if (resolve_one_target(targets[i], action, &resolved) != 0) {
            plan_free(&resolved);
            return 1;
        }
    }

    plan_list_t todo = {0};
    int prc = print_plan_and_confirm(&resolved, &todo,
                                     strcmp(action, "build") == 0 ? "build" : "install");
    plan_free(&resolved);
    if (prc <= 0) {
        plan_free(&todo);
        return prc == 0 ? 0 : 1;
    }

    int saw_so = 0;
    double t0 = now_sec();
    for (size_t i = 0; i < todo.len; i++) {
        const char *ver_pass = strchr(todo.items[i].ver, '>') ? "" : todo.items[i].ver;
        if (deploy_single(todo.items[i].mod_path, todo.items[i].name, ver_pass, action,
                          (int)i + 1, (int)todo.len, &saw_so) != 0) {
            plan_free(&todo);
            maybe_run_ldconfig(saw_so);
            return 1;
        }
    }
    maybe_run_ldconfig(saw_so);
    printf("[done] %zu package(s) processed in %.1fs\n", todo.len, now_sec() - t0);
    plan_free(&todo);
    return 0;
}

static int verify_one_pkg(const char *pname) {
    char man_path[PATH_MAX];
    if (manifest_path(man_path, pname, ".list") != 0) return 1;
    FILE *mf = fopen(man_path, "r");
    if (!mf) {
        printf("[missing] %s\n", pname);
        return 1;
    }
    char line[LINE_MAX_LEN];
    int missing = 0;
    int modified = 0;
    int checked = 0;
    while (fgets(line, sizeof(line), mf)) {
        trim_nl(line);
        if (!line[0]) continue;
        char *sep = strchr(line, '|');
        char *expected = NULL;
        if (sep) {
            *sep = '\0';
            expected = sep + 1;
        }
        char full[PATH_MAX];
        if (join_path(full, sizeof(full), g_root, line) != 0) continue;
        checked++;
        struct stat st;
        if (lstat(full, &st) != 0) {
            missing++;
            if (g_cfg_verbose) printf("  missing: %s\n", full);
        } else if (expected && strcmp(expected, "link") == 0) {
            if (!S_ISLNK(st.st_mode)) {
                modified++;
                if (g_cfg_verbose) printf("  not-symlink: %s\n", full);
            }
        } else if (g_cfg_verify && expected && expected[0] && strcmp(expected, "0") != 0) {
            char actual[32];
            if (file_hash(full, actual, sizeof(actual)) != 0 || strcmp(actual, expected) != 0) {
                modified++;
                if (g_cfg_verbose) printf("  modified: %s\n", full);
            }
        }
    }
    fclose(mf);
    printf("[%s] %s (checked=%d, missing=%d, modified=%d)\n",
           (missing || modified) ? "broken" : "ok",
           pname, checked, missing, modified);
    return (missing || modified) ? 1 : 0;
}

static int handle_pkg(char op, int count, char **targets) {
    if (op == '+') {
        if (count < 1) {
            fputs("nnt: specify package name or file\n", stderr);
            return 1;
        }
        char mod_path[PATH_MAX];
        if (!find_module_by_ext(targets[0], mod_path) && !find_default_p_module(mod_path)) {
            fprintf(stderr, "nnt: no p-module installed (register one with +modular)\n");
            return 1;
        }
        return install_targets_with_plan(count, targets, "install");
    }
    if (op == '-') {
        if (count < 1) return 1;
        for (int i = 0; i < count; i++) {
            char man_path[PATH_MAX];
            if (manifest_path(man_path, targets[i], ".list") != 0) return 1;
            FILE *mf = fopen(man_path, "r");
            if (!mf) {
                fprintf(stderr, "nnt: manifest not found for %s\n", targets[i]);
                return 1;
            }
            int files = 0;
            char line[LINE_MAX_LEN];
            while (fgets(line, sizeof(line), mf)) {
                trim_nl(line);
                if (line[0]) files++;
            }
            fclose(mf);
            printf("  [remove] %s (%d files)\n", targets[i], files);
        }
        char prompt[64];
        snprintf(prompt, sizeof(prompt), "Remove %d package(s)?", count);
        if (!confirm_prompt(prompt)) {
            puts("aborted");
            return 1;
        }
        int saw_so = 0;
        for (int i = 0; i < count; i++) {
            const char *pname = targets[i];
            char man_path[PATH_MAX];
            if (manifest_path(man_path, pname, ".list") != 0) return 1;
            FILE *mf = fopen(man_path, "r");
            if (!mf) continue;
            run_c_hooks("pre_remove", pname);
            char line[LINE_MAX_LEN];
            int removed = 0;
            while (fgets(line, sizeof(line), mf)) {
                trim_nl(line);
                if (!line[0]) continue;
                char *sep = strchr(line, '|');
                if (sep) *sep = '\0';
                if (strstr(line, ".so")) saw_so = 1;
                char full[PATH_MAX];
                if (join_path(full, sizeof(full), g_root, line) == 0) {
                    if (unlink(full) == 0) removed++;
                    prune_empty_parents(full);
                }
            }
            fclose(mf);
            unlink(man_path);
            db_remove_prefix(g_pkg_db, pname, '|');
            run_c_hooks("post_remove", pname);
            printf("[removed] %s (%d files)\n", pname, removed);
        }
        maybe_run_ldconfig(saw_so);
        return 0;
    }
    if (op == ':') {
        if (!db_list(g_pkg_db, NULL)) puts("(no packages)");
        return 0;
    }
    if (op == '?') {
        if (count < 1) return 1;
        if (!db_list(g_pkg_db, targets[0])) puts("(not found)");
        return 0;
    }
    if (op == '=') {
        if (count == 0) {
            FILE *fp = fopen(g_pkg_db, "r");
            if (!fp) {
                puts("(no packages)");
                return 0;
            }
            char line[LINE_MAX_LEN];
            int bad = 0;
            while (fgets(line, sizeof(line), fp)) {
                trim_nl(line);
                if (!line[0]) continue;
                char *sep = strchr(line, '|');
                if (sep) *sep = '\0';
                if (verify_one_pkg(line) != 0) bad++;
            }
            fclose(fp);
            return bad ? 1 : 0;
        }
        int bad = 0;
        for (int i = 0; i < count; i++) {
            if (verify_one_pkg(targets[i]) != 0) bad++;
        }
        return bad ? 1 : 0;
    }
    return 1;
}

static int handle_update(void) {
    FILE *fp = fopen(g_mod_db, "r");
    if (!fp) {
        puts("(no modules registered)");
        return 1;
    }
    char line[LINE_MAX_LEN];
    int ran = 0;
    int rc_any = 0;
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char name[MAX_NAME_LEN], type[8];
        if (sscanf(line, "%127[^|]|%7[^|]", name, type) == 2 && type[0] == 'p') {
            char p[PATH_MAX];
            if (join_path(p, sizeof(p), g_mod_dir, name) != 0) continue;
            ran++;
            char lbl[160];
            snprintf(lbl, sizeof(lbl), "updating %s indexes", name);
            int rc = run_module_progress(p, "update", "", "", "", "", 1, 1, lbl, NULL, 0, NULL, NULL);
            if (rc == 2) {
                printf("[skip] %s (no update handler)\n", name);
            } else if (rc != 0) {
                fprintf(stderr, "nnt: update failed for %s (exit %d)\n", name, rc);
                rc_any = 1;
            }
        }
    }
    fclose(fp);
    if (!ran) puts("(no p-modules registered)");
    return rc_any;
}

static int installed_by_other(const char *pname, const char *mod) {
    FILE *fp = fopen(g_pkg_db, "r");
    if (!fp) return 0;
    char line[LINE_MAX_LEN];
    int other = 0;
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        char *f = strchr(line, '|');
        if (!f) continue;
        *f++ = '\0';
        if (strcmp(line, pname) != 0) continue;
        for (int i = 0; f && i < 3; i++) {
            f = strchr(f, '|');
            if (f) f++;
        }
        other = f && f[0] && strcmp(f, mod) != 0;
    }
    fclose(fp);
    return other;
}

static int handle_upgrade(void) {
    char mods[32][PATH_MAX];
    int nmods = collect_p_modules(mods, 32);
    if (!nmods) {
        fputs("nnt: no p-module installed\n", stderr);
        return 1;
    }
    strv_t names = {0};
    int failed = 0;
    for (int m = 0; m < nmods; m++) {
        plan_list_t outdated = {0};
        const char *mod = base_name(mods[m]);
        copy_str(g_cur_resolve_mod, sizeof(g_cur_resolve_mod), mods[m]);
        int rc = run_module_progress(mods[m], "outdated", "", "", "", "",
                                     m + 1, nmods, "checking outdated packages",
                                     NULL, 0, parse_plan_line, &outdated);
        if (rc != 0 && rc != 2) {
            fprintf(stderr, "nnt: outdated check failed in %s (exit %d)\n", mod, rc);
            failed = 1;
        }
        for (size_t i = 0; rc == 0 && i < outdated.len; i++) {
            char spec[MAX_NAME_LEN * 2 + 2];
            if (installed_by_other(outdated.items[i].name, mod)) continue;
            snprintf(spec, sizeof(spec), "%s:%s", mod, outdated.items[i].name);
            if (strv_push(&names, spec) != 0) failed = 1;
        }
        plan_free(&outdated);
    }
    int rc = failed;
    if (names.n) rc |= install_targets_with_plan((int)names.n, names.v, "install");
    else if (!failed) puts("nothing to upgrade");
    strv_free(&names);
    return rc;
}

static int handle_build(char op, int count, char **targets) {
    if (op == '+') {
        if (count < 1) return 1;
        char mod_path[PATH_MAX];
        if (!find_module_by_ext(targets[0], mod_path) && !find_default_p_module(mod_path)) {
            puts("package is only available in binary form");
            return 1;
        }
        return install_targets_with_plan(count, targets, "build");
    }
    return handle_pkg(op, count, targets);
}

static int handle_config(int argc, char **argv) {
    if (argc >= 4 && strcmp(argv[2], "set") == 0) {
        const char *k = argv[3];
        const char *v = argc >= 5 ? argv[4] : "";
        if (strcmp(k, "cc") == 0) copy_str(g_cfg_cc, sizeof(g_cfg_cc), v);
        else if (strcmp(k, "cflags") == 0) copy_str(g_cfg_cflags, sizeof(g_cfg_cflags), v);
        else if (strcmp(k, "jobs") == 0) copy_str(g_cfg_jobs, sizeof(g_cfg_jobs), v);
        else if (strcmp(k, "verify") == 0) g_cfg_verify = atoi(v) ? 1 : 0;
        else if (strcmp(k, "hooks") == 0) g_cfg_hooks = atoi(v) ? 1 : 0;
        else if (strcmp(k, "confirm") == 0) g_cfg_confirm = atoi(v) ? 1 : 0;
        else if (strcmp(k, "verbose") == 0) g_cfg_verbose = atoi(v) ? 1 : 0;
        else {
            fprintf(stderr, "nnt: unknown key '%s'\n", k);
            return 1;
        }
        save_config();
        printf("[ok] %s=%s\n", k, v);
        return 0;
    }
    printf("file: %s\n", g_cfg_file);
    printf("cc=%s\n", g_cfg_cc);
    printf("cflags=%s\n", g_cfg_cflags);
    printf("jobs=%s\n", g_cfg_jobs);
    printf("verify=%d\n", g_cfg_verify);
    printf("hooks=%d\n", g_cfg_hooks);
    printf("confirm=%d\n", g_cfg_confirm);
    printf("verbose=%d\n", g_cfg_verbose);
    puts("edit with: nnt config set <key> <value>");
    return 0;
}

static int handle_tui_builtin(void) {
    char buf[128];
    while (1) {
        puts("\n=== onnte ===");
        puts("1) list packages");
        puts("2) list mirrors");
        puts("3) list modules");
        puts("4) show config");
        puts("5) check mirrors");
        puts("6) update indexes");
        puts("7) upgrade packages");
        puts("0) quit");
        fputs("> ", stdout);
        fflush(stdout);
        if (!fgets(buf, sizeof(buf), stdin)) break;
        int c = atoi(buf);
        if (c == 0) break;
        if (c == 1) handle_pkg(':', 0, NULL);
        else if (c == 2) handle_mirror(':', 0, NULL);
        else if (c == 3) handle_modular(':', 0, NULL);
        else if (c == 4) handle_config(2, NULL);
        else if (c == 5) handle_mirror('=', 0, NULL);
        else if (c == 6) handle_update();
        else if (c == 7) handle_upgrade();
    }
    return 0;
}

int main(int argc, char **argv) {
    init_paths();

    char **args = calloc((size_t)argc + 1, sizeof(char *));
    if (!args) return 1;
    int nargs = 0;
    args[nargs++] = argv[0];

    int has_verbose_flag = -1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-y") == 0 || strcmp(argv[i], "--yes") == 0) g_auto_yes = 1;
        else if (strcmp(argv[i], "-q") == 0 || strcmp(argv[i], "--quiet") == 0) has_verbose_flag = 0;
        else if (strcmp(argv[i], "-v") == 0 || strcmp(argv[i], "--verbose") == 0) has_verbose_flag = 1;
        else args[nargs++] = argv[i];
    }

    if (nargs < 2) {
        print_help();
        free(args);
        return 1;
    }

    if (strcmp(args[1], "help") == 0 && !is_op(args[nargs - 1][0])) {
        print_help();
        free(args);
        return 0;
    }
    if (strcmp(args[1], "man") == 0 && !is_op(args[nargs - 1][0])) {
        print_man(nargs > 2 ? args[2] : "user");
        free(args);
        return 0;
    }

    if (is_op(args[nargs - 1][0])) {
        char op = args[nargs - 1][0];
        const char *subsys = args[nargs - 1] + 1;
        if (op == '+' || op == '-') {
            int need_root_fs = (subsys[0] == '\0' || strcmp(subsys, "build") == 0);
            if (require_root(need_root_fs)) {
                free(args);
                return 1;
            }
            if (need_root_fs && !is_real_root()) {
                fprintf(stderr, "nnt: using sandbox NNT_ROOT=%s\n", g_root);
            }
        }
    } else {
        const char *cmd = args[1];
        if (strcmp(cmd, "update") == 0 || strcmp(cmd, "reset") == 0) {
            if (require_root(0)) {
                free(args);
                return 1;
            }
        } else if (strcmp(cmd, "upgrade") == 0) {
            if (require_root(1)) {
                free(args);
                return 1;
            }
            if (!is_real_root()) fprintf(stderr, "nnt: using sandbox NNT_ROOT=%s\n", g_root);
        } else if (strcmp(cmd, "config") == 0 && nargs >= 3 && strcmp(args[2], "set") == 0) {
            if (require_root(0)) {
                free(args);
                return 1;
            }
        }
    }

    if (ensure_dirs() != 0) {
        if (errno == EACCES && geteuid() != 0) {
            fputs("nnt: root required (run with sudo or set NNT_HOME)\n", stderr);
        } else {
            perror("nnt: init dirs");
        }
        free(args);
        return 1;
    }
    load_config();
    if (has_verbose_flag >= 0) g_cfg_verbose = has_verbose_flag;

    const char *tail = args[nargs - 1];
    int writes = is_op(tail[0]) ? (tail[0] == '+' || tail[0] == '-')
                                : (!strcmp(args[1], "update") || !strcmp(args[1], "upgrade") ||
                                   !strcmp(args[1], "reset"));
    if (writes && lock_state() != 0) {
        free(args);
        return 1;
    }

    int rc = 1;
    if (!is_op(args[nargs - 1][0])) {
        const char *cmd = args[1];
        if (strcmp(cmd, "update") == 0) {
            rc = handle_update();
        } else if (strcmp(cmd, "upgrade") == 0) {
            rc = handle_upgrade();
        } else if (strcmp(cmd, "reset") == 0) {
            if (confirm_prompt("Wipe all onnte state? Installed files stay on disk, untracked.")) {
                rm_rf(g_home);
                ensure_dirs();
                load_config();
                puts("[reset] ok");
                rc = 0;
            } else {
                puts("aborted");
                rc = 1;
            }
        } else {
            char fmod[PATH_MAX];
            if (find_f_module(cmd, fmod)) {
                rc = run_module(fmod, "run", nargs > 2 ? args[2] : "", "", "",
                                NULL, NULL, NULL, NULL, NULL, 1);
            } else if (strcmp(cmd, "config") == 0) {
                rc = handle_config(nargs, args);
            } else if (strcmp(cmd, "tui") == 0) {
                rc = handle_tui_builtin();
            } else {
                fprintf(stderr, "nnt: unknown command '%s'\n", cmd);
                rc = 1;
            }
        }
        free(args);
        return rc;
    }

    const char *last = args[nargs - 1];
    char op = last[0];
    const char *subsys = last + 1;
    int tcount = nargs - 2;
    char **targets = &args[1];

    if (strcmp(subsys, "modular") == 0) rc = handle_modular(op, tcount, targets);
    else if (strcmp(subsys, "mirror") == 0) rc = handle_mirror(op, tcount, targets);
    else if (strcmp(subsys, "build") == 0) rc = handle_build(op, tcount, targets);
    else if (subsys[0] == '\0') rc = handle_pkg(op, tcount, targets);
    else {
        fprintf(stderr, "nnt: unknown subsystem '%s'\n", subsys);
        rc = 1;
    }

    free(args);
    return rc;
}
