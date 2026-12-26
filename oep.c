#define _GNU_SOURCE
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#define OEP_HDR_SIZE    40
#define OEP_ENT_SIZE    15
#define OEP_MAGIC       "OEP1"
#define OEP_FLAG_SOURCE 1U
#define OEP_INDEX_NAME  "OEPINDEX"
#define OEP_INDEX_HDR   "# oep-index v1"
#define FNV_OFFSET      14695981039346656037ULL
#define FNV_PRIME       1099511628211ULL
#define MAX_NAME_LEN    128
#define MAX_VER_LEN     128
#define MAX_DESC_LEN    512
#define MAX_URL_LEN     1024
#define INDEX_LINE_MAX  2560

typedef struct {
    uint32_t flags;
    uint64_t entry_count;
    uint64_t payload_size;
    uint64_t payload_hash;
    uint16_t name_len;
    uint16_t ver_len;
    uint16_t desc_len;
    uint16_t build_len;
} oep_hdr_t;

typedef struct {
    char *path;
    mode_t mode;
} dir_mod_t;

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} str_list_t;

static void put_u16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xff);
    p[1] = (uint8_t)((v >> 8) & 0xff);
}

static uint16_t get_u16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static void put_u32(uint8_t *p, uint32_t v) {
    for (int i = 0; i < 4; i++) p[i] = (uint8_t)((v >> (i * 8)) & 0xff);
}

static uint32_t get_u32(const uint8_t *p) {
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) v |= ((uint32_t)p[i]) << (i * 8);
    return v;
}

static void put_u64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (i * 8)) & 0xff);
}

static uint64_t get_u64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i]) << (i * 8);
    return v;
}

static uint64_t fnv_update(uint64_t h, const void *buf, size_t len) {
    const uint8_t *b = (const uint8_t *)buf;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)b[i];
        h *= FNV_PRIME;
    }
    return h;
}

static void emit_prog(int pct, const char *msg) {
    printf("PROG %d %s\n", pct, msg);
    fflush(stdout);
}

static void copy_str(char *dst, size_t dst_sz, const char *src) {
    if (dst_sz == 0) return;
    size_t n = strlen(src);
    if (n >= dst_sz) n = dst_sz - 1;
    memcpy(dst, src, n);
    dst[n] = '\0';
}

static void trim_nl(char *s) {
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == '\n' || s[n - 1] == '\r')) s[--n] = '\0';
}

static int has_suffix(const char *s, const char *suf) {
    size_t ls = strlen(s);
    size_t lf = strlen(suf);
    if (ls < lf) return 0;
    return strcmp(s + ls - lf, suf) == 0;
}

static int is_local_target(const char *target) {
    return has_suffix(target, ".oep") || strchr(target, '/') != NULL;
}

static int bad_meta_str(const char *s) {
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '|' || *p == '\n' || *p == '\r') return 1;
    }
    return 0;
}

static void sanitize_desc(char *s) {
    for (char *p = s; *p; p++) {
        if (*p == '|' || *p == '\n' || *p == '\r') *p = ' ';
    }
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

static int valid_rel_path(const char *p, size_t len) {
    if (len == 0 || p[0] == '/' || p[len - 1] == '/') return 0;
    if (memchr(p, '\0', len)) return 0;
    size_t i = 0;
    while (i < len) {
        size_t start = i;
        while (i < len && p[i] != '/') i++;
        size_t seglen = i - start;
        if (seglen == 0) return 0;
        if (seglen == 1 && p[start] == '.') return 0;
        if (seglen == 2 && p[start] == '.' && p[start + 1] == '.') return 0;
        for (size_t k = start; k < i; k++)
            if ((unsigned char)p[k] < 32 || p[k] == '|') return 0;
        if (i < len) i++;
    }
    return 1;
}

static int valid_url(const char *u) {
    if (!u || !u[0]) return 0;
    if (strncmp(u, "https://", 8) != 0 && strncmp(u, "http://", 7) != 0) return 0;
    for (const unsigned char *p = (const unsigned char *)u; *p; p++) {
        if (*p <= 32 || *p >= 127 || *p == '|' || *p == '"' || *p == '\'') return 0;
    }
    return 1;
}

static int parse_dec_u64(const char *s, uint64_t *out) {
    if (!s || !s[0]) return -1;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return -1;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0') return -1;
    *out = (uint64_t)v;
    return 0;
}

static int parse_hex_u64(const char *s, uint64_t *out) {
    if (!s || !s[0]) return -1;
    size_t len = strlen(s);
    if (len > 16) return -1;
    for (size_t i = 0; i < len; i++) {
        char c = s[i];
        int ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
        if (!ok) return -1;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 16);
    if (errno != 0 || end == s || *end != '\0') return -1;
    *out = (uint64_t)v;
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

static int ensure_parent(const char *full_path) {
    char parent[PATH_MAX];
    copy_str(parent, sizeof(parent), full_path);
    char *slash = strrchr(parent, '/');
    if (slash && slash != parent) {
        *slash = '\0';
        return mkdir_p(parent, 0755);
    }
    return 0;
}

static int write_all(int fd, const void *buf, size_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t off = 0;
    while (off < len) {
        ssize_t w = write(fd, p + off, len - off);
        if (w < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (w == 0) return -1;
        off += (size_t)w;
    }
    return 0;
}

static int read_all(int fd, void *buf, size_t len) {
    uint8_t *p = (uint8_t *)buf;
    size_t off = 0;
    while (off < len) {
        ssize_t r = read(fd, p + off, len - off);
        if (r < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (r == 0) return -1;
        off += (size_t)r;
    }
    return 0;
}

static int copy_file_mode(const char *src, const char *dst, mode_t mode) {
    int in = open(src, O_RDONLY);
    if (in < 0) return -1;
    if (ensure_parent(dst) != 0) {
        close(in);
        return -1;
    }
    unlink(dst);
    int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (out < 0) {
        close(in);
        return -1;
    }
    uint8_t buf[8192];
    ssize_t n;
    while ((n = read(in, buf, sizeof(buf))) > 0) {
        if (write_all(out, buf, (size_t)n) != 0) {
            close(in);
            close(out);
            return -1;
        }
    }
    fchmod(out, mode);
    close(in);
    if (close(out) != 0) return -1;
    return n < 0 ? -1 : 0;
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

static void sl_free(str_list_t *sl) {
    for (size_t i = 0; i < sl->len; i++) free(sl->items[i]);
    free(sl->items);
    sl->items = NULL;
    sl->len = 0;
    sl->cap = 0;
}

static int sl_push(str_list_t *sl, const char *s) {
    if (sl->len == sl->cap) {
        size_t ncap = sl->cap ? sl->cap * 2 : 32;
        char **ni = realloc(sl->items, ncap * sizeof(*ni));
        if (!ni) return -1;
        sl->items = ni;
        sl->cap = ncap;
    }
    char *cp = strdup(s);
    if (!cp) return -1;
    sl->items[sl->len++] = cp;
    return 0;
}

static int sl_has(const str_list_t *sl, const char *s) {
    for (size_t i = 0; i < sl->len; i++) {
        if (strcmp(sl->items[i], s) == 0) return 1;
    }
    return 0;
}

static int write_hashed(int fd, const void *buf, size_t len, uint64_t *hash, uint64_t *size) {
    if (len == 0) return 0;
    if (write_all(fd, buf, len) != 0) return -1;
    *hash = fnv_update(*hash, buf, len);
    *size += (uint64_t)len;
    return 0;
}

static int run_dl(const char *url, const char *out_path, int quiet) {
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        if (quiet) {
            int dn = open("/dev/null", O_WRONLY);
            if (dn >= 0) {
                dup2(dn, STDOUT_FILENO);
                dup2(dn, STDERR_FILENO);
                close(dn);
            }
        }
        char *c_argv[] = {
            "curl", "-fsSL", "--connect-timeout", "20", "--speed-limit", "1", "--speed-time", "60",
            "-o", (char *)out_path, "--", (char *)url, NULL
        };
        execvp("curl", c_argv);
        _exit(127);
    }
    int st = 0;
    while (waitpid(pid, &st, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    if (WIFEXITED(st) && WEXITSTATUS(st) == 0) return 0;
    if (!(WIFEXITED(st) && WEXITSTATUS(st) == 127)) return -1;

    pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        if (quiet) {
            int dn = open("/dev/null", O_WRONLY);
            if (dn >= 0) {
                dup2(dn, STDOUT_FILENO);
                dup2(dn, STDERR_FILENO);
                close(dn);
            }
        }
        char *w_argv[] = {
            "wget", "-q", "-T", "30",
            "-O", (char *)out_path, "--", (char *)url, NULL
        };
        execvp("wget", w_argv);
        _exit(127);
    }
    st = 0;
    while (waitpid(pid, &st, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    return (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : -1;
}

static int pack_rec(const char *src_root,
                    const char *rel,
                    int out_fd,
                    const struct stat *out_st,
                    uint64_t *entry_count,
                    uint64_t *payload_size,
                    uint64_t *hash) {
    char dir_path[PATH_MAX];
    if (rel[0]) {
        if (join_path(dir_path, sizeof(dir_path), src_root, rel) != 0) return -1;
    } else {
        copy_str(dir_path, sizeof(dir_path), src_root);
    }

    DIR *d = opendir(dir_path);
    if (!d) {
        perror("oep: opendir");
        return -1;
    }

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

        char full[PATH_MAX];
        if (join_path(full, sizeof(full), src_root, next_rel) != 0) {
            closedir(d);
            return -1;
        }

        struct stat st;
        if (lstat(full, &st) != 0) {
            perror("oep: lstat");
            closedir(d);
            return -1;
        }
        if (st.st_dev == out_st->st_dev && st.st_ino == out_st->st_ino) continue;

        size_t plen = strlen(next_rel);
        if (!valid_rel_path(next_rel, plen) || plen > 65535) {
            fprintf(stderr, "oep: invalid path '%s'\n", next_rel);
            closedir(d);
            return -1;
        }

        uint8_t ebuf[OEP_ENT_SIZE];
        if (S_ISDIR(st.st_mode)) {
            ebuf[0] = 'd';
            put_u32(ebuf + 1, (uint32_t)(st.st_mode & 07777));
            put_u16(ebuf + 5, (uint16_t)plen);
            put_u64(ebuf + 7, 0);
            if (write_hashed(out_fd, ebuf, OEP_ENT_SIZE, hash, payload_size) != 0 ||
                write_hashed(out_fd, next_rel, plen, hash, payload_size) != 0) {
                closedir(d);
                return -1;
            }
            (*entry_count)++;
            if (pack_rec(src_root, next_rel, out_fd, out_st, entry_count, payload_size, hash) != 0) {
                closedir(d);
                return -1;
            }
        } else if (S_ISREG(st.st_mode)) {
            if (st.st_size < 0) {
                closedir(d);
                return -1;
            }
            int in_fd = open(full, O_RDONLY);
            if (in_fd < 0) {
                perror("oep: open");
                closedir(d);
                return -1;
            }
            uint64_t fsz = (uint64_t)st.st_size;
            ebuf[0] = 'f';
            put_u32(ebuf + 1, (uint32_t)(st.st_mode & 07777));
            put_u16(ebuf + 5, (uint16_t)plen);
            put_u64(ebuf + 7, fsz);
            if (write_hashed(out_fd, ebuf, OEP_ENT_SIZE, hash, payload_size) != 0 ||
                write_hashed(out_fd, next_rel, plen, hash, payload_size) != 0) {
                close(in_fd);
                closedir(d);
                return -1;
            }
            uint8_t buf[8192];
            uint64_t copied = 0;
            while (1) {
                ssize_t n = read(in_fd, buf, sizeof(buf));
                if (n < 0) {
                    if (errno == EINTR) continue;
                    close(in_fd);
                    closedir(d);
                    return -1;
                }
                if (n == 0) break;
                if (write_hashed(out_fd, buf, (size_t)n, hash, payload_size) != 0) {
                    close(in_fd);
                    closedir(d);
                    return -1;
                }
                copied += (uint64_t)n;
            }
            close(in_fd);
            if (copied != fsz) {
                fprintf(stderr, "oep: file changed while packing '%s'\n", next_rel);
                closedir(d);
                return -1;
            }
            (*entry_count)++;
        } else if (S_ISLNK(st.st_mode)) {
            char lbuf[PATH_MAX];
            ssize_t lsz = readlink(full, lbuf, sizeof(lbuf) - 1);
            if (lsz <= 0) {
                perror("oep: readlink");
                closedir(d);
                return -1;
            }
            ebuf[0] = 'l';
            put_u32(ebuf + 1, 0777);
            put_u16(ebuf + 5, (uint16_t)plen);
            put_u64(ebuf + 7, (uint64_t)lsz);
            if (write_hashed(out_fd, ebuf, OEP_ENT_SIZE, hash, payload_size) != 0 ||
                write_hashed(out_fd, next_rel, plen, hash, payload_size) != 0 ||
                write_hashed(out_fd, lbuf, (size_t)lsz, hash, payload_size) != 0) {
                closedir(d);
                return -1;
            }
            (*entry_count)++;
        } else {
            fprintf(stderr, "oep: unsupported file type '%s'\n", next_rel);
            closedir(d);
            return -1;
        }
    }

    closedir(d);
    return 0;
}

static int do_pack(const char *src_dir,
                   const char *out_path,
                   const char *name,
                   const char *ver,
                   const char *desc,
                   const char *build_path) {
    size_t nlen = strlen(name);
    size_t vlen = strlen(ver);
    size_t dlen = strlen(desc);
    size_t blen = build_path ? strlen(build_path) : 0;

    if (nlen == 0 || nlen >= MAX_NAME_LEN || vlen == 0 || vlen >= MAX_VER_LEN || dlen >= MAX_DESC_LEN) {
        fputs("oep: invalid metadata length\n", stderr);
        return 1;
    }
    if (bad_meta_str(name) || bad_meta_str(ver)) {
        fputs("oep: invalid characters in name or version\n", stderr);
        return 1;
    }
    if (blen > 0) {
        if (blen >= PATH_MAX || !valid_rel_path(build_path, blen) || bad_meta_str(build_path)) {
            fputs("oep: invalid build path\n", stderr);
            return 1;
        }
        char bfull[PATH_MAX];
        struct stat bst;
        if (join_path(bfull, sizeof(bfull), src_dir, build_path) != 0 ||
            stat(bfull, &bst) != 0 || !S_ISREG(bst.st_mode)) {
            fprintf(stderr, "oep: build file not found: %s/%s\n", src_dir, build_path);
            return 1;
        }
    }

    int out_fd = open(out_path, O_RDWR | O_CREAT | O_TRUNC, 0644);
    if (out_fd < 0) {
        perror("oep: create archive");
        return 1;
    }
    struct stat out_st;
    if (fstat(out_fd, &out_st) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }

    uint8_t hbuf[OEP_HDR_SIZE];
    memset(hbuf, 0, sizeof(hbuf));
    if (write_all(out_fd, hbuf, OEP_HDR_SIZE) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }

    uint64_t entry_count = 0;
    uint64_t payload_size = 0;
    uint64_t hash = FNV_OFFSET;

    if (write_hashed(out_fd, name, nlen, &hash, &payload_size) != 0 ||
        write_hashed(out_fd, ver, vlen, &hash, &payload_size) != 0 ||
        write_hashed(out_fd, desc, dlen, &hash, &payload_size) != 0 ||
        (blen > 0 && write_hashed(out_fd, build_path, blen, &hash, &payload_size) != 0) ||
        pack_rec(src_dir, "", out_fd, &out_st, &entry_count, &payload_size, &hash) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }

    uint32_t flags = blen > 0 ? OEP_FLAG_SOURCE : 0;
    memcpy(hbuf, OEP_MAGIC, 4);
    put_u32(hbuf + 4, flags);
    put_u64(hbuf + 8, entry_count);
    put_u64(hbuf + 16, payload_size);
    put_u64(hbuf + 24, hash);
    put_u16(hbuf + 32, (uint16_t)nlen);
    put_u16(hbuf + 34, (uint16_t)vlen);
    put_u16(hbuf + 36, (uint16_t)dlen);
    put_u16(hbuf + 38, (uint16_t)blen);

    if (lseek(out_fd, 0, SEEK_SET) < 0 || write_all(out_fd, hbuf, OEP_HDR_SIZE) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }
    if (close(out_fd) != 0) {
        unlink(out_path);
        return 1;
    }

    if (blen > 0) {
        printf("[packed] %s (%s %s, source=%s, %llu entries, %llu bytes, hash=%016llx)\n",
               out_path, name, ver, build_path,
               (unsigned long long)entry_count,
               (unsigned long long)(OEP_HDR_SIZE + payload_size),
               (unsigned long long)hash);
    } else {
        printf("[packed] %s (%s %s, %llu entries, %llu bytes, hash=%016llx)\n",
               out_path, name, ver,
               (unsigned long long)entry_count,
               (unsigned long long)(OEP_HDR_SIZE + payload_size),
               (unsigned long long)hash);
    }
    return 0;
}

static int read_header_and_meta(int fd,
                                oep_hdr_t *hdr,
                                char *name,
                                char *ver,
                                char *desc,
                                char *build_path,
                                uint64_t *file_size) {
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < OEP_HDR_SIZE) return -1;
    *file_size = (uint64_t)st.st_size;

    uint8_t hbuf[OEP_HDR_SIZE];
    if (lseek(fd, 0, SEEK_SET) < 0 || read_all(fd, hbuf, OEP_HDR_SIZE) != 0) return -1;
    if (memcmp(hbuf, OEP_MAGIC, 4) != 0) return -1;

    hdr->flags = get_u32(hbuf + 4);
    hdr->entry_count = get_u64(hbuf + 8);
    hdr->payload_size = get_u64(hbuf + 16);
    hdr->payload_hash = get_u64(hbuf + 24);
    hdr->name_len = get_u16(hbuf + 32);
    hdr->ver_len = get_u16(hbuf + 34);
    hdr->desc_len = get_u16(hbuf + 36);
    hdr->build_len = get_u16(hbuf + 38);

    if (hdr->payload_size != *file_size - OEP_HDR_SIZE) return -1;
    if (hdr->name_len == 0 || hdr->name_len >= MAX_NAME_LEN) return -1;
    if (hdr->ver_len == 0 || hdr->ver_len >= MAX_VER_LEN) return -1;
    if (hdr->desc_len >= MAX_DESC_LEN) return -1;
    if (hdr->build_len >= PATH_MAX) return -1;
    if ((hdr->flags & OEP_FLAG_SOURCE) && hdr->build_len == 0) return -1;
    if (!(hdr->flags & OEP_FLAG_SOURCE) && hdr->build_len != 0) return -1;

    uint64_t meta_sz = (uint64_t)hdr->name_len + hdr->ver_len + hdr->desc_len + hdr->build_len;
    if (meta_sz > hdr->payload_size) return -1;

    if (read_all(fd, name, hdr->name_len) != 0 ||
        read_all(fd, ver, hdr->ver_len) != 0 ||
        read_all(fd, desc, hdr->desc_len) != 0 ||
        (hdr->build_len > 0 && read_all(fd, build_path, hdr->build_len) != 0)) return -1;
    name[hdr->name_len] = '\0';
    ver[hdr->ver_len] = '\0';
    desc[hdr->desc_len] = '\0';
    build_path[hdr->build_len] = '\0';

    if (memchr(name, '\0', hdr->name_len) ||
        memchr(ver, '\0', hdr->ver_len) ||
        memchr(desc, '\0', hdr->desc_len) ||
        (hdr->build_len > 0 && !valid_rel_path(build_path, hdr->build_len))) return -1;
    return 0;
}

static int verify_payload_hash(int fd, const oep_hdr_t *hdr, int show_prog) {
    if (lseek(fd, OEP_HDR_SIZE, SEEK_SET) < 0) return -1;
    uint64_t hash = FNV_OFFSET;
    uint64_t left = hdr->payload_size;
    uint8_t buf[8192];
    while (left > 0) {
        size_t chunk = left > sizeof(buf) ? sizeof(buf) : (size_t)left;
        if (read_all(fd, buf, chunk) != 0) return -1;
        hash = fnv_update(hash, buf, chunk);
        left -= (uint64_t)chunk;
        if (show_prog && hdr->payload_size > 0) {
            int pct = (int)(((hdr->payload_size - left) * 20) / hdr->payload_size);
            emit_prog(pct, "verifying checksum");
        }
    }
    return hash == hdr->payload_hash ? 0 : -1;
}

static int verify_oep_file(const char *path, int has_expected, uint64_t expected_hash) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    oep_hdr_t hdr;
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
    uint64_t file_size = 0;
    int ok = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, build, &file_size) == 0 &&
        (!has_expected || hdr.payload_hash == expected_hash) &&
        verify_payload_hash(fd, &hdr, 0) == 0) {
        ok = 1;
    }
    close(fd);
    return ok ? 0 : -1;
}

static void free_dirs(dir_mod_t *dirs, size_t len) {
    for (size_t i = 0; i < len; i++) free(dirs[i].path);
    free(dirs);
}

static int push_dir_mod(dir_mod_t **dirs, size_t *len, size_t *cap, const char *path, mode_t mode) {
    if (*len == *cap) {
        size_t ncap = *cap ? *cap * 2 : 16;
        dir_mod_t *nd = realloc(*dirs, ncap * sizeof(*nd));
        if (!nd) return -1;
        *dirs = nd;
        *cap = ncap;
    }
    char *copy = strdup(path);
    if (!copy) return -1;
    (*dirs)[*len].path = copy;
    (*dirs)[*len].mode = mode;
    (*len)++;
    return 0;
}

static int through_symlink(const char *root, const char *rel, int check_last) {
    char p[PATH_MAX];
    if (join_path(p, sizeof(p), root, rel) != 0) return 1;
    char *start = p + strlen(p) - strlen(rel);
    for (char *c = start; ; c++) {
        if (*c != '/' && *c) continue;
        if (!*c && !check_last) return 0;
        char keep = *c;
        *c = '\0';
        struct stat st;
        int link = lstat(p, &st) == 0 && S_ISLNK(st.st_mode);
        *c = keep;
        if (link) return 1;
        if (!keep) return 0;
    }
}

static int unpack_entries(int fd, const oep_hdr_t *hdr, const char *dst_root, int show_prog) {
    uint64_t meta_sz = (uint64_t)hdr->name_len + hdr->ver_len + hdr->desc_len + hdr->build_len;
    if (lseek(fd, (off_t)(OEP_HDR_SIZE + meta_sz), SEEK_SET) < 0) return -1;
    uint64_t rem = hdr->payload_size - meta_sz;

    dir_mod_t *dirs = NULL;
    size_t dlen = 0, dcap = 0;
    uint8_t buf[8192];

    for (uint64_t i = 0; i < hdr->entry_count; i++) {
        if (rem < OEP_ENT_SIZE) goto fail;
        uint8_t ebuf[OEP_ENT_SIZE];
        if (read_all(fd, ebuf, OEP_ENT_SIZE) != 0) goto fail;
        rem -= OEP_ENT_SIZE;

        uint8_t type = ebuf[0];
        uint32_t mode = get_u32(ebuf + 1);
        uint16_t plen = get_u16(ebuf + 5);
        uint64_t dsz = get_u64(ebuf + 7);

        if (plen == 0 || plen >= PATH_MAX) goto fail;
        if ((uint64_t)plen > rem) goto fail;
        rem -= (uint64_t)plen;
        if (dsz > rem) goto fail;
        rem -= dsz;

        char rel[PATH_MAX];
        if (read_all(fd, rel, plen) != 0) goto fail;
        rel[plen] = '\0';
        if (!valid_rel_path(rel, plen)) goto fail;

        char dst[PATH_MAX];
        if (join_path(dst, sizeof(dst), dst_root, rel) != 0) goto fail;
        if (through_symlink(dst_root, rel, type == 'd')) {
            fprintf(stderr, "oep: refusing path through symlink: %s\n", rel);
            goto fail;
        }

        if (type == 'd') {
            if (dsz != 0) goto fail;
            if (mkdir_p(dst, (mode_t)((mode & 0777) | 0700)) != 0) goto fail;
            if (push_dir_mod(&dirs, &dlen, &dcap, dst, (mode_t)(mode & 07777)) != 0) goto fail;
        } else if (type == 'f') {
            if (ensure_parent(dst) != 0) goto fail;
            unlink(dst);
            int out_fd = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0600);
            if (out_fd < 0) goto fail;
            uint64_t left = dsz;
            while (left > 0) {
                size_t chunk = left > sizeof(buf) ? sizeof(buf) : (size_t)left;
                if (read_all(fd, buf, chunk) != 0 || write_all(out_fd, buf, chunk) != 0) {
                    close(out_fd);
                    goto fail;
                }
                left -= (uint64_t)chunk;
            }
            fchmod(out_fd, (mode_t)(mode & 07777));
            if (close(out_fd) != 0) goto fail;
        } else if (type == 'l') {
            if (dsz == 0 || dsz >= PATH_MAX) goto fail;
            char ltarget[PATH_MAX];
            if (read_all(fd, ltarget, (size_t)dsz) != 0) goto fail;
            ltarget[dsz] = '\0';
            if (memchr(ltarget, '\0', (size_t)dsz)) goto fail;
            if (ensure_parent(dst) != 0) goto fail;
            unlink(dst);
            if (symlink(ltarget, dst) != 0) goto fail;
        } else {
            goto fail;
        }

        if (show_prog) {
            int pct = 20 + (int)(((i + 1) * 75) / (hdr->entry_count ? hdr->entry_count : 1));
            emit_prog(pct, rel);
        }
    }

    if (rem != 0) goto fail;
    for (size_t i = dlen; i > 0; i--) chmod(dirs[i - 1].path, dirs[i - 1].mode);
    free_dirs(dirs, dlen);
    return 0;

fail:
    free_dirs(dirs, dlen);
    return -1;
}

static int do_inspect(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        perror("oep: open");
        return 1;
    }
    oep_hdr_t hdr;
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
    uint64_t file_size = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, build, &file_size) != 0) {
        fputs("oep: invalid archive header\n", stderr);
        close(fd);
        return 1;
    }
    int hash_ok = (verify_payload_hash(fd, &hdr, 0) == 0);
    printf("format:  OEP1\n");
    printf("name:    %s\n", name);
    printf("version: %s\n", ver);
    printf("desc:    %s\n", desc[0] ? desc : "-");
    if (hdr.flags & OEP_FLAG_SOURCE) printf("source:  yes (%s)\n", build);
    else printf("source:  no\n");
    printf("flags:   0x%x\n", hdr.flags);
    printf("size:    %llu bytes\n", (unsigned long long)file_size);
    printf("entries: %llu\n", (unsigned long long)hdr.entry_count);
    printf("hash:    %016llx (%s)\n", (unsigned long long)hdr.payload_hash, hash_ok ? "ok" : "CORRUPT");

    uint64_t meta_sz = (uint64_t)hdr.name_len + hdr.ver_len + hdr.desc_len + hdr.build_len;
    if (lseek(fd, (off_t)(OEP_HDR_SIZE + meta_sz), SEEK_SET) < 0) {
        close(fd);
        return 1;
    }
    uint64_t rem = hdr.payload_size - meta_sz;
    for (uint64_t i = 0; i < hdr.entry_count; i++) {
        if (rem < OEP_ENT_SIZE) break;
        uint8_t ebuf[OEP_ENT_SIZE];
        if (read_all(fd, ebuf, OEP_ENT_SIZE) != 0) break;
        rem -= OEP_ENT_SIZE;
        uint8_t type = ebuf[0];
        uint32_t mode = get_u32(ebuf + 1);
        uint16_t plen = get_u16(ebuf + 5);
        uint64_t dsz = get_u64(ebuf + 7);
        if (plen == 0 || plen >= PATH_MAX || (uint64_t)plen > rem) break;
        rem -= (uint64_t)plen;
        if (dsz > rem) break;
        rem -= dsz;
        char rel[PATH_MAX];
        if (read_all(fd, rel, plen) != 0) break;
        rel[plen] = '\0';
        if (type == 'l' && dsz < PATH_MAX) {
            char lt[PATH_MAX];
            if (read_all(fd, lt, (size_t)dsz) != 0) break;
            lt[dsz] = '\0';
            printf("  %c %04o %8llu %s -> %s\n", type, mode & 07777, (unsigned long long)dsz, rel, lt);
        } else {
            printf("  %c %04o %8llu %s\n", type, mode & 07777, (unsigned long long)dsz, rel);
            if (lseek(fd, (off_t)dsz, SEEK_CUR) < 0) break;
        }
    }
    close(fd);
    return hash_ok ? 0 : 1;
}

static int do_index(const char *dir_path, const char *base_arg) {
    char base[MAX_URL_LEN];
    copy_str(base, sizeof(base), base_arg ? base_arg : "");
    size_t blen = strlen(base);
    while (blen > 0 && base[blen - 1] == '/') base[--blen] = '\0';

    DIR *d = opendir(dir_path);
    if (!d) {
        perror("oep: opendir");
        return 1;
    }

    puts(OEP_INDEX_HDR);
    struct dirent *ent;
    int rc = 0;
    while ((ent = readdir(d)) != NULL) {
        if (!has_suffix(ent->d_name, ".oep")) continue;
        char full[PATH_MAX];
        if (join_path(full, sizeof(full), dir_path, ent->d_name) != 0) {
            rc = 1;
            break;
        }
        struct stat st;
        if (stat(full, &st) != 0 || !S_ISREG(st.st_mode)) continue;

        int fd = open(full, O_RDONLY);
        if (fd < 0) {
            perror("oep: open");
            rc = 1;
            break;
        }
        oep_hdr_t hdr;
        char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
        uint64_t file_size = 0;
        if (read_header_and_meta(fd, &hdr, name, ver, desc, build, &file_size) != 0 ||
            verify_payload_hash(fd, &hdr, 0) != 0) {
            fprintf(stderr, "oep: corrupt package '%s'\n", full);
            close(fd);
            rc = 1;
            break;
        }
        close(fd);

        if (bad_meta_str(name) || bad_meta_str(ver) || bad_meta_str(ent->d_name) || bad_meta_str(build)) {
            fprintf(stderr, "oep: invalid index characters in '%s'\n", full);
            rc = 1;
            break;
        }
        sanitize_desc(desc);

        char url[MAX_URL_LEN];
        if (base[0] && strcmp(base, "-") != 0) {
            int n = snprintf(url, sizeof(url), "%s/%s", base, ent->d_name);
            if (n < 0 || (size_t)n >= sizeof(url)) {
                rc = 1;
                break;
            }
        } else {
            copy_str(url, sizeof(url), ent->d_name);
        }
        printf("%s|%s|%llu|%016llx|%s|%s|%s\n",
               name, ver,
               (unsigned long long)file_size,
               (unsigned long long)hdr.payload_hash,
               url, desc,
               (hdr.flags & OEP_FLAG_SOURCE) ? build : "-");
    }
    closedir(d);
    return rc;
}

static int parse_index_line(char *line,
                            char *name, size_t nsz,
                            char *ver, size_t vsz,
                            uint64_t *size_out,
                            uint64_t *hash_out,
                            char *url, size_t usz,
                            char *desc, size_t dsz,
                            char *build, size_t bsz) {
    char *f1 = line;
    char *f2 = strchr(f1, '|');
    if (!f2) return -1;
    *f2++ = '\0';
    char *f3 = strchr(f2, '|');
    if (!f3) return -1;
    *f3++ = '\0';
    char *f4 = strchr(f3, '|');
    if (!f4) return -1;
    *f4++ = '\0';
    char *f5 = strchr(f4, '|');
    if (!f5) return -1;
    *f5++ = '\0';
    char *f6 = strchr(f5, '|');
    char *f7 = "";
    if (f6) {
        *f6++ = '\0';
        char *sep7 = strchr(f6, '|');
        if (sep7) {
            *sep7++ = '\0';
            f7 = sep7;
        }
    } else {
        f6 = "";
    }

    if (!f1[0] || !f2[0] || !f5[0]) return -1;
    uint64_t sz = 0, h = 0;
    if (parse_dec_u64(f3, &sz) != 0) return -1;
    if (parse_hex_u64(f4, &h) != 0) return -1;
    if (f7[0] && strcmp(f7, "-") != 0 && !valid_rel_path(f7, strlen(f7))) return -1;

    copy_str(name, nsz, f1);
    copy_str(ver, vsz, f2);
    *size_out = sz;
    *hash_out = h;
    copy_str(url, usz, f5);
    copy_str(desc, dsz, f6);
    copy_str(build, bsz, (f7[0] && strcmp(f7, "-") != 0) ? f7 : "");
    return 0;
}

static int resolve_index_url(const char *mirror_base, const char *raw_url, char *out, size_t out_sz) {
    if (strncmp(raw_url, "https://", 8) == 0 || strncmp(raw_url, "http://", 7) == 0) {
        if (!valid_url(raw_url) || strlen(raw_url) >= out_sz) return -1;
        copy_str(out, out_sz, raw_url);
        return 0;
    }
    const char *rel = raw_url;
    while (*rel == '/') rel++;
    if (!valid_rel_path(rel, strlen(rel))) return -1;
    int n = snprintf(out, out_sz, "%s/%s", mirror_base, rel);
    if (n < 0 || (size_t)n >= out_sz) return -1;
    return valid_url(out) ? 0 : -1;
}

static const char *get_cache_dir(void) {
    const char *c = getenv("NNT_CACHE");
    return (c && c[0]) ? c : "/tmp/nnt-oep-cache";
}

static int parse_index_line(char *line, char *name, size_t nsz, char *ver, size_t vsz,
                            uint64_t *size_out, uint64_t *hash_out, char *url, size_t usz,
                            char *desc, size_t dsz, char *build, size_t bsz);

static int write_listing(const char *cache, const char *idx_path) {
    char path[PATH_MAX], tmp[PATH_MAX];
    if (join_path(path, sizeof(path), cache, "oep-Packages") != 0 ||
        join_path(tmp, sizeof(tmp), cache, "oep-Packages.tmp") != 0) return -1;
    FILE *in = fopen(idx_path, "r");
    if (!in) return -1;
    FILE *out = fopen(tmp, "w");
    if (!out) {
        fclose(in);
        return -1;
    }
    char line[INDEX_LINE_MAX];
    while (fgets(line, sizeof(line), in)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        char name[MAX_NAME_LEN], ver[MAX_VER_LEN], url[MAX_URL_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
        uint64_t sz = 0, h = 0;
        if (parse_index_line(line, name, sizeof(name), ver, sizeof(ver), &sz, &h, url, sizeof(url),
                             desc, sizeof(desc), build, sizeof(build)) != 0) continue;
        fprintf(out, "Package: %s\nVersion: %s\nSize: %llu\nDescription: %s\n\n",
                name, ver, (unsigned long long)sz, desc);
    }
    fclose(in);
    if (fclose(out) != 0 || rename(tmp, path) != 0) return -1;
    return 0;
}

static int do_update(void) {
    const char *mir_file = getenv("NNT_MIRRORS");
    if (!mir_file || !mir_file[0]) return 2;
    FILE *mfp = fopen(mir_file, "r");
    if (!mfp) return 2;

    const char *cache = get_cache_dir();
    if (mkdir_p(cache, 0755) != 0) {
        fclose(mfp);
        return 1;
    }

    char idx_path[PATH_MAX], tmp_path[PATH_MAX], part_path[PATH_MAX];
    if (join_path(idx_path, sizeof(idx_path), cache, "oep-index") != 0 ||
        join_path(tmp_path, sizeof(tmp_path), cache, "oep-index.tmp") != 0 ||
        join_path(part_path, sizeof(part_path), cache, "oep-index.part") != 0) {
        fclose(mfp);
        return 1;
    }

    FILE *out = fopen(tmp_path, "w");
    if (!out) {
        fclose(mfp);
        return 1;
    }
    fprintf(out, "%s\n", OEP_INDEX_HDR);

    emit_prog(10, "scanning mirrors for oep index");
    char line[INDEX_LINE_MAX];
    int ok = 0;

    while (fgets(line, sizeof(line), mfp)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        size_t mlen = strlen(line);
        while (mlen > 0 && line[mlen - 1] == '/') line[--mlen] = '\0';
        if (!valid_url(line)) continue;

        char idx_url[MAX_URL_LEN];
        int n = snprintf(idx_url, sizeof(idx_url), "%s/%s", line, OEP_INDEX_NAME);
        if (n < 0 || (size_t)n >= sizeof(idx_url)) continue;

        unlink(part_path);
        if (run_dl(idx_url, part_path, 1) != 0) {
            unlink(part_path);
            continue;
        }

        FILE *pfp = fopen(part_path, "r");
        if (!pfp) {
            unlink(part_path);
            continue;
        }

        char pline[INDEX_LINE_MAX];
        if (!fgets(pline, sizeof(pline), pfp)) {
            fclose(pfp);
            unlink(part_path);
            continue;
        }
        trim_nl(pline);
        if (strcmp(pline, OEP_INDEX_HDR) != 0) {
            fclose(pfp);
            unlink(part_path);
            continue;
        }

        int added = 0;
        while (fgets(pline, sizeof(pline), pfp)) {
            trim_nl(pline);
            if (!pline[0] || pline[0] == '#') continue;
            char name[MAX_NAME_LEN], ver[MAX_VER_LEN], raw_url[MAX_URL_LEN], desc[MAX_DESC_LEN];
            char build[PATH_MAX], full_url[MAX_URL_LEN];
            uint64_t sz = 0, h = 0;
            if (parse_index_line(pline, name, sizeof(name), ver, sizeof(ver),
                                 &sz, &h, raw_url, sizeof(raw_url),
                                 desc, sizeof(desc), build, sizeof(build)) != 0) {
                continue;
            }
            if (resolve_index_url(line, raw_url, full_url, sizeof(full_url)) != 0) continue;
            fprintf(out, "%s|%s|%llu|%016llx|%s|%s|%s\n",
                    name, ver, (unsigned long long)sz, (unsigned long long)h,
                    full_url, desc, build[0] ? build : "-");
            added++;
        }
        fclose(pfp);
        unlink(part_path);
        ok++;
        printf("INFO synced oep mirror %s (%d pkg)\n", line, added);
        fflush(stdout);
    }
    fclose(mfp);

    if (fclose(out) != 0 || ok == 0) {
        unlink(tmp_path);
        if (ok == 0) {
            puts("INFO no oep mirrors found");
            fflush(stdout);
            return 2;
        }
        return 1;
    }

    if (rename(tmp_path, idx_path) != 0) {
        unlink(tmp_path);
        return 1;
    }
    if (write_listing(cache, idx_path) != 0) return 1;
    printf("INFO synced %d oep mirror(s)\n", ok);
    emit_prog(100, "done");
    return 0;
}

static int lookup_index(const char *target,
                        char *ver_out,
                        uint64_t *size_out,
                        uint64_t *hash_out,
                        char *url_out,
                        char *build_out) {
    char idx_path[PATH_MAX];
    if (join_path(idx_path, sizeof(idx_path), get_cache_dir(), "oep-index") != 0) return -1;
    FILE *fp = fopen(idx_path, "r");
    if (!fp) return -1;

    char line[INDEX_LINE_MAX];
    int found = 0;
    while (fgets(line, sizeof(line), fp)) {
        trim_nl(line);
        if (!line[0] || line[0] == '#') continue;
        char name[MAX_NAME_LEN], ver[MAX_VER_LEN], url[MAX_URL_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
        uint64_t sz = 0, h = 0;
        if (parse_index_line(line, name, sizeof(name), ver, sizeof(ver),
                             &sz, &h, url, sizeof(url),
                             desc, sizeof(desc), build, sizeof(build)) != 0) {
            continue;
        }
        if (strcmp(name, target) == 0) {
            if (!valid_url(url) || (found && strverscmp(ver, ver_out) < 0)) continue;
            copy_str(ver_out, MAX_VER_LEN, ver);
            *size_out = sz;
            *hash_out = h;
            copy_str(url_out, MAX_URL_LEN, url);
            copy_str(build_out, PATH_MAX, build);
            found = 1;
        }
    }
    fclose(fp);
    return found ? 0 : -1;
}

static int fetch_remote_oep(const char *target, char *cache_file_out, uint64_t *hash_out) {
    char ver[MAX_VER_LEN], url[MAX_URL_LEN], build[PATH_MAX];
    uint64_t sz = 0, expected_hash = 0;
    if (lookup_index(target, ver, &sz, &expected_hash, url, build) != 0) {
        fprintf(stderr, "oep: package '%s' not found in oep-index\n", target);
        return -1;
    }

    char pool_dir[PATH_MAX], tmp_file[PATH_MAX], fname[32];
    if (join_path(pool_dir, sizeof(pool_dir), get_cache_dir(), "oep-pool") != 0 ||
        mkdir_p(pool_dir, 0755) != 0) {
        fputs("oep: cannot create pool cache directory\n", stderr);
        return -1;
    }
    snprintf(fname, sizeof(fname), "%016llx.oep", (unsigned long long)expected_hash);
    if (join_path(cache_file_out, PATH_MAX, pool_dir, fname) != 0) return -1;
    snprintf(fname, sizeof(fname), "%016llx.oep.tmp", (unsigned long long)expected_hash);
    if (join_path(tmp_file, sizeof(tmp_file), pool_dir, fname) != 0) return -1;

    if (verify_oep_file(cache_file_out, 1, expected_hash) != 0) {
        emit_prog(10, "downloading package");
        unlink(tmp_file);
        if (run_dl(url, tmp_file, 0) != 0) {
            unlink(tmp_file);
            fprintf(stderr, "oep: download failed for '%s'\n", target);
            return -1;
        }
        if (verify_oep_file(tmp_file, 1, expected_hash) != 0) {
            unlink(tmp_file);
            fputs("oep: downloaded package failed checksum check\n", stderr);
            return -1;
        }
        if (rename(tmp_file, cache_file_out) != 0) {
            unlink(tmp_file);
            return -1;
        }
    }
    *hash_out = expected_hash;
    return 0;
}

static int do_unpack_cmd(const char *path,
                         const char *dst,
                         int show_prog,
                         char *out_ver,
                         int has_expected,
                         uint64_t expected_hash) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        perror("oep: open");
        return 1;
    }
    oep_hdr_t hdr;
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
    uint64_t file_size = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, build, &file_size) != 0) {
        fputs("oep: invalid .oep archive\n", stderr);
        close(fd);
        return 1;
    }
    if ((has_expected && hdr.payload_hash != expected_hash) ||
        verify_payload_hash(fd, &hdr, show_prog) != 0) {
        fputs("oep: checksum mismatch\n", stderr);
        close(fd);
        return 1;
    }
    if (mkdir_p(dst, 0755) != 0 || unpack_entries(fd, &hdr, dst, show_prog) != 0) {
        fputs("oep: extraction failed\n", stderr);
        close(fd);
        return 1;
    }
    close(fd);
    if (out_ver) copy_str(out_ver, MAX_VER_LEN, ver);
    return 0;
}

static int do_install_target(const char *target, const char *stage, char *out_ver) {
    if (is_local_target(target)) {
        return do_unpack_cmd(target, stage, 1, out_ver, 0, 0);
    }
    char cache_file[PATH_MAX];
    uint64_t expected_hash = 0;
    if (fetch_remote_oep(target, cache_file, &expected_hash) != 0) return 1;
    return do_unpack_cmd(cache_file, stage, 1, out_ver, 1, expected_hash);
}

static int is_makefile_name(const char *bn) {
    return strcmp(bn, "Makefile") == 0 ||
           strcmp(bn, "makefile") == 0 ||
           strcmp(bn, "GNUmakefile") == 0 ||
           has_suffix(bn, ".mk");
}

static int is_ignored_bin(const char *full, const char *bfile) {
    if (strcmp(full, bfile) == 0) return 1;
    const char *bn = strrchr(full, '/');
    bn = bn ? bn + 1 : full;
    if (is_makefile_name(bn)) return 1;
    return has_suffix(bn, ".sh") || has_suffix(bn, ".c") || has_suffix(bn, ".h") ||
           has_suffix(bn, ".o") || has_suffix(bn, ".a") || has_suffix(bn, ".dats") ||
           has_suffix(bn, ".cats") || has_suffix(bn, ".md") || has_suffix(bn, ".txt") ||
           has_suffix(bn, ".b98");
}

static void get_jobs_arg(char *out, size_t out_sz) {
    const char *j = getenv("NNT_JOBS");
    char clean[16];
    size_t n = 0;
    if (j && j[0]) {
        while (j[n] && isdigit((unsigned char)j[n]) && n + 1 < sizeof(clean)) {
            clean[n] = j[n];
            n++;
        }
        clean[n] = '\0';
    }
    if (n == 0 || strcmp(clean, "0") == 0) copy_str(clean, sizeof(clean), "1");
    snprintf(out, out_sz, "-j%s", clean);
}

static void setup_build_env(const char *stage) {
    const char *cc = getenv("NNT_CC");
    const char *cf = getenv("NNT_CFLAGS");
    if (cc && cc[0]) setenv("CC", cc, 1);
    if (cf && cf[0]) setenv("CFLAGS", cf, 1);
    setenv("DESTDIR", stage, 1);
    setenv("PREFIX", "/usr", 1);
    setenv("NNT_STAGE", stage, 1);
}

static int make_install_uses_stage(const char *bdir, const char *bname, const char *stage) {
    int pfd[2];
    if (pipe(pfd) != 0) return 0;
    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]);
        close(pfd[1]);
        return 0;
    }
    if (pid == 0) {
        close(pfd[0]);
        dup2(pfd[1], STDOUT_FILENO);
        int dn = open("/dev/null", O_WRONLY);
        if (dn >= 0) {
            dup2(dn, STDERR_FILENO);
            close(dn);
        }
        close(pfd[1]);
        if (chdir(bdir) != 0) _exit(127);
        setup_build_env(stage);
        char dest_arg[PATH_MAX + 16];
        snprintf(dest_arg, sizeof(dest_arg), "DESTDIR=%s", stage);
        char *argv[] = {
            "make", "-f", (char *)bname, "-n",
            dest_arg, "PREFIX=/usr", "install", NULL
        };
        execvp("make", argv);
        _exit(127);
    }
    close(pfd[1]);
    int saw_stage = 0;
    int saw_any = 0;
    size_t stlen = strlen(stage);
    char buf[4096];
    char tail[PATH_MAX];
    size_t tlen = 0;
    ssize_t n;
    while ((n = read(pfd[0], buf, sizeof(buf))) > 0) {
        saw_any = 1;
        char combined[sizeof(tail) + sizeof(buf) + 1];
        memcpy(combined, tail, tlen);
        memcpy(combined + tlen, buf, (size_t)n);
        combined[tlen + (size_t)n] = '\0';
        if (stlen > 0 && strstr(combined, stage) != NULL) saw_stage = 1;
        size_t keep = stlen > 1 ? stlen - 1 : 0;
        if (keep >= sizeof(tail)) keep = sizeof(tail) - 1;
        size_t tot = tlen + (size_t)n;
        if (tot >= keep) {
            memcpy(tail, combined + (tot - keep), keep);
            tlen = keep;
        } else {
            memcpy(tail, combined, tot);
            tlen = tot;
        }
    }
    close(pfd[0]);
    int st = 0;
    while (waitpid(pid, &st, 0) < 0) {
        if (errno != EINTR) return 0;
    }
    return (WIFEXITED(st) && WEXITSTATUS(st) == 0 && saw_any && saw_stage) ? 1 : 0;
}

static int run_build_exec(const char *bdir, const char *stage, char *const argv[]) {
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        dup2(STDERR_FILENO, STDOUT_FILENO);
        if (chdir(bdir) != 0) _exit(127);
        setup_build_env(stage);
        execvp(argv[0], argv);
        perror(argv[0]);
        _exit(127);
    }
    int st = 0;
    while (waitpid(pid, &st, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static int snap_collect(str_list_t *sl, const char *dir) {
    DIR *d = opendir(dir);
    if (!d) return -1;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char full[PATH_MAX];
        if (join_path(full, sizeof(full), dir, ent->d_name) != 0) {
            closedir(d);
            return -1;
        }
        struct stat st;
        if (lstat(full, &st) != 0) continue;
        if (S_ISDIR(st.st_mode)) {
            if (snap_collect(sl, full) != 0) {
                closedir(d);
                return -1;
            }
        } else if (S_ISREG(st.st_mode)) {
            if (sl_push(sl, full) != 0) {
                closedir(d);
                return -1;
            }
        }
    }
    closedir(d);
    return 0;
}

static int dir_has_files(const char *dir) {
    DIR *d = opendir(dir);
    if (!d) return 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char full[PATH_MAX];
        if (join_path(full, sizeof(full), dir, ent->d_name) != 0) continue;
        struct stat st;
        if (lstat(full, &st) != 0) continue;
        if (S_ISDIR(st.st_mode)) {
            if (dir_has_files(full)) {
                closedir(d);
                return 1;
            }
        } else {
            closedir(d);
            return 1;
        }
    }
    closedir(d);
    return 0;
}

static int install_new_bins(const char *dir,
                            const char *bfile,
                            const str_list_t *before,
                            const char *stage,
                            int *copied) {
    DIR *d = opendir(dir);
    if (!d) return -1;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char full[PATH_MAX];
        if (join_path(full, sizeof(full), dir, ent->d_name) != 0) {
            closedir(d);
            return -1;
        }
        struct stat st;
        if (lstat(full, &st) != 0) continue;
        if (S_ISDIR(st.st_mode)) {
            if (install_new_bins(full, bfile, before, stage, copied) != 0) {
                closedir(d);
                return -1;
            }
        } else if (S_ISREG(st.st_mode) && (st.st_mode & 0111) && !sl_has(before, full)) {
            if (is_ignored_bin(full, bfile)) continue;
            char bin_dir[PATH_MAX], dst[PATH_MAX];
            if (join_path(bin_dir, sizeof(bin_dir), stage, "usr/bin") != 0 ||
                join_path(dst, sizeof(dst), bin_dir, ent->d_name) != 0) {
                closedir(d);
                return -1;
            }
            mode_t mode = (mode_t)((st.st_mode & 0777) | 0755);
            if (copy_file_mode(full, dst, mode) != 0) {
                closedir(d);
                return -1;
            }
            printf("INFO staged /usr/bin/%s\n", ent->d_name);
            fflush(stdout);
            (*copied)++;
        }
    }
    closedir(d);
    return 0;
}

static int do_build_target(const char *target, const char *stage, char *out_ver) {
    char pkg_file[PATH_MAX];
    int has_expected = 0;
    uint64_t expected_hash = 0;
    if (is_local_target(target)) {
        copy_str(pkg_file, sizeof(pkg_file), target);
    } else {
        if (fetch_remote_oep(target, pkg_file, &expected_hash) != 0) return 1;
        has_expected = 1;
    }

    int fd = open(pkg_file, O_RDONLY);
    if (fd < 0) {
        perror("oep: open");
        return 1;
    }
    oep_hdr_t hdr;
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build_path[PATH_MAX];
    uint64_t file_size = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, build_path, &file_size) != 0) {
        fputs("oep: invalid .oep archive\n", stderr);
        close(fd);
        return 1;
    }
    if (!(hdr.flags & OEP_FLAG_SOURCE)) {
        close(fd);
        return 2;
    }
    if ((has_expected && hdr.payload_hash != expected_hash) ||
        verify_payload_hash(fd, &hdr, 1) != 0) {
        fputs("oep: checksum mismatch\n", stderr);
        close(fd);
        return 1;
    }

    const char *cache = get_cache_dir();
    if (mkdir_p(cache, 0755) != 0 || mkdir_p(stage, 0755) != 0) {
        close(fd);
        return 1;
    }
    char work_tmpl[PATH_MAX];
    if (join_path(work_tmpl, sizeof(work_tmpl), cache, "oep-build-XXXXXX") != 0) {
        close(fd);
        return 1;
    }
    char *work = mkdtemp(work_tmpl);
    if (!work) {
        perror("oep: mkdtemp");
        close(fd);
        return 1;
    }

    int rc = 1;
    str_list_t before = { 0 };
    if (unpack_entries(fd, &hdr, work, 1) != 0) {
        fputs("oep: extraction failed\n", stderr);
        close(fd);
        goto out;
    }
    close(fd);

    char bfile[PATH_MAX];
    struct stat bst;
    if (join_path(bfile, sizeof(bfile), work, build_path) != 0 ||
        stat(bfile, &bst) != 0 || !S_ISREG(bst.st_mode)) {
        fprintf(stderr, "oep: build file missing inside package: %s\n", build_path);
        goto out;
    }

    char bdir[PATH_MAX];
    const char *bname = build_path;
    const char *slash = strrchr(bfile, '/');
    if (slash) {
        size_t dl = (size_t)(slash - bfile);
        if (dl == 0) copy_str(bdir, sizeof(bdir), "/");
        else {
            if (dl >= sizeof(bdir)) goto out;
            memcpy(bdir, bfile, dl);
            bdir[dl] = '\0';
        }
        bname = slash + 1;
    } else {
        copy_str(bdir, sizeof(bdir), work);
    }

    snap_collect(&before, work);

    if (is_makefile_name(bname)) {
        char jarg[32];
        get_jobs_arg(jarg, sizeof(jarg));
        emit_prog(55, "compiling via make");
        char *m_argv[] = { "make", "-f", (char *)bname, jarg, NULL };
        if (run_build_exec(bdir, stage, m_argv) != 0) {
            fputs("oep: make failed\n", stderr);
            goto out;
        }
        if (make_install_uses_stage(bdir, bname, stage)) {
            emit_prog(85, "installing to stage");
            char dest_arg[PATH_MAX + 16];
            snprintf(dest_arg, sizeof(dest_arg), "DESTDIR=%s", stage);
            char *i_argv[] = { "make", "-f", (char *)bname, dest_arg, "PREFIX=/usr", "install", NULL };
            if (run_build_exec(bdir, stage, i_argv) != 0) {
                fputs("oep: make install failed\n", stderr);
                goto out;
            }
        } else {
            puts("INFO Makefile has no DESTDIR-aware install target; collecting built binaries");
            fflush(stdout);
        }
    } else {
        emit_prog(55, "compiling via script");
        char *s_argv[] = { "sh", (char *)bname, NULL };
        if (run_build_exec(bdir, stage, s_argv) != 0) {
            fputs("oep: build script failed\n", stderr);
            goto out;
        }
    }

    if (!dir_has_files(stage)) {
        int copied = 0;
        if (install_new_bins(work, bfile, &before, stage, &copied) != 0 || copied == 0) {
            fputs("oep: build produced no installable files\n", stderr);
            goto out;
        }
    }

    copy_str(out_ver, MAX_VER_LEN, ver);
    rc = 0;

out:
    sl_free(&before);
    rm_rf(work);
    return rc;
}

static int do_resolve(void) {
    const char *raw = getenv("NNT_TARGETS");
    if (!raw || !raw[0]) raw = getenv("NNT_TARGET");
    if (!raw || !raw[0]) return 1;

    char *copy = strdup(raw);
    if (!copy) return 1;
    char *p = copy;
    int rc = 0;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        size_t len = strlen(p);
        while (len > 0 && p[len - 1] == '\r') p[--len] = '\0';
        if (len > 0) {
            if (is_local_target(p)) {
                int fd = open(p, O_RDONLY);
                if (fd < 0) {
                    fprintf(stderr, "oep: cannot open '%s'\n", p);
                    rc = 1;
                    break;
                }
                oep_hdr_t hdr;
                char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN], build[PATH_MAX];
                uint64_t file_size = 0;
                if (read_header_and_meta(fd, &hdr, name, ver, desc, build, &file_size) != 0) {
                    close(fd);
                    fprintf(stderr, "oep: invalid package '%s'\n", p);
                    rc = 1;
                    break;
                }
                close(fd);
                if (hdr.flags & OEP_FLAG_SOURCE) {
                    printf("INFO source package (build: %s)\n", build);
                    fflush(stdout);
                }
                printf("PLAN|%s|%s|%llu|install\n", p, ver, (unsigned long long)file_size);
            } else {
                char ver[MAX_VER_LEN], url[MAX_URL_LEN], build[PATH_MAX];
                uint64_t sz = 0, h = 0;
                if (lookup_index(p, ver, &sz, &h, url, build) != 0) {
                    fprintf(stderr, "oep: package '%s' not found in oep-index\n", p);
                    rc = 1;
                    break;
                }
                if (build[0]) {
                    printf("INFO source package (build: %s)\n", build);
                    fflush(stdout);
                }
                printf("PLAN|%s|%s|%llu|install\n", p, ver, (unsigned long long)sz);
            }
        }
        if (!nl) break;
        p = nl + 1;
    }
    free(copy);
    if (rc == 0) {
        emit_prog(100, "resolved");
        fflush(stdout);
    }
    return rc;
}

int main(int argc, char **argv) {
    const char *action = getenv("NNT_ACTION");
    if (action && action[0]) {
        if (strcmp(action, "info") == 0) {
            puts("p");
            puts("name=oep");
            puts("ext=.oep");
            puts("ver=1.2");
            puts("desc=Native ONNTE binary and source package format (OEP1)");
            return 0;
        }
        if (strcmp(action, "update") == 0) return do_update();
        if (strcmp(action, "resolve") == 0) return do_resolve();
        if (strcmp(action, "install") == 0) {
            const char *target = getenv("NNT_TARGET");
            const char *stage = getenv("NNT_STAGE");
            if (!target || !target[0] || !stage || !stage[0]) {
                fputs("oep: NNT_TARGET or NNT_STAGE missing\n", stderr);
                return 1;
            }
            char ver[MAX_VER_LEN] = "0";
            if (do_install_target(target, stage, ver) != 0) return 1;
            printf("META ver=%s\n", ver);
            emit_prog(100, "done");
            return 0;
        }
        if (strcmp(action, "build") == 0) {
            const char *target = getenv("NNT_TARGET");
            const char *stage = getenv("NNT_STAGE");
            if (!target || !target[0] || !stage || !stage[0]) {
                fputs("oep: NNT_TARGET or NNT_STAGE missing\n", stderr);
                return 1;
            }
            char ver[MAX_VER_LEN] = "0";
            int rc = do_build_target(target, stage, ver);
            if (rc != 0) return rc;
            printf("META ver=%s\n", ver);
            emit_prog(100, "done");
            return 0;
        }
        if (strcmp(action, "outdated") == 0) return 2;
        fprintf(stderr, "oep: unsupported action '%s'\n", action);
        return 1;
    }

    if (argc >= 6 && strcmp(argv[1], "pack") == 0) {
        return do_pack(argv[2], argv[3], argv[4], argv[5], argc >= 7 ? argv[6] : "", "");
    }
    if (argc >= 7 && strcmp(argv[1], "pack-src") == 0) {
        return do_pack(argv[2], argv[3], argv[4], argv[5], argc >= 8 ? argv[7] : "", argv[6]);
    }
    if (argc == 3 && strcmp(argv[1], "inspect") == 0) {
        return do_inspect(argv[2]);
    }
    if (argc == 4 && strcmp(argv[1], "unpack") == 0) {
        return do_unpack_cmd(argv[2], argv[3], 0, NULL, 0, 0);
    }
    if ((argc == 3 || argc == 4) && strcmp(argv[1], "index") == 0) {
        return do_index(argv[2], argc == 4 ? argv[3] : "");
    }

    fputs("usage:\n", stderr);
    fputs("  oep pack <src_dir> <out.oep> <name> <ver> [desc]\n", stderr);
    fputs("  oep pack-src <src_dir> <out.oep> <name> <ver> <build_path> [desc]\n", stderr);
    fputs("  oep inspect <file.oep>\n", stderr);
    fputs("  oep unpack <file.oep> <dst_dir>\n", stderr);
    fputs("  oep index <pkgs_dir> [base_url]\n", stderr);
    return 1;
}
