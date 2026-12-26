#define _POSIX_C_SOURCE 200809L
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
#include <unistd.h>

#define OEP_HDR_SIZE   40
#define OEP_ENT_SIZE   15
#define OEP_MAGIC      "OEP1"
#define FNV_OFFSET     14695981039346656037ULL
#define FNV_PRIME      1099511628211ULL
#define MAX_NAME_LEN   128
#define MAX_VER_LEN    128
#define MAX_DESC_LEN   512

typedef struct {
    uint32_t flags;
    uint64_t entry_count;
    uint64_t payload_size;
    uint64_t payload_hash;
    uint16_t name_len;
    uint16_t ver_len;
    uint16_t desc_len;
    uint16_t reserved;
} oep_hdr_t;

typedef struct {
    char *path;
    mode_t mode;
} dir_mod_t;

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
        if (i < len) i++;
    }
    return 1;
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

static int write_hashed(int fd, const void *buf, size_t len, uint64_t *hash, uint64_t *size) {
    if (len == 0) return 0;
    if (write_all(fd, buf, len) != 0) return -1;
    *hash = fnv_update(*hash, buf, len);
    *size += (uint64_t)len;
    return 0;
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
                   const char *desc) {
    size_t nlen = strlen(name);
    size_t vlen = strlen(ver);
    size_t dlen = strlen(desc);
    if (nlen == 0 || nlen >= MAX_NAME_LEN || vlen == 0 || vlen >= MAX_VER_LEN || dlen >= MAX_DESC_LEN) {
        fputs("oep: invalid metadata length\n", stderr);
        return 1;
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
        pack_rec(src_dir, "", out_fd, &out_st, &entry_count, &payload_size, &hash) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }

    memcpy(hbuf, OEP_MAGIC, 4);
    put_u32(hbuf + 4, 0);
    put_u64(hbuf + 8, entry_count);
    put_u64(hbuf + 16, payload_size);
    put_u64(hbuf + 24, hash);
    put_u16(hbuf + 32, (uint16_t)nlen);
    put_u16(hbuf + 34, (uint16_t)vlen);
    put_u16(hbuf + 36, (uint16_t)dlen);
    put_u16(hbuf + 38, 0);

    if (lseek(out_fd, 0, SEEK_SET) != 0 || write_all(out_fd, hbuf, OEP_HDR_SIZE) != 0) {
        close(out_fd);
        unlink(out_path);
        return 1;
    }
    if (close(out_fd) != 0) {
        unlink(out_path);
        return 1;
    }

    printf("[packed] %s (%s %s, %llu entries, %llu bytes, hash=%016llx)\n",
           out_path, name, ver,
           (unsigned long long)entry_count,
           (unsigned long long)(OEP_HDR_SIZE + payload_size),
           (unsigned long long)hash);
    return 0;
}

static int read_header_and_meta(int fd,
                                oep_hdr_t *hdr,
                                char *name,
                                char *ver,
                                char *desc,
                                uint64_t *file_size) {
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < OEP_HDR_SIZE) return -1;
    *file_size = (uint64_t)st.st_size;

    uint8_t hbuf[OEP_HDR_SIZE];
    if (lseek(fd, 0, SEEK_SET) != 0 || read_all(fd, hbuf, OEP_HDR_SIZE) != 0) return -1;
    if (memcmp(hbuf, OEP_MAGIC, 4) != 0) return -1;

    hdr->flags = get_u32(hbuf + 4);
    hdr->entry_count = get_u64(hbuf + 8);
    hdr->payload_size = get_u64(hbuf + 16);
    hdr->payload_hash = get_u64(hbuf + 24);
    hdr->name_len = get_u16(hbuf + 32);
    hdr->ver_len = get_u16(hbuf + 34);
    hdr->desc_len = get_u16(hbuf + 36);
    hdr->reserved = get_u16(hbuf + 38);

    if (hdr->payload_size != *file_size - OEP_HDR_SIZE) return -1;
    if (hdr->name_len == 0 || hdr->name_len >= MAX_NAME_LEN) return -1;
    if (hdr->ver_len == 0 || hdr->ver_len >= MAX_VER_LEN) return -1;
    if (hdr->desc_len >= MAX_DESC_LEN) return -1;

    uint64_t meta_sz = (uint64_t)hdr->name_len + hdr->ver_len + hdr->desc_len;
    if (meta_sz > hdr->payload_size) return -1;

    if (read_all(fd, name, hdr->name_len) != 0 ||
        read_all(fd, ver, hdr->ver_len) != 0 ||
        read_all(fd, desc, hdr->desc_len) != 0) return -1;
    name[hdr->name_len] = '\0';
    ver[hdr->ver_len] = '\0';
    desc[hdr->desc_len] = '\0';

    if (memchr(name, '\0', hdr->name_len) ||
        memchr(ver, '\0', hdr->ver_len) ||
        memchr(desc, '\0', hdr->desc_len)) return -1;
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

static int unpack_entries(int fd, const oep_hdr_t *hdr, const char *dst_root, int show_prog) {
    uint64_t meta_sz = (uint64_t)hdr->name_len + hdr->ver_len + hdr->desc_len;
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
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN];
    uint64_t file_size = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, &file_size) != 0) {
        fputs("oep: invalid archive header\n", stderr);
        close(fd);
        return 1;
    }
    int hash_ok = (verify_payload_hash(fd, &hdr, 0) == 0);
    printf("format:  OEP1\n");
    printf("name:    %s\n", name);
    printf("version: %s\n", ver);
    printf("desc:    %s\n", desc[0] ? desc : "-");
    printf("flags:   0x%x (%s)\n", hdr.flags, hdr.flags ? "custom" : "binary");
    printf("size:    %llu bytes\n", (unsigned long long)file_size);
    printf("entries: %llu\n", (unsigned long long)hdr.entry_count);
    printf("hash:    %016llx (%s)\n", (unsigned long long)hdr.payload_hash, hash_ok ? "ok" : "CORRUPT");

    uint64_t meta_sz = (uint64_t)hdr.name_len + hdr.ver_len + hdr.desc_len;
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

static int do_unpack_cmd(const char *path, const char *dst, int show_prog, char *out_ver) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        perror("oep: open");
        return 1;
    }
    oep_hdr_t hdr;
    char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN];
    uint64_t file_size = 0;
    if (read_header_and_meta(fd, &hdr, name, ver, desc, &file_size) != 0) {
        fputs("oep: invalid .oep archive\n", stderr);
        close(fd);
        return 1;
    }
    if (verify_payload_hash(fd, &hdr, show_prog) != 0) {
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
            int fd = open(p, O_RDONLY);
            if (fd < 0) {
                fprintf(stderr, "oep: cannot open '%s'\n", p);
                rc = 1;
                break;
            }
            oep_hdr_t hdr;
            char name[MAX_NAME_LEN], ver[MAX_VER_LEN], desc[MAX_DESC_LEN];
            uint64_t file_size = 0;
            if (read_header_and_meta(fd, &hdr, name, ver, desc, &file_size) != 0) {
                close(fd);
                fprintf(stderr, "oep: invalid package '%s'\n", p);
                rc = 1;
                break;
            }
            close(fd);
            printf("PLAN|%s|%s|%llu|install\n", p, ver, (unsigned long long)file_size);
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
            puts("ver=1.0");
            puts("desc=Native ONNTE binary package format (OEP1)");
            return 0;
        }
        if (strcmp(action, "resolve") == 0) return do_resolve();
        if (strcmp(action, "install") == 0) {
            const char *target = getenv("NNT_TARGET");
            const char *stage = getenv("NNT_STAGE");
            if (!target || !target[0] || !stage || !stage[0]) {
                fputs("oep: NNT_TARGET or NNT_STAGE missing\n", stderr);
                return 1;
            }
            char ver[MAX_VER_LEN] = "0";
            if (do_unpack_cmd(target, stage, 1, ver) != 0) return 1;
            printf("META ver=%s\n", ver);
            emit_prog(100, "done");
            return 0;
        }
        if (strcmp(action, "build") == 0) return 2;
        if (strcmp(action, "update") == 0 || strcmp(action, "outdated") == 0) return 2;
        fprintf(stderr, "oep: unsupported action '%s'\n", action);
        return 1;
    }

    if (argc >= 6 && strcmp(argv[1], "pack") == 0) {
        return do_pack(argv[2], argv[3], argv[4], argv[5], argc >= 7 ? argv[6] : "");
    }
    if (argc == 3 && strcmp(argv[1], "inspect") == 0) {
        return do_inspect(argv[2]);
    }
    if (argc == 4 && strcmp(argv[1], "unpack") == 0) {
        return do_unpack_cmd(argv[2], argv[3], 0, NULL);
    }

    fputs("usage:\n", stderr);
    fputs("  oep pack <src_dir> <out.oep> <name> <ver> [desc]\n", stderr);
    fputs("  oep inspect <file.oep>\n", stderr);
    fputs("  oep unpack <file.oep> <dst_dir>\n", stderr);
    return 1;
}