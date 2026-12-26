# onnte (`nnt`)

A minimal, single-file POSIX C package manager built around a uniform operator syntax and an isolated, language-agnostic module protocol.

Instead of embedding a scripting runtime or locking you into one package format, `onnte` keeps its core small and dumb: it manages state, staging, manifests, FNV-1a verification, hooks, and progress output, while delegating actual package formats and UIs to external executables.

## Why external modules instead of embedded scripting?

- **Any language works** - C, Common Lisp, shell, Forth, Python, Rust. If it's executable and speaks `NNT_*` env vars, it's a module.
- **Fault isolation** - a crashed module exits with a non-zero status and never takes down the core or leaves half-written files in `/`.
- **No runtime bloat in core** - `nnt.c` compiles with zero external dependencies.
- **Automatic uninstalls** - `p`-modules unpack into a temporary `NNT_STAGE` directory. `onnte` deploys files to `NNT_ROOT`, preserves symlinks, hashes files (FNV-1a 64-bit), writes the manifest, prunes empty directories on removal, and runs `ldconfig` when `.so` files are touched.

## What's in the repository

| File | Type | Description |
|---|---|---|
| `nnt.c` | core | Single-file package manager (`v2.0`), manifest tracking, staging, hooks, progress indicator, built-in `man` pages |
| `oep.c` | `p` / CLI | Native `OEP1` binary package format (`.oep`) + standalone `pack` / `inspect` / `unpack` tool |
| `apt.lisp` | `p` | Debian/APT (`.deb`) handler in Common Lisp (SBCL) with mirror sync, `Depends:`/`Pre-Depends:`/`Provides:` resolution, SHA256 checks, and host `dpkg-query` awareness |
| `config.c` | `f` | Dependency-free ANSI/`termios` menuconfig-style editor for `onnte.conf` |
| `tui.c` | `f` | Dependency-free ANSI/`termios` 4-tab TUI (`Packages`, `Mirrors`, `Modules`, `Settings`) |

## Build & Setup

Requires a POSIX C compiler. `apt.lisp` additionally requires `sbcl`, `curl` (or `wget`), `gzip`, and `dpkg-deb` (falls back to `ar` + `tar`).

```bash
cc -Wall -Wextra -O2 -o nnt nnt.c
cc -Wall -Wextra -O2 -o oep oep.c
cc -Wall -Wextra -O2 -o config config.c
cc -Wall -Wextra -O2 -o tui tui.c
chmod +x apt.lisp

sudo ln -sf "$PWD/nnt" /usr/local/bin/nnt
```

Register modules and add a Debian mirror:

```bash
sudo nnt ./apt.lisp +modular
sudo nnt ./oep +modular
sudo nnt ./config +modular
sudo nnt ./tui +modular

sudo nnt https://raw.githubusercontent.com/DrEpstein/onnte-repo/main +mirror
sudo nnt https://deb.debian.org/debian +mirror
sudo nnt update
```

## Usage

Syntax:

```text
nnt [flags] <target...> <+|-|:|?|=>[subsystem]
nnt [flags] <command>
```

**Operators:**

| Operator | Meaning |
|---|---|
| `+` | install / add |
| `-` | remove |
| `:` | list |
| `?` | search |
| `=` | verify (hashes & symlinks for packages, reachability for mirrors, handshake for modules) |

**Subsystems:** *(empty)* = packages, `mirror`, `modular`, `build`.

**Flags:** `-y` / `--yes` (skip confirmation), `-v` / `--verbose`, `-q` / `--quiet`.

**Common commands:**

```bash
nnt :                              # list installed packages
nnt htop =                         # verify installed package manifest & hashes
nnt =                              # verify all installed packages
sudo nnt htop +                    # resolve deps, confirm, install
sudo nnt -y htop -                 # remove package & prune empty dirs
sudo nnt update                    # sync package indexes from mirrors
sudo nnt upgrade                   # upgrade outdated packages
sudo nnt ./app.oep +               # install local .oep package
sudo nnt ./src.tar.gz +build       # build via matching p-module
sudo nnt :mirror                   # list mirrors
sudo nnt =mirror                   # check mirror reachability
sudo nnt :modular                  # list registered modules
sudo nnt config                    # launch menuconfig TUI (or show config without f-module)
sudo nnt tui                       # launch main TUI
nnt man user                       # manuals: user | module | pkg
sudo nnt reset                     # wipe onnte state and reinitialize
```

## Native `.oep` Format (`OEP1`)

Little-endian, unpadded binary archive format with built-in payload integrity verification:

- **Header (40 bytes):** magic `"OEP1"` (4B), `flags` (`u32`), `entry_count` (`u64`), `payload_size` (`u64`), `payload_hash` (`u64`, FNV-1a over entire payload), `name_len` (`u16`), `ver_len` (`u16`), `desc_len` (`u16`), `reserved` (`u16`).
- **Payload:** metadata (`name`, `ver`, `desc`), followed by `entry_count` records of `type` (`'d'`, `'f'`, `'l'`), `mode` (`u32`), `path_len` (`u16`), `data_len` (`u64`), relative `path`, and `data`.
- Rejects absolute paths, `.`/`..` traversal segments, and corrupt checksums before extracting.

```bash
./oep pack <src_dir> <out.oep> <name> <ver> [desc]
./oep inspect <file.oep>
./oep unpack <file.oep> <dst_dir>
```

## Writing a Module

Any executable can be registered via `nnt ./my-mod +modular`.

1. **Handshake (`NNT_ACTION=info`):** print the module type on line 1 (`p` package handler, `c` hook, `f` CLI extension), followed by optional `key=value` lines:

```sh
#!/bin/sh
if [ "$NNT_ACTION" = "info" ]; then
    echo p
    echo name=myfmt
    echo ext=.myfmt
    echo ver=1.0
    echo desc=Custom format handler
    exit 0
fi
if [ "$NNT_ACTION" = "install" ]; then
    echo "PROG 50 unpacking $NNT_TARGET"
    mkdir -p "$NNT_STAGE/usr/bin"
    cp "$NNT_TARGET" "$NNT_STAGE/usr/bin/"
    echo "META ver=1.0"
    exit 0
fi
exit 2
```

2. **Environment variables:** `NNT_ACTION`, `NNT_TARGET`, `NNT_TARGETS`, `NNT_STAGE`, `NNT_EVENT` (`pre_install`, `post_install`, `pre_remove`, `post_remove`), `NNT_ROOT`, `NNT_HOME`, `NNT_DATA`, `NNT_CACHE`, `NNT_MIRRORS`, `NNT_PACKAGES`, `NNT_VERBOSE`, `NNT_PROGRESS`, `NNT_CC`, `NNT_CFLAGS`, `NNT_JOBS`.
3. **Actions for `p`-modules:** `update`, `resolve`, `outdated`, `install`, `build` (exit code `2` signals unsupported / binary-only).
4. **Stdout directives:**
   - `PROG <0..100> <message>` — updates the live progress indicator
   - `INFO <message>` — prints status output
   - `META ver=<version>` — records installed version
   - `PLAN|<pkg>|<ver>|<bytes>|<status>` — dependency/upgrade plan (`install`, `upgrade`, `have`, `host`, `reinstall`)

## Configuration (`onnte.conf`)

Stored at `$NNT_HOME/onnte.conf` (default `/var/lib/onnte/onnte.conf`). Active core keys: `cc`, `cflags`, `jobs`, `verify`, `hooks`, `confirm`, `verbose`.

The `config` TUI also persists `cxx`, `cxxflags`, `ldflags`, `use`, `apt_suite`, `apt_comp`, and `apt_arch` for future/custom module integration.

**APT module environment overrides:** `NNT_APT_SUITE` (default: `bookworm`), `NNT_APT_COMP` (default: `main`), `NNT_APT_ARCH` (default: auto), `NNT_APT_FORCE_DEPS=1` (ignore host `dpkg-query` state).
