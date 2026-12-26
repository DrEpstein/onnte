#! /usr/bin/env gforth

65536 constant cmd-max
create cmd-buf cmd-max allot
variable cmd-len

: die ( addr u code -- )
  >r
  s" gentoo: " stderr write-file drop
  stderr write-line drop
  stdout flush-file drop
  r> (bye) ;

: emit-prog ( pct addr u -- )
  s" PROG " type
  rot 0 .r
  space type cr
  stdout flush-file drop ;

: emit-info ( addr u -- )
  s" INFO " type type cr
  stdout flush-file drop ;

: cmd-reset ( -- )
  0 cmd-len ! ;

: cmd-add-char ( c -- )
  cmd-len @ cmd-max >= if
    drop s" command buffer overflow" 1 die
  then
  cmd-buf cmd-len @ + c!
  1 cmd-len +! ;

: cmd-add ( addr u -- )
  0 ?do
    dup i + c@ cmd-add-char
  loop
  drop ;

: cmd-line ( addr u -- )
  cmd-add 10 cmd-add-char ;

: cmd-add-q ( addr u -- )
  [char] ' cmd-add-char
  0 ?do
    dup i + c@
    dup [char] ' = if
      drop s" '\''" cmd-add
    else
      cmd-add-char
    then
  loop
  drop
  [char] ' cmd-add-char ;

: cmd-exec ( -- rc )
  cmd-buf cmd-len @ system
  $?
  dup 127 and 0= if
    8 rshift 255 and
  else
    drop 1
  then ;


: ends-with? ( a1 u1 a2 u2 -- f )
  2 pick over < if 2drop 2drop false exit then
  dup >r
  swap >r
  tuck -
  rot +
  swap
  r> r>
  compare 0= ;

: split-nl ( addr len -- line-addr line-len rest-addr rest-len )
  2dup 10 scan
  dup 0= if
    2drop 0 0 exit
  then
  2>r
  r@ -
  2r> 1 /string ;

: is-ebuild? ( addr u -- f )
  s" .ebuild" ends-with? ;

: is-binpkg? ( addr u -- f )
  2dup s" .tbz2" ends-with? if 2drop true exit then
  2dup s" .tar.bz2" ends-with? if 2drop true exit then
  2dup s" .gpkg.tar" ends-with? if 2drop true exit then
  2dup s" .tar.xz" ends-with? if 2drop true exit then
  s" .tar.gz" ends-with? ;

: append-awk-lookup ( -- )
  s\" awk -v q=\"$ITEM\" '" cmd-add
  s\" { sub(/\\r$/, \"\", $0); } " cmd-add
  s\" /^X-NNT-Mirror: / { cur_m=substr($0, 15); sub(/\\/$/, \"\", cur_m); next; } " cmd-add
  s\" /^CPV: / { cpv=substr($0, 6); next; } " cmd-add
  s\" /^PATH: / { path=substr($0, 7); next; } " cmd-add
  s\" /^URI: / { uri=substr($0, 6); next; } " cmd-add
  s\" /^SIZE: / { sz=substr($0, 7); next; } " cmd-add
  s\" /^$/ { if (cpv != \"\") { base=cpv; sub(/-[0-9]+(\\.[0-9]+)*[a-z]?(_(alpha|beta|pre|rc|p)[0-9]*)*(-r[0-9]+)?$/, \"\", base); short=base; sub(/^.*\\//, \"\", short); " cmd-add
  s\" if (base == q || short == q || cpv == q) { ver=substr(cpv, length(base) + 2); if (ver == \"\") ver=\"0\"; " cmd-add
  s\" if (uri == \"\" && path != \"\" && cur_m != \"\") uri=cur_m \"/\" path; " cmd-add
  s\" print ver \"|\" sz \"|\" uri \"|\" path; found=1; } } cpv=\"\"; path=\"\"; sz=\"0\"; uri=\"\"; } " cmd-add
  s\" END { if (!found && cpv != \"\") { base=cpv; sub(/-[0-9]+(\\.[0-9]+)*[a-z]?(_(alpha|beta|pre|rc|p)[0-9]*)*(-r[0-9]+)?$/, \"\", base); short=base; sub(/^.*\\//, \"\", short); " cmd-add
  s\" if (base == q || short == q || cpv == q) { ver=substr(cpv, length(base) + 2); if (ver == \"\") ver=\"0\"; " cmd-add
  s\" if (uri == \"\" && path != \"\" && cur_m != \"\") uri=cur_m \"/\" path; " cmd-add
  s\" print ver \"|\" sz \"|\" uri \"|\" path; found=1; } } }' \"$IDX\" | sort -t'|' -k1,1V | tail -n1" cmd-line ;

: do-info ( -- )
  s" p" type cr
  s" name=gentoo" type cr
  s" ext=.ebuild" type cr
  s" ver=1.0" type cr
  s" desc=Gentoo Portage (.ebuild / binpkg) handler in Forth" type cr
  stdout flush-file drop
  0 (bye) ;

: do-update ( -- )
  10 s" scanning mirrors for gentoo binhosts" emit-prog
  cmd-reset
  s\" cache=\"${NNT_CACHE:-/tmp/nnt-gentoo-cache}\"" cmd-line
  s\" mir=\"${NNT_MIRRORS:-}\"" cmd-line
  s\" [ -f \"$mir\" ] || exit 2" cmd-line
  s\" mkdir -p \"$cache\"" cmd-line
  s\" tmp=\"$cache/gentoo-Packages.tmp\"" cmd-line
  s\" part=\"$cache/gentoo-part.tmp\"" cmd-line
  s\" rm -f \"$tmp\" \"$part\"" cmd-line
  s" ok=0" cmd-line
  s\" while IFS= read -r m; do" cmd-line
  s\"   m=$(printf '%s' \"$m\" | tr -d '\\r')" cmd-line
  s\"   case \"$m\" in \"\"|\\#*) continue;; esac" cmd-line
  s\"   m=\"${m%/}\"" cmd-line
  s\"   url=\"$m/Packages\"" cmd-line
  s\"   if curl -fsSL --max-time 20 -o \"$part\" \"$url\" 2>/dev/null || wget -q -T 20 -O \"$part\" \"$url\" 2>/dev/null; then" cmd-line
  s\"     if grep -q '^CPV:' \"$part\" 2>/dev/null; then" cmd-line
  s\"       printf '\\nX-NNT-Mirror: %s\\n' \"$m\" >> \"$tmp\"" cmd-line
  s\"       cat \"$part\" >> \"$tmp\"" cmd-line
  s"       ok=$((ok + 1))" cmd-line
  s\"       echo \"INFO synced gentoo binhost $m\"" cmd-line
  s"     fi" cmd-line
  s"   fi" cmd-line
  s\" done < \"$mir\"" cmd-line
  s\" rm -f \"$part\"" cmd-line
  s\" if [ \"$ok\" -eq 0 ]; then rm -f \"$tmp\"; echo \"INFO no gentoo binhost mirrors found\"; exit 2; fi" cmd-line
  s\" mv -f \"$tmp\" \"$cache/gentoo-Packages\"" cmd-line
  s\" echo \"INFO synced $ok gentoo binhost(s)\"" cmd-line
  cmd-exec
  dup 2 = if drop 2 (bye) then
  dup 0<> if s" update failed" rot die then
  drop
  100 s" done" emit-prog
  0 (bye) ;

: resolve-ebuild ( addr u -- )
  cmd-reset
  s" ITEM=" cmd-add cmd-add-q 10 cmd-add-char
  s\" if [ ! -f \"$ITEM\" ]; then echo \"gentoo: cannot read $ITEM\" >&2; exit 1; fi" cmd-line
  s\" sz=$(wc -c < \"$ITEM\" | tr -d ' ')" cmd-line
  s\" pv=$(sed -n 's/^PV=//p' \"$ITEM\" | head -n1 | tr -d '\"' | tr -d \"'\")" cmd-line
  s\" if [ -z \"$pv\" ]; then bn=$(basename \"$ITEM\"); pv=$(printf '%s' \"$bn\" | sed -n 's/^.*-\\([0-9][^/]*\\)\\.ebuild$/\\1/p'); fi" cmd-line
  s\" [ -n \"$pv\" ] || pv=0" cmd-line
  s\" printf 'PLAN|%s|%s|%s|install\\n' \"$ITEM\" \"$pv\" \"$sz\"" cmd-line
  cmd-exec
  dup 0<> if s" failed to inspect ebuild" rot die then
  drop ;

: resolve-binpkg ( addr u -- )
  cmd-reset
  s" ITEM=" cmd-add cmd-add-q 10 cmd-add-char
  s\" if [ ! -f \"$ITEM\" ]; then echo \"gentoo: cannot read $ITEM\" >&2; exit 1; fi" cmd-line
  s\" sz=$(wc -c < \"$ITEM\" | tr -d ' ')" cmd-line
  s\" printf 'PLAN|%s|binpkg|%s|install\\n' \"$ITEM\" \"$sz\"" cmd-line
  cmd-exec
  dup 0<> if s" failed to inspect binpkg" rot die then
  drop ;

: resolve-atom ( addr u -- )
  cmd-reset
  s" ITEM=" cmd-add cmd-add-q 10 cmd-add-char
  s\" IDX=\"${NNT_CACHE:-/tmp/nnt-gentoo-cache}/gentoo-Packages\"" cmd-line
  s\" if [ ! -f \"$IDX\" ]; then echo \"gentoo: no binhost index (add binhost mirror and run nnt update)\" >&2; exit 1; fi" cmd-line
  s" row=$(" cmd-add
  append-awk-lookup
  s" )" cmd-line
  s\" if [ -z \"$row\" ]; then echo \"gentoo: package '$ITEM' not found in binhost index\" >&2; exit 1; fi" cmd-line
  s\" ver=$(printf '%s' \"$row\" | cut -d'|' -f1)" cmd-line
  s\" sz=$(printf '%s' \"$row\" | cut -d'|' -f2)" cmd-line
  s\" printf 'PLAN|%s|%s|%s|install\\n' \"$ITEM\" \"$ver\" \"$sz\"" cmd-line
  cmd-exec
  dup 0<> if s" atom resolution failed" rot die then
  drop ;

: resolve-one ( addr u -- )
  dup 0> if
    2dup + 1- c@ 13 = if 1- then
  then
  dup 0= if 2drop exit then
  2dup is-ebuild? if resolve-ebuild exit then
  2dup is-binpkg? if resolve-binpkg exit then
  resolve-atom ;

: resolve-all ( addr u -- )
  begin
    dup 0>
  while
    split-nl
    2swap resolve-one
  repeat
  2drop ;

: do-resolve ( -- )
  s" NNT_TARGETS" getenv
  dup 0= if
    2drop
    s" NNT_TARGET" getenv
  then
  dup 0= if 2drop s" no targets to resolve" 1 die then
  20 s" resolving gentoo targets" emit-prog
  resolve-all
  100 s" resolved" emit-prog
  0 (bye) ;

: append-unpack ( -- )
  s\" unpack_pkg() {" cmd-line
  s\"   case \"$1\" in" cmd-line
  s\"     *.gpkg.tar)" cmd-line
  s\"       TMPG=\"$CACHE/gpkg-$$\"" cmd-line
  s\"       trap 'rm -rf \"$TMPG\"' EXIT" cmd-line
  s\"       mkdir -p \"$TMPG\"" cmd-line
  s\"       tar -xf \"$1\" -C \"$TMPG\"" cmd-line
  s\"       IMG=$(find \"$TMPG\" -maxdepth 2 -name 'image.tar*' ! -name '*.sig' | head -n1)" cmd-line
  s\"       [ -n \"$IMG\" ] || { echo \"gentoo: image.tar not found in $1\" >&2; exit 1; }" cmd-line
  s\"       tar -xpf \"$IMG\" -C \"$NNT_STAGE\" --strip-components=1 ;;" cmd-line
  s\"     *) tar -xpf \"$1\" -C \"$NNT_STAGE\" ;;" cmd-line
  s\"   esac" cmd-line
  s\" }" cmd-line ;

: run-ebuild ( -- )
  5 s" preparing ebuild sandbox" emit-prog
  cmd-reset
  s" set -e" cmd-line
  s\" CACHE=\"${NNT_CACHE:-/tmp/nnt-gentoo-cache}\"" cmd-line
  s\" case \"$NNT_TARGET\" in /*) EBUILD=\"$NNT_TARGET\" ;; *) EBUILD=\"$PWD/$NNT_TARGET\" ;; esac" cmd-line
  s\" [ -f \"$EBUILD\" ] || { echo \"gentoo: cannot read $EBUILD\" >&2; exit 1; }" cmd-line
  s\" WORKDIR=\"$CACHE/ebuild-$$\"" cmd-line
  s\" trap 'rm -rf \"$WORKDIR\"' EXIT" cmd-line
  s\" mkdir -p \"$WORKDIR\" \"$WORKDIR/temp\" \"$CACHE/distfiles\" \"$NNT_STAGE\"" cmd-line
  s\" D=\"$NNT_STAGE\"; ED=\"$NNT_STAGE\"; T=\"$WORKDIR/temp\"; DISTDIR=\"$CACHE/distfiles\"" cmd-line
  s\" FILESDIR=\"$(dirname \"$EBUILD\")/files\"" cmd-line
  s\" CC=\"${NNT_CC:-cc}\"; CFLAGS=\"${NNT_CFLAGS:--O2}\"; LDFLAGS=\"${LDFLAGS:-}\"; MAKEOPTS=\"-j${NNT_JOBS:-4}\"" cmd-line
  s\" PF=$(basename \"$EBUILD\" .ebuild)" cmd-line
  s\" PN=$(printf '%s' \"$PF\" | sed -n 's/^\\(.*\\)-[0-9].*/\\1/p'); [ -n \"$PN\" ] || PN=\"$PF\"" cmd-line
  s\" PV=$(printf '%s' \"$PF\" | sed -n 's/^.*-\\([0-9][^/]*\\)$/\\1/p'); [ -n \"$PV\" ] || PV=0" cmd-line
  s\" P=\"$PN-$PV\"; S=\"$WORKDIR\"" cmd-line
  s\" _INTO=/usr; _EXEINTO=/usr/bin; _INSINTO=\"/usr/share/$PN\"" cmd-line
  s\" die() { echo \"gentoo: $*\" >&2; exit 1; }" cmd-line
  s\" into() { _INTO=\"$1\"; }" cmd-line
  s\" exeinto() { _EXEINTO=\"$1\"; }" cmd-line
  s\" insinto() { _INSINTO=\"$1\"; }" cmd-line
  s\" dobin() { mkdir -p \"$D$_INTO/bin\"; for f in \"$@\"; do cp -P \"$f\" \"$D$_INTO/bin/\" && { [ -L \"$f\" ] || chmod 755 \"$D$_INTO/bin/$(basename \"$f\")\"; }; done; }" cmd-line
  s\" dosbin() { mkdir -p \"$D$_INTO/sbin\"; for f in \"$@\"; do cp -P \"$f\" \"$D$_INTO/sbin/\" && { [ -L \"$f\" ] || chmod 755 \"$D$_INTO/sbin/$(basename \"$f\")\"; }; done; }" cmd-line
  s\" doexe() { mkdir -p \"$D$_EXEINTO\"; for f in \"$@\"; do cp -P \"$f\" \"$D$_EXEINTO/\" && { [ -L \"$f\" ] || chmod 755 \"$D$_EXEINTO/$(basename \"$f\")\"; }; done; }" cmd-line
  s\" doins() { mkdir -p \"$D$_INSINTO\"; cp -rP \"$@\" \"$D$_INSINTO/\"; }" cmd-line
  s\" dolib() { mkdir -p \"$D$_INTO/lib\"; cp -P \"$@\" \"$D$_INTO/lib/\"; }" cmd-line
  s\" dodoc() { mkdir -p \"$D/usr/share/doc/$PF\"; cp -rP \"$@\" \"$D/usr/share/doc/$PF/\"; }" cmd-line
  s\" emake() { make $MAKEOPTS \"$@\"; }" cmd-line
  s\" econf() { ./configure --prefix=/usr \"$@\"; }" cmd-line
  s\" default() { if [ -x ./configure ]; then econf; fi; if [ -f Makefile ] || [ -f makefile ]; then emake; fi; }" cmd-line
  s\" . \"$EBUILD\"" cmd-line
  s\" echo \"PROG 20 fetching sources\"" cmd-line
  s\" if [ -n \"${SRC_URI:-}\" ]; then" cmd-line
  s\"   set -- $SRC_URI" cmd-line
  s\"   while [ $# -gt 0 ]; do" cmd-line
  s\"     u=$1; shift; fn=$(basename \"$u\")" cmd-line
  s\"     if [ \"${1:-}\" = '->' ]; then fn=$2; shift 2; fi" cmd-line
  s\"     dst=\"$DISTDIR/$fn\"" cmd-line
  s\"     case \"$u\" in" cmd-line
  s\"       file://*) cp -f \"${u#file://}\" \"$dst\" ;;" cmd-line
  s\"       http://*|https://*) if [ ! -f \"$dst\" ]; then curl -fsSL --max-time 600 -o \"$dst.part\" \"$u\" || wget -q -O \"$dst.part\" \"$u\"; mv \"$dst.part\" \"$dst\"; fi ;;" cmd-line
  s\"       *) cp -f \"$u\" \"$dst\" ;;" cmd-line
  s"     esac" cmd-line
  s\"     case \"$dst\" in" cmd-line
  s\"       *.tar.*|*.tgz|*.tbz2|*.tar) tar -xf \"$dst\" -C \"$WORKDIR\" ;;" cmd-line
  s\"       *) cp -f \"$dst\" \"$WORKDIR/\" ;;" cmd-line
  s"     esac" cmd-line
  s"   done" cmd-line
  s" fi" cmd-line
  s\" if [ -d \"$WORKDIR/$P\" ] && [ \"$S\" = \"$WORKDIR\" ]; then S=\"$WORKDIR/$P\"; fi" cmd-line
  s\" cd \"$WORKDIR\"" cmd-line
  s\" if type src_unpack >/dev/null 2>&1; then echo \"PROG 35 src_unpack\"; src_unpack; fi" cmd-line
  s\" cd \"$S\"" cmd-line
  s\" if type src_prepare >/dev/null 2>&1; then echo \"PROG 45 src_prepare\"; src_prepare; fi" cmd-line
  s\" if type src_configure >/dev/null 2>&1; then echo \"PROG 55 src_configure\"; src_configure; fi" cmd-line
  s\" if type src_compile >/dev/null 2>&1; then echo \"PROG 70 src_compile\"; src_compile; fi" cmd-line
  s\" if type src_install >/dev/null 2>&1; then echo \"PROG 85 src_install\"; src_install; fi" cmd-line
  s\" echo \"META ver=$PV\"" cmd-line
  cmd-exec
  dup 0<> if s" ebuild failed" rot die then
  drop
  100 s" done" emit-prog
  0 (bye) ;

: run-binpkg ( -- )
  15 s" extracting gentoo binpkg" emit-prog
  cmd-reset
  s" set -e" cmd-line
  s\" CACHE=\"${NNT_CACHE:-/tmp/nnt-gentoo-cache}\"" cmd-line
  s\" case \"$NNT_TARGET\" in /*) PKG=\"$NNT_TARGET\" ;; *) PKG=\"$PWD/$NNT_TARGET\" ;; esac" cmd-line
  s\" [ -f \"$PKG\" ] || { echo \"gentoo: cannot read $PKG\" >&2; exit 1; }" cmd-line
  s\" mkdir -p \"$NNT_STAGE\"" cmd-line
  append-unpack
  s\" unpack_pkg \"$PKG\"" cmd-line
  s\" echo \"META ver=binpkg\"" cmd-line
  cmd-exec
  dup 0<> if s" binpkg extraction failed" rot die then
  drop
  100 s" done" emit-prog
  0 (bye) ;

: run-atom ( -- )
  10 s" looking up gentoo binpkg" emit-prog
  cmd-reset
  s" set -e" cmd-line
  s\" ITEM=\"$NNT_TARGET\"" cmd-line
  s\" CACHE=\"${NNT_CACHE:-/tmp/nnt-gentoo-cache}\"" cmd-line
  s\" IDX=\"$CACHE/gentoo-Packages\"" cmd-line
  s\" [ -f \"$IDX\" ] || { echo \"gentoo: no binhost index (run nnt update)\" >&2; exit 1; }" cmd-line
  s" row=$(" cmd-add
  append-awk-lookup
  s" )" cmd-line
  s\" [ -n \"$row\" ] || { echo \"gentoo: package '$ITEM' not found\" >&2; exit 1; }" cmd-line
  s\" ver=$(printf '%s' \"$row\" | cut -d'|' -f1)" cmd-line
  s\" uri=$(printf '%s' \"$row\" | cut -d'|' -f3)" cmd-line
  s\" [ -n \"$uri\" ] || { echo \"gentoo: missing URI for '$ITEM'\" >&2; exit 1; }" cmd-line
  s\" mkdir -p \"$CACHE/distfiles\" \"$NNT_STAGE\"" cmd-line
  s\" dst=\"$CACHE/distfiles/$(basename \"$uri\")\"" cmd-line
  s\" echo \"PROG 35 downloading $(basename \"$uri\")\"" cmd-line
  s\" if [ ! -f \"$dst\" ]; then curl -fsSL --max-time 600 -o \"$dst.part\" \"$uri\" || wget -q -O \"$dst.part\" \"$uri\"; mv \"$dst.part\" \"$dst\"; fi" cmd-line
  s\" echo \"PROG 75 extracting $ITEM\"" cmd-line
  append-unpack
  s\" unpack_pkg \"$dst\"" cmd-line
  s\" echo \"META ver=$ver\"" cmd-line
  cmd-exec
  dup 0<> if s" binpkg install failed" rot die then
  drop
  100 s" done" emit-prog
  0 (bye) ;

: do-install ( -- )
  s" NNT_TARGET" getenv
  dup 0= if 2drop s" NNT_TARGET is not set" 1 die then
  s" NNT_STAGE" getenv
  dup 0= if 2drop s" NNT_STAGE is not set" 1 die then
  2drop
  2dup is-ebuild? if 2drop run-ebuild exit then
  2dup is-binpkg? if 2drop run-binpkg exit then
  2drop run-atom ;

: main ( -- )
  s" NNT_ACTION" getenv
  dup 0= if 2drop s" NNT_ACTION is not set" 1 die then
  2dup s" info" str= if 2drop do-info then
  2dup s" update" str= if 2drop do-update then
  2dup s" resolve" str= if 2drop do-resolve then
  2dup s" install" str= if 2drop do-install then
  2dup s" build" str= if 2drop do-install then
  2dup s" outdated" str= if 2drop 2 (bye) then
  s" gentoo: unsupported action '" stderr write-file drop
  stderr write-file drop
  s" '" stderr write-line drop
  stdout flush-file drop
  1 (bye) ;

main
