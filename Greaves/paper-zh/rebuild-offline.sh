#!/usr/bin/env bash
# Offline private XeLaTeX build for the Greaves drafts. No global TeX changes.
set -euo pipefail
if [[ $# != 3 ]]; then
    printf 'Usage: %s SOURCE_DIR MAIN_TEX OUTPUT_DIR\n' "$0" >&2
    exit 64
fi
root=$(dirname "$(readlink -f "$0")")
src=$(readlink -f "$1")
main=$2
out=$(realpath -m "$3")
dist=$(realpath -m "$(kpsewhich -var-value=TEXMFDIST)")
case "$main" in ""|*/*|.*) echo "Use a .tex basename as MAIN_TEX" >&2; exit 64;; esac
[[ "$main" == *.tex && -f "$src/$main" ]] || { echo "Source .tex file not found" >&2; exit 66; }
[[ "$out" != "$src" && "$out/" != "$src/"* ]] || { echo "Do not build inside the original source tree" >&2; exit 64; }
case "$root$out" in *:*) echo "Choose paths without a kpathsea separator ':'" >&2; exit 64;; esac
[[ ! -e "$out" ]] || { echo "Use a new OUTPUT_DIR to preserve previous logs and files" >&2; exit 73; }
mkdir -p "$out"
rt="$out/.private-tex"
mkdir -p "$rt"/{fmt,tex/generic/config,fonts/map/pdftex,texmf-home,texmf-config,texmf-var,texmf-cache,fonts-generated}
cp "$dist/tex/generic/config/language.us" "$rt/tex/generic/config/language.dat"
cat "$dist/fonts/map/dvips/amsfonts/"{cm,cmextra,latxfont,symbols,euler}.map > "$rt/fonts/map/pdftex/pdftex.map"
# Do not use !!: the packaged ls-R points to a missing system var tree here.
site=$(kpsewhich -var-value=TEXMFDEBIAN)
if [[ -d /usr/share/texmf ]] && [[ ! -d "$site" ]]; then site=/usr/share/texmf; fi
export TEXMF="{$rt,$dist,$site}" TEXFORMATS="$rt/fmt" TEXMFHOME="$rt/texmf-home"
export TEXMFCONFIG="$rt/texmf-config" TEXMFVAR="$rt/texmf-var"
export TEXMFCACHE="$rt/texmf-cache" VARTEXFONTS="$rt/fonts-generated"
mkdir -p "$rt/fontconfig-cache"
export OPENTYPEFONTS="$site/fonts/opentype//:$dist/fonts/opentype//:"
export XDG_CACHE_HOME="$rt/fontconfig-cache"
unset TEXMFOUTPUT
export LC_ALL=C
xelatex --version > "$out/tex-version.txt"
(
    cd "$rt/fmt"
    xetex -ini -progname=xelatex -jobname=xelatex -etex -halt-on-error \
        -interaction=nonstopmode -no-shell-escape xelatex.ini \
        > "$out/format-init.stdout.log" 2>&1
)
cp "$src"/*.tex "$out/"
(
    cd "$out"
    sha256sum -- *.tex > input-tex.sha256
    for pass in 1 2 3; do
        set +e
        xelatex -halt-on-error -interaction=nonstopmode -no-shell-escape \
            -no-mktex=pk -file-line-error -recorder "$main" > "pass-$pass.stdout.log" 2>&1
        code=$?
        set -e
        printf '%d\n' "$code" > "pass-$pass.exit-code"
        [[ "$code" == 0 ]] || { tail -60 "pass-$pass.stdout.log" >&2; exit "$code"; }
        for ext in aux out; do
            if [[ -f "${main%.tex}.$ext" ]]; then
                sha256sum "${main%.tex}.$ext"
            fi
        done > "pass-$pass.crossref.sha256"
    done
    diff -u pass-2.crossref.sha256 pass-3.crossref.sha256 > crossref-stability.diff
    grep -Ei 'Reference .* undefined|Citation .* undefined|undefined (references|citations)|multiply[- ]defined|Label\(s\) may have changed|duplicate ignored' \
        pass-3.stdout.log > unresolved-crossrefs.log || test "$?" = 1
    [[ ! -s unresolved-crossrefs.log ]]
    pdfinfo "${main%.tex}.pdf" > pdfinfo.txt
    pdffonts "${main%.tex}.pdf" > pdffonts.txt
    sha256sum "${main%.tex}.pdf" > output-pdf.sha256
)
