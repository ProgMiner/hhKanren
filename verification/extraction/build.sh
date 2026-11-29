#!/bin/sh
set -eu

# Run from verification after building the requested entry-point modules.
case ${1:-rule} in
  w) specification=ExtractW.v; entry=main_w.ml; output=hmw ;;
  rule) specification=Extract.v; entry=main.ml; output=hhkanren ;;
  *) printf '%s\n' 'usage: sh extraction/build.sh [w|rule]' >&2; exit 2 ;;
esac
work=$(mktemp -d ./.extracted-build.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT HUP INT TERM
cp "extraction/$specification" extraction/hhkanren.ml "extraction/$entry" "$work/"
rc=0
(
  cd "$work"
  coqc -Q .. '' "$specification"
) > "$work/extraction.log" 2>&1 || rc=$?
if test "$rc" -ne 0; then
  warning=$(sed -n '/Monolithic Extraction cannot deal with this situation/p' \
    "$work/extraction.log")
  if test "$output" != hhkanren || test -z "$warning"; then
    sed -n '1,120p' "$work/extraction.log" >&2
    exit "$rc"
  fi
  # Rocq 9.1 cannot flatten aliases of compiled libraries in its OCaml
  # backend. Recompile a snapshot with canonical qualifiers, no replacements
  # for definitions or proofs and no foreign realizations.
  snapshot="$work/canonical"
  mkdir "$snapshot"
  python3 extraction/canonical_snapshot.py "$snapshot"
  cp "$work/$specification" "$snapshot/"
  (
    cd "$snapshot"
    env -u MAKEFLAGS make -j"${HHEXTRACT_JOBS:-8}" \
      HM/Program/HMProgramExecution.vo HM/W/HMWExecution.vo &&
    python3 ../../extraction/canonical_snapshot.py --confirm . &&
    coqc -Q . '' "$specification"
  ) > "$work/canonical.log" 2>&1 || {
    rc=$?
    tail -80 "$work/canonical.log" >&2
    exit "$rc"
  }
  diagnostics=$(sed -n '/Warning:/p' "$work/canonical.log")
  if test -n "$diagnostics"; then
    printf '%s\n' "$diagnostics" >&2
    exit 1
  fi
  sed -n '/^Rocq bindings verified for /p' "$work/canonical.log"
  cp "$snapshot/hhkernel.ml" "$snapshot/hhkernel.mli" "$work/"
elif test -s "$work/extraction.log"; then
  sed -n '1,120p' "$work/extraction.log" >&2
  exit 1
fi
(
  cd "$work"
  ocamlc -c hhkernel.mli
  python3 ../extraction/ocaml_refutations.py hhkernel.ml
  ocamlc -warn-error +56 -o "$output" \
    hhkernel.mli hhkernel.ml hhkanren.ml "$entry"
)
mkdir -p ".extracted/$output-ocaml"
for file in hhkernel.ml hhkernel.mli; do
  mv "$work/$file" ".extracted/$output-ocaml/$file"
done
mv "$work/$output" ".extracted/$output"
printf 'Extracted CLI: .extracted/%s\n' "$output"
