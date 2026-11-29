#!/bin/sh
set -eu

# Запускать из verification; все временные файлы остаются внутри проекта.
work=$(mktemp -d ./lower-extraction.XXXXXXXX)
trap 'rm -rf "$work"' EXIT HUP INT TERM
cp tests/LowerExtraction.v "$work/Extract.v"
cp tests/LowerExtractionSmoke.ml "$work/smoke.ml"
(
  cd "$work"
  coqc -Q .. '' Extract.v
  ocamlc -o smoke extracted.mli extracted.ml smoke.ml
  ./smoke
)
