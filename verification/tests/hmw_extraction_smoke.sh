#!/bin/sh
set -eu

# Запускать из verification после make tests.
work=$(mktemp -d ./hmw-extraction.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT HUP INT TERM
(
  cd "$work"
  printf '%s\n' \
    'From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.' \
    'Require Import tests.HMWExamples.' \
    'Extraction Language OCaml.' \
    'Set Extraction Output Directory ".".' \
    'Extraction "hmw.ml" hm_w_identity_application_smoke.' > Extract.v
  coqc -Q .. '' Extract.v
  printf '%s\n' \
    'let () =' \
    '  if not Hmw.hm_w_identity_application_smoke then' \
    '    failwith "W: expected Some TInt for (fun x -> x) 0";' \
    '  print_endline "W extraction smoke: ok"' > smoke.ml
  # Один и тот же шаблон BVar встречается и в полиморфном коде. Заменяем
  # только ветви, которые OCaml уже распознал как недостижимые, и заново
  # проверяем недостижимость с помощью шаблонов-опровержений.
  ocamlc -c hmw.mli
  python3 ../extraction/ocaml_refutations.py hmw.ml
  ocamlc -warn-error +56 -o smoke hmw.mli hmw.ml smoke.ml
  ./smoke
)
