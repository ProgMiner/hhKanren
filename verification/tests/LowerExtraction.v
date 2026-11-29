From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require Import Terms Substitution.SubstitutionLower.

(** Извлечение публичного поиска и нормализации для OCaml smoke-теста. *)
Extraction Language OCaml.
Extraction "extracted.ml" term_size normal_form search_lower.
