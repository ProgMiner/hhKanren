From Stdlib Require Import List.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeCodec
  Rule.Reduction.Ranked.RuleReductionRankedTranslation.
Require Rule.RuleFormulas Rule.RuleClosing.

(** * Представление решённых кадров декларативного окружения

    Runtime-терм окружения после подстановки хранит только ключи.
    Схемы хранятся в замыканиях и сопоставляются с каноническими кадрами
    по их помеченному переводу после решения. *)

(** Замыкание схемы содержит буквально атом связывания с закрытием по
    кодам её связанных имён. *)
Definition hm_decl_scheme_frame (names : nat -> variable)
    (key : variable) (s : hm_scheme) : RuleFormulas.closure :=
  {| RuleFormulas.closure_binders := Empty_set;
     RuleFormulas.closure_clause :=
       RuleClosing.close_many (map names (scheme_bound s))
         (binding_fact (Terms.EVar key) (lift_runtime (encode_type names
           (scheme_body s))));
     RuleFormulas.closure_env := closed_environment |}.

(** Порядок кадров совпадает с порядком индексов де Брейна. Здесь не
    предполагается совпадение поддержек: оно является отдельной теоремой. *)
Definition hm_decl_context_representation (names : nat -> variable)
    (g : hm_env) (keys : list variable) (ctx : RuleFormulas.context) : Prop :=
  NoDup keys /\
  length g = length keys /\
  ctx = map (fun p => hm_decl_scheme_frame names (snd p) (fst p))
    (combine g keys).

(** Новый ключ добавляется как ближайший кадр и не совпадает со старыми. *)
Lemma hm_decl_context_representation_cons :
  forall names g keys ctx s key,
  hm_decl_context_representation names g keys ctx ->
  ~ In key keys ->
  hm_decl_context_representation names (s :: g) (key :: keys)
    (hm_decl_scheme_frame names key s :: ctx).
Proof.
  intros names g keys ctx s key [Unique [Length Context]] Fresh.
  unfold hm_decl_context_representation. simpl.
  split; [now constructor|]. split; [now f_equal|now rewrite Context].
Qed.

(** Список ключей экземпляра и преобразованные локальные замыкания должны
    описывать одно и то же окружение HM. Сопоставление схем с индексами
    задаёт порядок ключей. Для семантического моста контексты
    сопоставляются по принадлежности замыканий в обе стороны, а их
    окружения — поточечно; это не правило о порядке поиска. *)
Definition hm_open_context_representation rho (env : runtime_term)
    (local : RuleFormulas.context) gamma keys : Prop :=
  Terms.subst_logical rho env = hm_names keys /\
  exists represented,
    hm_decl_context_representation Cantor.of_nat gamma keys represented /\
    marked_context_pointwise
      (marked_solution_context rho (marked_translate_context local))
      (marked_solution_context hm_open_eigen_leaf
        (marked_translate_context represented)).
