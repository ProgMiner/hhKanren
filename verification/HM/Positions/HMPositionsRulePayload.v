From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Синхронизированный синтаксис достижимого [let]-правила *)

(** Поля открытого правила используют общие связанные имена:
    выражение и среда запроса повторяются в посылке, а продолжение добавляет
    ключ к той же среде. Типовой слот запроса и связанный параметр посылки
    и заключения синтаксически различны; их связь устанавливается при
    сопоставлении, а не задаётся буквальным совпадением.
    Число связующих проверяется зависимым сопоставлением, без отождествления
    типов связующих и без равенства окружений. *)
Definition hm_complete_let_payload {B}
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) : Prop :=
  match n as count return RF.goal (RF.binders count B) ->
      RF.clause (RF.binders count B) -> Prop with
  | 1 => fun premise conclusion =>
      exists expr names slot key body result : B,
        q = typeof (BVar expr) (BVar names) (BVar slot) /\
        premise = typeof (BVar (Some expr)) (BVar (Some names)) (BVar None) /\
        conclusion = binding_fact (BVar (Some key)) (BVar None) /\
        k = typeof (BVar body) (hcons (BVar key) (BVar names)) (BVar result)
  | _ => fun _ _ => False
  end a d.

(** Запрос синхронизированного правила является атомом типизации. *)
Lemma hm_complete_payload_query :
    forall B (q : RF.goal B) n a d k,
    hm_complete_let_payload q n a d k ->
    exists x, q = RF.GAtom hm_typeof x.
Proof.
  intros B q [|[|n]] a d k Payload; cbn [hm_complete_let_payload] in Payload;
    try contradiction.
  destruct Payload as (expr & names & slot & key & body & result & Q & _).
  subst q. eexists. reflexivity.
Qed.

(** Продолжение синхронизированного правила также является атомом. *)
Lemma hm_complete_payload_continuation :
    forall B (q : RF.goal B) n a d k,
    hm_complete_let_payload q n a d k ->
    exists x, k = RF.GAtom hm_typeof x.
Proof.
  intros B q [|[|n]] a d k Payload; cbn [hm_complete_let_payload] in Payload;
    try contradiction.
  destruct Payload as (expr & names & slot & key & body & result & _ & _ & _ & K).
  subst k. eexists. reflexivity.
Qed.
