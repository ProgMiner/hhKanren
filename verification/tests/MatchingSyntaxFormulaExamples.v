From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Matching.Matching Rule.MatchingSyntax.RuleMatchingSyntax Rule.MatchingSyntax.RuleMatchingSyntaxSoundness Rule.MatchingSyntax.RuleMatchingSyntaxExtends Rule.MatchingSyntax.RuleMatchingSyntaxProjections
  Rule.RuleFormulas.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.
Module M := Matching.

Require Import Rule.MatchingSyntax.RuleMatchingSyntaxFormulas.
(** ** Контрпример к «σ до раскрытия»

    Если [env b = LVar x], [bindable = [x]], [g = GAtom 0 (BVar b)] и
    [h = GAtom 0 (Cst 0)], то [match_goal_full] успешно связывает [x ↦ Cst 0]
    (после раскрытия [BVar b] в [LVar x]). При этом применение σ до раскрытия
    даёт [LVar x] слева и [Cst 0] справа — несовпадение. Ниже формально
    показан успех сопоставления; несовпадение видно вычислением выражений. *)
Definition ce_env : environment (option Empty_set) :=
  fun b => match b with None => LVar (0,0) | Some e => match e with end end.

(** Разрешимое равенство единственного имени окружения примера. *)
Definition ce_beq : S.eq_dec (option Empty_set) :=
  S.option_eq_dec (fun e : Empty_set => match e with end).

(** Успех сопоставления в контрпримере. *)
Lemma ce_match_succeeds :
  exists out, S.match_goal_full ce_env ce_beq [(0,0)]
    (RF.GAtom 0 (BVar None) : RF.goal (option Empty_set))
    (RF.GAtom 0 (Cst 0) : RF.goal (option Empty_set))
    StoreImpl.empty = Some out.
Proof.
  unfold S.match_goal_full, S.build_gpair, S.match_gpair, S.env_opening,
         ce_env, ce_beq.
  cbn. rewrite StoreImpl.lookup_empty.
  exists (StoreImpl.set (0,0) (Cst 0) StoreImpl.empty). reflexivity.
Qed.

