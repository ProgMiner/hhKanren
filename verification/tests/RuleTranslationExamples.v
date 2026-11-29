From Stdlib Require Import List Lia Setoid.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsCore.
Require Rule.RuleFormulas Rule.RuleGuard.

Module RF := RuleFormulas.
Module RG := RuleGuard.

Require Import Rule.RuleTranslation.

(** ** Примеры компиляции *)

(** Rule с нулевым числом имён: закон совпадает с охраной посылки вокруг
    заключения, кванторы не добавляются. *)
Example translate_rule_zero_binders : forall b : nat,
  translate_goal
    (RF.GRule RF.GTrue 0 (RF.GEq (BVar b) (BVar b))
       (RF.DAtom 5 (BVar b)) RF.GTrue) =
  PureFormulas.GAnd PureFormulas.GTrue
    (PureFormulas.GImplies
      (PureFormulas.DImplies
        (PureFormulas.GEq (BVar b) (BVar b)) 5 (BVar b))
      PureFormulas.GTrue).
Proof. intros; reflexivity. Qed.

(** Вложенный rule внутри посылки внешнего rule компилируется той же
    структурной рекурсией; внешний квантор связывает имя [None] посылки и
    заключения, а внутреннее правило остаётся конъюнкцией с импликацией
    внутри охраны. *)
Example translate_rule_nested : forall b : option nat,
  translate_goal
    (RF.GRule RF.GTrue 1
       (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 7 (BVar b)) RF.GTrue)
       (RF.DAtom 9 (BVar None))
       RF.GTrue) =
  PureFormulas.GAnd PureFormulas.GTrue
    (PureFormulas.GImplies
      (PureFormulas.DForall
        (PureFormulas.DImplies
          (PureFormulas.GAnd PureFormulas.GTrue
            (PureFormulas.GImplies
              (PureFormulas.DImplies PureFormulas.GTrue 7 (BVar b))
              PureFormulas.GTrue))
          9 (BVar None)))
      PureFormulas.GTrue).
Proof. intros; reflexivity. Qed.

