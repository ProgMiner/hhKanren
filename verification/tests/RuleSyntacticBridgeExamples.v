From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Pure.Uniform.PureUniformLemmaReuse.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module PU := PureUniform.
Module PF := PureFormulas.

Require Import tests.RuleSyntacticReductionAlternative.

(** КОНТРПРИМЕР к наивной форме pass_cons (условие «не глубокая
    дорожка» на [c]): при [qs = [y]] и [c = None] (условие
    [c <> RF.binders_outer 1 None] выполнено) левая часть равна [w], правая —
    [theta y]. Вычисления проверены [reflexivity]. Значит нужно
    условие Some-головности позиции. *)
Example env_tele_pass_cons_naive_false_l : forall theta (y : variable)
    B (e : environment B) (w : runtime_term),
  env_tele theta [y] (extend_environment w e)
    (binders_opt_back 1 (Some (@None B))) = w.
Proof. intros. reflexivity. Qed.

(** Правая часть наивной формулы возвращает значение переменной слоя. *)
Example env_tele_pass_cons_naive_false_r : forall theta (y : variable)
    B (e : environment B),
  env_tele theta [y] e (@None B) = theta y.
Proof. intros. reflexivity. Qed.

(** КОНТРПРИМЕР к прозрачности с условием Some-головности: [qs = [y]],
    [P = Some None] — это w-дорожка самого расширения. Вычисления
    доказаны [reflexivity]. Значит нужно условие отличия от глубокой
    дорожки [RF.binders_outer (length qs) None]. *)
Example env_tele_transparent_headed_false_l : forall theta (y : variable),
  env_tele theta [y] (extend_environment (Cst 0) closed_environment)
    (@Some (option Empty_set) (@None Empty_set)) = Cst 0.
Proof. intros. reflexivity. Qed.

(** Другое значение расширения меняет ту же позицию глубокой дорожки. *)
Example env_tele_transparent_headed_false_r : forall theta (y : variable),
  env_tele theta [y] (extend_environment (Cst 1) closed_environment)
    (@Some (option Empty_set) (@None Empty_set)) = Cst 1.
Proof. intros. reflexivity. Qed.

(** Двухслойный пример: для различных [x1] и [x2], тождественной
    подстановки и постоянного окружения раскрытие закрытого терма
    возвращает обе логические переменные и значение связанной позиции.
    Равенство доказывается вычислением с разбором равенства переменных;
    само по себе оно не заменяет общей леммы ниже. *)
Lemma env_tele_head_two_correct : forall (x1 x2 : variable) (b : nat),
  x1 <> x2 ->
  apply_bound_env (env_tele (fun v => LVar v) [x1; x2] (fun b0 : nat => Cst 100))
    (tele_head [x1; x2]
      (Con (LVar x1) (Con (LVar x2) (BVar b))))
  = Con (LVar x1) (Con (LVar x2) (Cst 100)).
Proof.
  intros x1 x2 b Ne.
  cbn [tele_head env_tele RD.closeTerm Terms.term_fold sh_iter ms_iter
    binders_opt_back
    apply_bound_env length].
  destruct (variable_eq_dec x1 x2) as [E1a|E1a]; try congruence.
  destruct (variable_eq_dec x2 x1) as [E1b|E1b]; try congruence.
  destruct (variable_eq_dec x1 x1) as [_|E1c]; try congruence.
  destruct (variable_eq_dec x2 x2) as [_|E1d]; try congruence.
  cbn [tele_head env_tele RD.closeTerm Terms.term_fold sh_iter ms_iter
    binders_opt_back
    apply_bound_env length].
  destruct (variable_eq_dec x1 x2) as [E2a|E2a]; try congruence.
  destruct (variable_eq_dec x2 x1) as [E2b|E2b]; try congruence.
  destruct (variable_eq_dec x1 x1) as [_|E2c]; try congruence.
  destruct (variable_eq_dec x2 x2) as [_|E2d]; try congruence.
  cbn [tele_head env_tele RD.closeTerm Terms.term_fold sh_iter ms_iter
    binders_opt_back
    apply_bound_env length].
  destruct (variable_eq_dec x1 x2) as [E3a|E3a]; try congruence.
  destruct (variable_eq_dec x2 x1) as [E3b|E3b]; try congruence.
  destruct (variable_eq_dec x1 x1) as [_|E3c]; try congruence.
  destruct (variable_eq_dec x2 x2) as [_|E3d]; try congruence.
  reflexivity.
Qed.
