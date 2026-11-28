Require Import Terms Pure.PureFormulas Pure.PureBinding.
Require Rule.RuleFormulas Rule.RuleGuard Rule.RuleInstantiation
  Rule.RuleTranslationSyntax.

Module RF := RuleFormulas.
Module RT := RuleTranslationSyntax.

(** * Открытие и синтаксический перевод Rule

    Открытие проходит через кванторы и охрану закона. Поэтому открытие
    можно выполнить до перевода или после него. *)

(** Открытие проходит через все кванторы телескопа закона с поднятием
    отображения на соответствующую глубину. Индукция по длине телескопа
    использует равенство поднятых отображений на следующем слое. *)
Lemma pure_open_guard_close :
  forall n (B C : Type) (pm : B -> option C) w
    (d : clause (RF.binders n B)),
    pure_open_clause pm w (RT.guard_close n d) =
    RT.guard_close n
      (pure_open_clause (RuleInstantiation.binders_pmap n pm) w d).
Proof.
  intros n. induction n as [|n IH]; intros B C pm w d.
  - reflexivity.
  - cbn [RT.guard_close].
    rewrite IH.
    cbn [pure_open_clause].
    rewrite RuleInstantiation.binders_pmap_succ.
    reflexivity.
Qed.

(** Открытие закона коммутирует с его построением: отображение имён
    поднимается через все кванторы телескопа. Формулировка охватывает
    произвольные чистые посылку и заключение. Случай охраны под внутренним
    квантором использует естественность переименования относительно открытия.
    После раскрытия закона отдельно доказывается коммутирование открытия
    с охраной по индукции по программной формуле. *)
Lemma pure_open_law :
  forall n (B C : Type) (pm : B -> option C) w
    (a : goal (RF.binders n B)) (d : clause (RF.binders n B)),
    pure_open_clause pm w (RT.law n a d) =
    RT.law n
      (pure_open_goal (RuleInstantiation.binders_pmap n pm) w a)
      (pure_open_clause (RuleInstantiation.binders_pmap n pm) w d).
Proof.
  intros n B C pm w a d. unfold RT.law.
  rewrite pure_open_guard_close.
  assert (Guard : forall X (cl : clause X) Y (f : X -> option Y) w0 a0,
    pure_open_clause f w0 (RuleGuard.pure_guard a0 cl) =
    RuleGuard.pure_guard (pure_open_goal f w0 a0) (pure_open_clause f w0 cl)).
  { intros X cl. induction cl as
      [X p t|X g p t|X body IH|X left0 IHd right0 IHe];
      intros Y f w0 a0; simpl.
    - reflexivity.
    - reflexivity.
    - rewrite IH. f_equal. f_equal.
      apply (proj1 pure_open_rename_formulas).
      intros b. simpl. destruct (f b); reflexivity.
    - now rewrite IHd, IHe.
  }
  now rewrite Guard.
Qed.


(** Перевод и типизированное открытие коммутируют одновременно для целей
    и программных формул. Случай [GRule] использует естественность закона,
    включая произвольные вложенные конструкции. Взаимная индукция по
    исходным формулам применяет к этому случаю предыдущую лемму о законе. *)
Lemma pure_open_translate :
  (forall B (g : RF.goal B), forall (C : Type) (pm : B -> option C) w,
    RT.translate_goal (RuleInstantiation.rename_open_goal pm w g) =
    pure_open_goal pm w (RT.translate_goal g)) /\
  (forall B (d : RF.clause B), forall (C : Type) (pm : B -> option C) w,
    RT.translate_clause (RuleInstantiation.rename_open_clause pm w d) =
    pure_open_clause pm w (RT.translate_clause d)).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2, pure_open_law.
  - reflexivity.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
Qed.
