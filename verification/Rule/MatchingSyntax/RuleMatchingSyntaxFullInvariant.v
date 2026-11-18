From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Pure.PureFormulas
  Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.RuleGuard
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxProjections
  Rule.MatchingSyntax.RuleMatchingSyntaxProjectionProof.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.
Module P := RuleMatchingSyntaxProjections.
Module PP := RuleMatchingSyntaxProjectionProof.

(** * Инварианты образов полного сопоставителя

    Предикаты [L] и [E] независимо ограничивают логические и
    eigen-переменные в термах; [BVar] они не ограничивают. Для хранилища
    проверяются видимые значения, а не ключи. Связанные имена допускаются
    в субъекте, но не могут попасть в runtime-образ. *)
Fixpoint term_good {B} (L E : variable -> Prop) (t : term B) : Prop :=
  match t with
  | LVar x => L x
  | EVar x => E x
  | BVar _ | Cst _ => True
  | Con a b => term_good L E a /\ term_good L E b
  end.

(** Значение каждой видимой записи удовлетворяет ограничениям [L] и [E];
    ключ записи ими не ограничен. *)
Definition store_good L E (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t -> term_good L E t.

(** Успешное преобразование в runtime сохраняет ограничения всех имён. *)
Lemma term_to_runtime_good : forall B (t : term B) r L E,
  S.term_to_runtime t = Some r ->
  term_good L E t -> term_good L E r.
Proof.
  intros B t; induction t; intros r L E Conv Good;
    cbn [S.term_to_runtime term_good] in *; try discriminate;
    try (inversion Conv; subst; exact Good).
  destruct (S.term_to_runtime t1) eqn:A; try discriminate.
  destruct (S.term_to_runtime t2) eqn:B0; try discriminate.
  inversion Conv; subst. destruct Good. split; eauto.
Qed.

(** Корректное отображение имён сохраняет корректность при подъёме
    под квантор и под телескоп любой длины. *)
Lemma lift_term_env_wf : forall B C (env : B -> term C) n level,
  (forall b, PureFormulas.formula_term_wf n level (env b)) ->
  forall b, PureFormulas.formula_term_wf n level
    (RulePreparation.lift_term_env env b).
Proof.
  intros B C env n level H [b|]; cbn [RulePreparation.lift_term_env].
  - apply (proj2 (RuleGuard.guard_rename_term_wf C (option C)
      (env b) (@Some C) n level)). apply H.
  - exact I.
Qed.

(** Последовательное поднятие через телескоп сохраняет корректность. *)
Lemma binders_term_env_wf : forall k B C (env : B -> term C) n level,
  (forall b, PureFormulas.formula_term_wf n level (env b)) ->
  forall b, PureFormulas.formula_term_wf n level
    (RulePreparation.binders_term_env k env b).
Proof.
  induction k as [|k IH]; intros B C env n level H b;
    cbn [RulePreparation.binders_term_env].
  - apply H.
  - apply lift_term_env_wf. apply IH. exact H.
Qed.

(** Подстановка корректных образов связанных имён сохраняет проверку терма. *)
Lemma subst_binders_term_wf : forall B C (env : B -> term C) n level t,
  (forall b, PureFormulas.formula_term_wf n level (env b)) ->
  PureFormulas.formula_term_wf n level t ->
  PureFormulas.formula_term_wf n level (RulePreparation.subst_binders_term env t).
Proof.
  intros B C env n level t; induction t; cbn
    [RulePreparation.subst_binders_term PureFormulas.formula_term_wf];
    intros Env W; eauto.
  destruct W. split; eauto.
Qed.

(** Закрытие корректно под всеми внутренними связующими операторами. *)
Lemma subst_binders_formulas_wf :
  (forall B (g : RF.goal B) C (env : B -> term C) n level,
    (forall b, PureFormulas.formula_term_wf n level (env b)) ->
    RF.goal_wf n level g ->
    RF.goal_wf n level (RulePreparation.subst_binders_goal env g)) /\
  (forall B (d : RF.clause B) C (env : B -> term C) n level,
    (forall b, PureFormulas.formula_term_wf n level (env b)) ->
    RF.clause_wf n level d ->
    RF.clause_wf n level (RulePreparation.subst_binders_clause env d)).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [RF.goal_wf RF.clause_wf RulePreparation.subst_binders_goal
         RulePreparation.subst_binders_clause] in *;
    intuition eauto using subst_binders_term_wf, lift_term_env_wf,
      binders_term_env_wf.
Qed.

(** Переименование только связанных имён не меняет проверку логических
    и eigen-имён. *)
Lemma rename_term_good : forall B C (t : term B) (f : B -> C) L E,
  term_good L E t ->
  term_good L E (RuleGuard.guard_rename_term f t).
Proof.
  intros B C t; induction t; intros f L E H; simpl in *; auto.
  destruct H. split; auto.
Qed.

(** Поднятие отображения сохраняет ограничения на имена его образов. *)
Lemma lift_term_env_good : forall B C (env : B -> term C) L E,
  (forall b, term_good L E (env b)) ->
  forall b, term_good L E (RulePreparation.lift_term_env env b).
Proof.
  intros B C env L E H [b|]; simpl; auto using rename_term_good.
Qed.

(** Поднятие ограничений через телескоп. *)
Lemma binders_term_env_good : forall k B C (env : B -> term C) L E,
  (forall b, term_good L E (env b)) ->
  forall b, term_good L E (RulePreparation.binders_term_env k env b).
Proof.
  induction k; intros B C env L E H b; simpl; auto.
  apply lift_term_env_good. apply IHk. exact H.
Qed.

(** Подстановка связанных имён сохраняет ограничения терма. *)
Lemma subst_binders_term_good : forall B C (env : B -> term C) t L E,
  (forall b, term_good L E (env b)) -> term_good L E t ->
  term_good L E (RulePreparation.subst_binders_term env t).
Proof.
  intros B C env t; induction t; intros L E Env H; simpl in *; eauto.
  destruct H. split; eauto.
Qed.

(** Ограничения на имена распространяются на все компоненты формулы,
    включая вложенный телескоп и программную часть правила. *)
Fixpoint goal_good {B} L E (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ t => term_good L E t
  | RF.GEq a b => term_good L E a /\ term_good L E b
  | RF.GTrue | RF.GFalse => True
  | RF.GAnd a b | RF.GOr a b => goal_good L E a /\ goal_good L E b
  | RF.GExists a | RF.GForall a => goal_good L E a
  | RF.GImplies d a => clause_good L E d /\ goal_good L E a
  | RF.GRule q _ a d k =>
      goal_good L E q /\ goal_good L E a /\
      clause_good L E d /\ goal_good L E k
  end
with clause_good {B} L E (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ t => term_good L E t
  | RF.DImplies g _ t => goal_good L E g /\ term_good L E t
  | RF.DForall d => clause_good L E d
  | RF.DAnd a b => clause_good L E a /\ clause_good L E b
  end.

(** Сохранение ограничений при закрытии произвольной формулы. *)
Lemma subst_binders_formulas_good :
  (forall B (g : RF.goal B) C (env : B -> term C) L E,
    (forall b, term_good L E (env b)) -> goal_good L E g ->
    goal_good L E (RulePreparation.subst_binders_goal env g)) /\
  (forall B (d : RF.clause B) C (env : B -> term C) L E,
    (forall b, term_good L E (env b)) -> clause_good L E d ->
    clause_good L E (RulePreparation.subst_binders_clause env d)).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [goal_good clause_good RulePreparation.subst_binders_goal
         RulePreparation.subst_binders_clause] in *;
    intuition eauto using subst_binders_term_good, lift_term_env_good,
      binders_term_env_good.
Qed.

(** Пустое раскрытие остаётся пустым под квантором. *)
Lemma option_opening_none : forall B (op : S.opening B),
  (forall b, op b = None) ->
  forall b, S.option_opening op b = None.
Proof. intros B op H [b|]; simpl; auto. Qed.

(** Термовый шаг добавляет только runtime-подтерм правой стороны;
    связанные имена не превращаются в захватываемые образы. *)
Lemma match_term_full_good : forall B (a : term B) beq xs b s out L E,
  S.match_term_full beq xs a b s = Some out ->
  term_good L E b -> store_good L E s -> store_good L E out.
Proof.
  intros B a; induction a as [x|x|z|c|a IHa d IHd];
    intros beq xs b s out L E Run Good Store;
    cbn [S.match_term_full] in Run.
  - destruct (in_dec variable_eq_dec x xs).
    + destruct (StoreImpl.lookup x s) as [old|] eqn:Old;
        destruct (S.term_to_runtime b) as [r|] eqn:Conv; try discriminate.
      * destruct (runtime_term_eq_dec old r); try discriminate.
        inversion Run; subst; exact Store.
      * inversion Run; subst out. intros y t Lookup.
        destruct (variable_eq_dec y x) as [->|Ne].
        -- rewrite StoreImpl.lookup_set_eq in Lookup. inversion Lookup; subst.
           eapply term_to_runtime_good; eauto.
        -- rewrite StoreImpl.lookup_set_neq in Lookup by exact Ne.
           eapply Store; eauto.
    + destruct b; try discriminate.
      destruct (variable_eq_dec x v); try discriminate.
      inversion Run; subst; exact Store.
  - destruct b; try discriminate.
    destruct (variable_eq_dec x v); try discriminate.
    inversion Run; subst; exact Store.
  - destruct b; try discriminate.
    destruct (beq z b); try discriminate.
    inversion Run; subst; exact Store.
  - destruct b; try discriminate.
    destruct (Nat.eq_dec c n); try discriminate.
    inversion Run; subst; exact Store.
  - destruct b; try discriminate.
    destruct (S.match_term_full beq xs a b1 s) as [mid|] eqn:First;
      try discriminate.
    simpl in Good. destruct Good as [G1 G2].
    eapply IHd; [exact Run|exact G2|].
    eapply IHa; eauto.
Qed.

(** Обход зависимой пары сохраняет инвариант хранилища, если правая
    формула удовлетворяет ограничениям. Пустое раскрытие поднимается под
    все внутренние связующие операторы, включая произвольный телескоп. *)
Lemma pair_good :
  (forall B (p : S.gpair B) op beq xs s out L E,
    (forall b, op b = None) ->
    S.match_gpair op beq xs p s = Some out ->
    goal_good L E (P.right_goal p) ->
    store_good L E s -> store_good L E out) /\
  (forall B (p : S.cpair B) op beq xs s out L E,
    (forall b, op b = None) ->
    S.match_cpair op beq xs p s = Some out ->
    clause_good L E (P.right_clause p) ->
    store_good L E s -> store_good L E out).
Proof.
  assert (Both : forall B,
    (forall (p : S.gpair B) op beq xs s out L E,
      (forall b, op b = None) ->
      S.match_gpair op beq xs p s = Some out ->
      goal_good L E (P.right_goal p) ->
      store_good L E s -> store_good L E out) /\
    (forall (p : S.cpair B) op beq xs s out L E,
      (forall b, op b = None) ->
      S.match_cpair op beq xs p s = Some out ->
      clause_good L E (P.right_clause p) ->
      store_good L E s -> store_good L E out)).
  2: { split; intros; [eapply (proj1 (Both B))|eapply (proj2 (Both B))];
       eassumption. }
  apply S.gpair_cpair_mutual_ind; intros;
    cbn [S.match_gpair S.match_cpair P.right_goal P.right_clause
         goal_good clause_good] in *.
  all: try match goal with
  | H : context [if Nat.eq_dec ?a ?b then _ else _] |- _ =>
      destruct (Nat.eq_dec a b); cbn in H; try discriminate
  end.
  all: repeat match goal with
  | H : context [match ?f with Some _ => _ | None => None end] |- _ =>
      destruct f eqn:?; cbn in H; try discriminate
  end.
  all: try match goal with H : Some _ = Some _ |- _ => inversion H; subst end.
  all: try solve [assumption].
  all: try match goal with H : forall b, ?op b = None |- _ =>
    repeat rewrite (RulePreparation.reveal_term_none _ op H) in *
  end.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try solve [eauto 12 using match_term_full_good, option_opening_none,
    RulePreparation.binders_opening_none, RulePreparation.reveal_term_none].
Qed.

(** Закрытый полный сопоставитель сохраняет ограничения имён в образах. *)
Lemma match_closed_goal_good : forall xs (a b : RF.goal Empty_set) s out L E,
  S.match_goal_full closed_environment RulePreparation.empty_binder_eq
    xs a b s = Some out ->
  goal_good L E b -> store_good L E s -> store_good L E out.
Proof.
  intros xs a b s out L E Run Good Store.
  unfold S.match_goal_full in Run.
  destruct (S.build_gpair a b) as [p|] eqn:Build; try discriminate.
  destruct (proj1 PP.build_projects_conj_independent Empty_set a b p Build)
    as [_ Right].
  eapply (proj1 pair_good Empty_set p); eauto.
  - intros b0; destruct b0.
  - now rewrite Right.
Qed.

(** Формульная проверка совпадает с общим инвариантом идентификаторов
    и уровней, независимо от типа связанных имён. *)
Lemma term_good_wf : forall B (t : term B) n level,
  term_good (fun x => fst x < n /\ snd x <= level)
    (fun x => fst x < n /\ snd x <= level) t <->
  PureFormulas.formula_term_wf n level t.
Proof.
  intros B t; induction t; intros; simpl; try tauto.
  rewrite IHt1, IHt2. tauto.
Qed.

(** Эквивалентность распространяется на все цели и программные формулы. *)
Lemma formula_good_wf :
  (forall B (g : RF.goal B) n level,
    goal_good (fun x => fst x < n /\ snd x <= level)
      (fun x => fst x < n /\ snd x <= level) g <->
    RF.goal_wf n level g) /\
  (forall B (d : RF.clause B) n level,
    clause_good (fun x => fst x < n /\ snd x <= level)
      (fun x => fst x < n /\ snd x <= level) d <->
    RF.clause_wf n level d).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [goal_good clause_good RF.goal_wf RF.clause_wf];
    rewrite ?term_good_wf; firstorder.
Qed.

(** Runtime-проверка совпадает с проверкой формульного терма. *)
Lemma runtime_formula_wf : forall n level (t : runtime_term),
  PureFormulas.formula_term_wf n level t <->
  PureFormulas.runtime_wf n level t.
Proof.
  intros n level t; induction t as [x|x|b|c|a IHa b IHb];
    simpl.
  - split.
    + intros [B L]; split.
      * intros i Hi. simpl in Hi. destruct Hi as [E|[]]. subst; exact B.
      * exact L.
    + intros [B L]; split; [apply (B (fst x))|exact L]; simpl; auto.
  - split.
    + intros [B L]; split.
      * intros i Hi. simpl in Hi. destruct Hi as [E|[]]. subst; exact B.
      * exact L.
    + intros [B L]; split; [apply (B (fst x))|exact L]; simpl; auto.
  - destruct b.
  - split; [intros _; split|intros _]; auto.
    intros i Hi. simpl in Hi. destruct Hi.
    exact I.
  - split.
    + intros [Wa Wb]. split.
      * apply (proj2 (ids_below_pair n a b)).
        split; [apply (proj1 IHa)|apply (proj1 IHb)]; auto.
      * split; [apply (proj1 IHa)|apply (proj1 IHb)]; auto.
    + intros [B [Sa Sb]].
      destruct (proj1 (ids_below_pair n a b) B) as [Ba Bb].
      split; [apply (proj2 IHa)|apply (proj2 IHb)]; split; auto.
Qed.
