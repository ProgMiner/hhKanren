From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureSolution Pure.Uniform.PureUniformTransport.
Require Import Pure.Uniform.PureUniformCut.
Require Rule.RuleFormulas Rule.RuleGuard Rule.RuleTranslation
  Rule.Search.RuleSearchBridge.
Require Import Store Streams Substitution.Substitution Substitution.SubstitutionNormal
  Rule.Search.Completeness.RuleSearchCompleteness.
Require Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.
Require Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchPreparation Unification.Unification
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.

Require Export Rule.Reduction.Ranked.RuleReductionRankedSyntax.

(** * Ранговый равномерный вывод для перевода Rule

    Помеченный перевод отличает внешнюю конъюнкцию каждого [GRule] от
    обычной конъюнкции и служебной конъюнкции охраны. Стирание возвращает
    исходный чистый перевод; метки сохраняются и в программных формулах,
    выбранных при обратной цепочке. Переносы ниже сохраняют ранг выбранного
    вывода при указанных условиях на границы, окружения и подстановки.

    Локальный ранговый контракт в конце файла — гипотеза, а не следствие
    одного чистого вывода или прежнего символического инварианта. Его
    широкий вариант в [RuleSearchCompletenessWideLifting] допускает
    независимые границы и вместе с допустимостью matching используется
    в условной семантической полноте. Для каждой scoped-модели [rho],
    при которой истинна соответствующая семантическая секвенция, и при
    остальных предпосылках теоремы получается представляющий её ответ;
    не утверждается один общий ответ для всех [rho] или полнота без
    условий для всех правил. *)

(** Переименование связанных имён сохраняет все метки, включая метки
    внутри программных формул и под произвольным числом кванторов. *)
Fixpoint marked_rename_goal {B C} (f : B -> C) (g : marked_goal B)
    : marked_goal C :=
  (match g in marked_goal X return (X -> C) -> marked_goal C with
  | MGAtom p t => fun f => MGAtom p (RuleGuard.guard_rename_term f t)
  | MGEq a b => fun f => MGEq (RuleGuard.guard_rename_term f a)
      (RuleGuard.guard_rename_term f b)
  | MGTrue => fun _ => MGTrue
  | MGFalse => fun _ => MGFalse
  | MGAnd tag a b => fun f =>
      MGAnd tag (marked_rename_goal f a) (marked_rename_goal f b)
  | MGOr a b => fun f => MGOr (marked_rename_goal f a) (marked_rename_goal f b)
  | MGExists a => fun f => MGExists
      (marked_rename_goal (RuleGuard.guard_lift f) a)
  | MGForall a => fun f => MGForall
      (marked_rename_goal (RuleGuard.guard_lift f) a)
  | MGImplies d a => fun f =>
      MGImplies (marked_rename_clause f d) (marked_rename_goal f a)
  end) f
with marked_rename_clause {B C} (f : B -> C) (d : marked_clause B)
    : marked_clause C :=
  (match d in marked_clause X return (X -> C) -> marked_clause C with
  | MDAtom p t => fun f => MDAtom p (RuleGuard.guard_rename_term f t)
  | MDImplies g p t => fun f =>
      MDImplies (marked_rename_goal f g) p (RuleGuard.guard_rename_term f t)
  | MDForall a => fun f => MDForall
      (marked_rename_clause (RuleGuard.guard_lift f) a)
  | MDAnd a b => fun f =>
      MDAnd (marked_rename_clause f a) (marked_rename_clause f b)
  end) f.

(** Переименование коммутирует со стиранием для обеих категорий. *)
Lemma erase_marked_rename :
  (forall B (g : marked_goal B) C (f : B -> C),
    erase_goal (marked_rename_goal f g) =
      RuleGuard.guard_rename_goal f (erase_goal g)) /\
  (forall B (d : marked_clause B) C (f : B -> C),
    erase_clause (marked_rename_clause f d) =
      RuleGuard.guard_rename_clause f (erase_clause d)).
Proof.
  apply marked_formula_ind; intros; simpl;
    repeat match goal with
    | H : forall C (f : _ -> C), _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Охрана добавляет условие к каждой голове; её служебная конъюнкция
    не является переводом [GRule] и поэтому не помечается. *)
Fixpoint marked_guard {B} (a : marked_goal B) (d : marked_clause B)
    : marked_clause B :=
  (match d in marked_clause X return marked_goal X -> marked_clause X with
  | MDAtom p t => fun a => MDImplies a p t
  | MDImplies b p t => fun a => MDImplies (MGAnd false a b) p t
  | MDForall body => fun a => MDForall (marked_guard
      (marked_rename_goal Some a) body)
  | MDAnd x y => fun a => MDAnd (marked_guard a x) (marked_guard a y)
  end) a.

(** Стирание охраны даёт в точности обычную охрану. *)
Lemma erase_marked_guard : forall B (d : marked_clause B) a,
  erase_clause (marked_guard a d) =
  RuleGuard.pure_guard (erase_goal a) (erase_clause d).
Proof.
  intros B d. induction d; intros a0; simpl;
    try reflexivity.
  - rewrite IHd, (proj1 erase_marked_rename). reflexivity.
  - now rewrite IHd1, IHd2.
Qed.

(** Замыкание телескопа всеобщих кванторов без изменения меток. *)
Fixpoint marked_guard_close {B} (n : nat) :
    marked_clause (RuleFormulas.binders n B) -> marked_clause B :=
  match n with
  | O => fun d => d
  | S n' => fun d => marked_guard_close n' (MDForall d)
  end.

(** Охрана и телескоп образуют помеченный закон rule. *)
Definition marked_law {B} n
    (a : marked_goal (RuleFormulas.binders n B))
    (d : marked_clause (RuleFormulas.binders n B)) : marked_clause B :=
  marked_guard_close n (marked_guard a d).

(** Стирание телескопа совпадает с телескопом исходного перевода. *)
Lemma erase_marked_guard_close : forall B n
    (d : marked_clause (RuleFormulas.binders n B)),
  erase_clause (marked_guard_close n d) =
  RuleTranslation.guard_close n (erase_clause d).
Proof.
  intros B n. induction n as [|n IH]; intros d; simpl; auto.
Qed.

(** Стирание помеченного закона совпадает с исходным законом. *)
Lemma erase_marked_law : forall B n
    (a : marked_goal (RuleFormulas.binders n B))
    (d : marked_clause (RuleFormulas.binders n B)),
  erase_clause (marked_law n a d) =
  RuleTranslation.law n (erase_goal a) (erase_clause d).
Proof.
  intros. unfold marked_law, RuleTranslation.law.
  now rewrite erase_marked_guard_close, erase_marked_guard.
Qed.

(** Композиционный перевод полного языка rule: ровно внешняя конъюнкция
    каждого [GRule] получает метку; запрос, закон и продолжение переводятся
    рекурсивно, включая вложенные rule в телах программных формул. *)
Fixpoint marked_translate_goal {B} (g : RuleFormulas.goal B) : marked_goal B :=
  match g with
  | RuleFormulas.GAtom p t => MGAtom p t
  | RuleFormulas.GEq a b => MGEq a b
  | RuleFormulas.GTrue => MGTrue
  | RuleFormulas.GFalse => MGFalse
  | RuleFormulas.GAnd a b =>
      MGAnd false (marked_translate_goal a) (marked_translate_goal b)
  | RuleFormulas.GOr a b =>
      MGOr (marked_translate_goal a) (marked_translate_goal b)
  | RuleFormulas.GExists a => MGExists (marked_translate_goal a)
  | RuleFormulas.GForall a => MGForall (marked_translate_goal a)
  | RuleFormulas.GImplies d a =>
      MGImplies (marked_translate_clause d) (marked_translate_goal a)
  | RuleFormulas.GRule q n a d k =>
      MGAnd true (marked_translate_goal q)
        (MGImplies (marked_law n (marked_translate_goal a)
          (marked_translate_clause d)) (marked_translate_goal k))
  end
with marked_translate_clause {B} (d : RuleFormulas.clause B)
    : marked_clause B :=
  match d with
  | RuleFormulas.DAtom p t => MDAtom p t
  | RuleFormulas.DImplies g p t => MDImplies (marked_translate_goal g) p t
  | RuleFormulas.DForall d => MDForall (marked_translate_clause d)
  | RuleFormulas.DAnd a b =>
      MDAnd (marked_translate_clause a) (marked_translate_clause b)
  end.

(** Стирание композиционного перевода буквально совпадает с [translate_goal]
    и [translate_clause] для полного расширенного синтаксиса. *)
Theorem erase_marked_translate :
  (forall B (g : RuleFormulas.goal B),
    erase_goal (marked_translate_goal g) = RuleTranslation.translate_goal g) /\
  (forall B (d : RuleFormulas.clause B),
    erase_clause (marked_translate_clause d) = RuleTranslation.translate_clause d).
Proof.
  apply RuleFormulas.formula_mutual_ind; intros;
    cbn [marked_translate_goal marked_translate_clause erase_goal erase_clause
      RuleTranslation.translate_goal RuleTranslation.translate_clause];
    try rewrite erase_marked_law; congruence.
Qed.

(** Перевод замыкания сохраняет лексическое окружение и все метки в теле. *)
Definition marked_translate_closure (c : RuleFormulas.closure) :
    marked_closure :=
  {| marked_binders := RuleFormulas.closure_binders c;
     marked_body := marked_translate_clause (RuleFormulas.closure_clause c);
     marked_env := RuleFormulas.closure_env c |}.

(** Перевод программы сохраняет порядок и кратность её замыканий. *)
Definition marked_translate_context (d : RuleFormulas.context) :
    marked_context := map marked_translate_closure d.

(** Стирание переведённого замыкания даёт обычный перевод замыкания. *)
Lemma erase_marked_translate_closure : forall c,
  erase_closure (marked_translate_closure c) =
  RuleSearchBridge.translate_closure c.
Proof.
  intros [B d e]. unfold erase_closure, marked_translate_closure,
    RuleSearchBridge.translate_closure. simpl.
  rewrite (proj2 erase_marked_translate B d). reflexivity.
Qed.

(** То же совпадение сохраняется для произвольного программного контекста. *)
Lemma erase_marked_translate_context : forall d,
  erase_context (marked_translate_context d) =
  RuleSearchBridge.translate_context d.
Proof.
  intros d. unfold erase_context, marked_translate_context,
    RuleSearchBridge.translate_context. rewrite map_map.
  apply map_ext. apply erase_marked_translate_closure.
Qed.

(** Соответствующие замыкания содержат буквально одну и ту же помеченную
    формулу, а их окружения совпадают поточечно. *)
Inductive marked_closure_pointwise : marked_closure -> marked_closure -> Prop :=
| marked_closure_pointwise_intro : forall B (c : marked_clause B)
    (e e' : environment B),
    (forall x, e x = e' x) ->
    marked_closure_pointwise
      {| marked_binders := B; marked_body := c; marked_env := e |}
      {| marked_binders := B; marked_body := c; marked_env := e' |}.

(** Каждый элемент каждого контекста представлен в другом замыканием с теми
    же внутренними метками. Отношение использует принадлежность [In], а не
    биекцию позиций, поэтому порядок и кратность не сравниваются. *)
Definition marked_context_pointwise (d d' : marked_context) : Prop :=
  (forall c, In c d -> exists c', In c' d' /\ marked_closure_pointwise c c') /\
  (forall c', In c' d' -> exists c, In c d /\ marked_closure_pointwise c c').

(** Стирание соответствующих замыканий даёт обычное поточечное соответствие. *)
Lemma erase_marked_closure_pointwise : forall c c',
  marked_closure_pointwise c c' ->
  lifting_closure_rel (erase_closure c) (erase_closure c').
Proof.
  intros c c' R. destruct R. constructor. assumption.
Qed.

(** Стирание переносит двустороннее соответствие помеченных контекстов. *)
Lemma erase_marked_context_pointwise : forall d d',
  marked_context_pointwise d d' ->
  lifting_context_rel (erase_context d) (erase_context d').
Proof.
  intros d d' [F R]. split; intros c I.
  - destruct (erase_context_member _ _ I) as [mc [M E]]. subst c.
    destruct (F mc M) as [mc' [M' Rel]].
    exists (erase_closure mc'). split.
    + now apply erase_context_member_forward.
    + now apply erase_marked_closure_pointwise.
  - destruct (erase_context_member _ _ I) as [mc' [M' E]]. subst c.
    destruct (R mc' M') as [mc [M Rel]].
    exists (erase_closure mc). split.
    + now apply erase_context_member_forward.
    + now apply erase_marked_closure_pointwise.
Qed.

(** Одновременный перенос прямого и обратного вывода при поточечной замене
    окружений сохраняет высоту, ранг и все метки, без равенства функций. *)
Theorem ranked_uniform_pointwise_mutual :
  (forall h r n l d B (e : environment B) g,
    ranked_uniform h r n l d B e g ->
    forall d' (e' : environment B), marked_context_pointwise d d' ->
      (forall x, e x = e' x) -> ranked_uniform h r n l d' B e' g) /\
  (forall h r n l d B (e : environment B) c p t,
    ranked_uniform_back h r n l d B e c p t ->
    forall d' (e' : environment B), marked_context_pointwise d d' ->
      (forall x, e x = e' x) ->
      ranked_uniform_back h r n l d' B e' c p t).
Proof.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - apply RU_eq. rewrite <- (instantiate_environment_pointwise B a e e' H0).
    rewrite <- (instantiate_environment_pointwise B b e e' H0). exact e0.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [exact p|]. eapply H; eauto.
    intros [x|]; simpl; auto.
  - apply RU_forall.
    + eapply lifting_context_rel_wf; [|exact c].
      now apply erase_marked_context_pointwise.
    + intros x. rewrite <- H1. apply e0.
    + exact g0.
    + eapply H; eauto. intros [x|]; simpl; auto.
  - apply RU_implies. eapply H; eauto.
    destruct H0 as [Forward Back]. split; intros c0 [<-|I].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Forward c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Back c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
  - destruct (proj1 H0 c i) as [c' [I R]]. destruct R.
    eapply RU_atom with (c := {| marked_binders := B0;
      marked_body := c; marked_env := e'0 |}); simpl; [exact I|].
    rewrite <- (instantiate_environment_pointwise B t e e' H1).
    eapply H; eauto.
  - apply RUB_fact.
    rewrite <- (instantiate_environment_pointwise B head e e' H0). exact e0.
  - apply RUB_rule.
    + rewrite <- (instantiate_environment_pointwise B head e e' H1). exact e0.
    + eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
    intros [x|]; simpl; auto.
Qed.

(** Совпадение решений ниже границы сохраняет помеченные формулы буквально:
    индукция по формулам сводит дело к термам и не затрагивает метки.
    Ограничен исходный синтаксис, а не образы решений. *)
Lemma marked_solution_formulas_same_below :
  (forall B (g : marked_goal B) n l rho q,
    goal_wf n l (erase_goal g) -> same_below n rho q ->
    marked_solution_goal rho g = marked_solution_goal q g) /\
  (forall B (c : marked_clause B) n l rho q,
    clause_wf n l (erase_clause c) -> same_below n rho q ->
    marked_solution_clause rho c = marked_solution_clause q c).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using solution_term_same_below.
Qed.

(** Подстановки, совпадающие на ограниченной исходной программе, дают
    поточечно соответствующие контексты с теми же вложенными метками. *)
Lemma marked_solution_context_same_below : forall d n l rho q,
  context_wf n l (erase_context d) -> same_below n rho q ->
  marked_context_pointwise (marked_solution_context rho d)
    (marked_solution_context q d).
Proof.
  intros d n l rho q W S. split; intros c I;
    unfold marked_solution_context in *; apply in_map_iff in I;
    destruct I as [[B p e] [E I]]; subst c.
  - exists (marked_solution_closure q
      {| marked_binders := B; marked_body := p; marked_env := e |}).
    split; [apply in_map; exact I|].
    assert (C : closure_wf n l
      (erase_closure
        {| marked_binders := B; marked_body := p; marked_env := e |})).
    { apply Forall_forall with (x := erase_closure
        {| marked_binders := B; marked_body := p; marked_env := e |}) in W.
      - exact W.
      - now apply erase_context_member_forward. }
    unfold closure_wf, erase_closure in C. simpl in C.
    destruct C as [Env Clause].
    unfold marked_solution_closure; simpl.
    rewrite (proj2 marked_solution_formulas_same_below B p n l rho q Clause S).
    constructor. eapply solution_environment_same_below; eauto.
  - exists (marked_solution_closure rho
      {| marked_binders := B; marked_body := p; marked_env := e |}).
    split; [apply in_map; exact I|].
    assert (C : closure_wf n l
      (erase_closure
        {| marked_binders := B; marked_body := p; marked_env := e |})).
    { apply Forall_forall with (x := erase_closure
        {| marked_binders := B; marked_body := p; marked_env := e |}) in W.
      - exact W.
      - now apply erase_context_member_forward. }
    unfold closure_wf, erase_closure in C. simpl in C.
    destruct C as [Env Clause].
    unfold marked_solution_closure; simpl.
    rewrite (proj2 marked_solution_formulas_same_below B p n l rho q Clause S).
    constructor. eapply solution_environment_same_below; eauto.
Qed.

(** Замена решения на совпадающее ниже границы сохраняет высоту и ранг
    прямого вывода; корректность требуется только исходным данным. *)
Theorem ranked_solution_same_below : forall h r B (g : marked_goal B) d
    (e : environment B) n l rho q,
  context_wf n l (erase_context d) -> environment_wf n l e ->
  goal_wf n l (erase_goal g) -> same_below n rho q ->
  ranked_uniform h r n l (marked_solution_context rho d) B
    (solution_environment rho e) (marked_solution_goal rho g) ->
  ranked_uniform h r n l (marked_solution_context q d) B
    (solution_environment q e) (marked_solution_goal q g).
Proof.
  intros h r B g d e n l rho q D E G S U.
  rewrite <- (proj1 marked_solution_formulas_same_below B g n l rho q G S).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Для обратного вывода дополнительно ограничивается исходный терм цели;
    его образы, как и образы решений, не обязаны быть ограничены. *)
Theorem ranked_back_solution_same_below : forall h r B
    (c : marked_clause B) d (e : environment B) n l p target rho q,
  context_wf n l (erase_context d) -> environment_wf n l e ->
  clause_wf n l (erase_clause c) -> ids_below n target -> same_below n rho q ->
  ranked_uniform_back h r n l (marked_solution_context rho d) B
    (solution_environment rho e) (marked_solution_clause rho c) p
    (instance rho target) ->
  ranked_uniform_back h r n l (marked_solution_context q d) B
    (solution_environment q e) (marked_solution_clause q c) p
    (instance q target).
Proof.
  intros h r B c d e n l p target rho q D E C T S U.
  rewrite <- (proj2 marked_solution_formulas_same_below B c n l rho q C S).
  rewrite <- (instance_same_below n rho q target T S).
  eapply (proj2 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Переименование свободных eigen-имён сохраняет логические переменные
    и помеченную структуру, включая формулы в динамических замыканиях. *)
Fixpoint marked_full_rename_goal {B} (f : variable -> variable)
    (g : marked_goal B) : marked_goal B :=
  match g with
  | MGAtom p t => MGAtom p (rename_full_term f t)
  | MGEq a b => MGEq (rename_full_term f a) (rename_full_term f b)
  | MGTrue => MGTrue
  | MGFalse => MGFalse
  | MGAnd tag a b =>
      MGAnd tag (marked_full_rename_goal f a) (marked_full_rename_goal f b)
  | MGOr a b => MGOr (marked_full_rename_goal f a) (marked_full_rename_goal f b)
  | MGExists a => MGExists (marked_full_rename_goal f a)
  | MGForall a => MGForall (marked_full_rename_goal f a)
  | MGImplies c a =>
      MGImplies (marked_full_rename_clause f c) (marked_full_rename_goal f a)
  end
with marked_full_rename_clause {B} (f : variable -> variable)
    (c : marked_clause B) : marked_clause B :=
  match c with
  | MDAtom p t => MDAtom p (rename_full_term f t)
  | MDImplies g p t =>
      MDImplies (marked_full_rename_goal f g) p (rename_full_term f t)
  | MDForall a => MDForall (marked_full_rename_clause f a)
  | MDAnd a b =>
      MDAnd (marked_full_rename_clause f a) (marked_full_rename_clause f b)
  end.

(** Стирание и полное переименование коммутируют на всей грамматике. *)
Lemma erase_marked_full_rename :
  (forall B (g : marked_goal B) f,
    erase_goal (marked_full_rename_goal f g) =
    rename_full_goal f (erase_goal g)) /\
  (forall B (c : marked_clause B) f,
    erase_clause (marked_full_rename_clause f c) =
    rename_full_clause f (erase_clause c)).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : forall f, _ = _ |- _ => rewrite H end;
    reflexivity.
Qed.

(** На старом корректном синтаксисе сдвиг границы не меняет и метки, и термы. *)
Lemma marked_shift_old_formulas :
  (forall B (g : marked_goal B) n m l k,
    goal_wf n l (erase_goal g) ->
    marked_full_rename_goal (rename_shift_variable n m l k) g = g) /\
  (forall B (c : marked_clause B) n m l k,
    clause_wf n l (erase_clause c) ->
    marked_full_rename_clause (rename_shift_variable n m l k) c = c).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using rename_shift_old_formula_term.
Qed.

(** Переименование замыканий сохраняет все метки и связывает окружения
    поточечным переименованием, без равенства функций. *)
Inductive marked_rename_closure_rel (f : variable -> variable) :
    marked_closure -> marked_closure -> Prop :=
| marked_rename_closure_intro : forall B (c : marked_clause B)
    (e e' : environment B),
    rename_env_rel f e e' ->
    marked_rename_closure_rel f
      {| marked_binders := B; marked_body := c; marked_env := e |}
      {| marked_binders := B; marked_body := marked_full_rename_clause f c;
         marked_env := e' |}.

(** Каждое выбранное вхождение имеет соответствующее помеченное вхождение
    в целевой программе, даже если стёртые формулы совпадают. *)
Definition marked_rename_context_rel (f : variable -> variable)
    (d d' : marked_context) : Prop :=
  forall c, In c d ->
    exists c', In c' d' /\ marked_rename_closure_rel f c c'.

(** Локальный сдвиг на произвольной глубине сохраняет высоту, ранг и метки.
    Корректность здесь относится только к переносимой локальной секвенции. *)
Theorem ranked_shift_mutual :
  (forall h rank n l d B (e : environment B) g,
    ranked_uniform h rank n l d B e g ->
    forall n0 m0 l0 k0 depth d' (e' : environment B),
      n = n0 + depth -> l = l0 + depth -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l (erase_context d) -> environment_wf n l e ->
      goal_wf n l (erase_goal g) ->
      context_wf (m0 + depth) (k0 + depth) (erase_context d') ->
      marked_rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      ranked_uniform h rank (m0 + depth) (k0 + depth) d' B e'
        (marked_full_rename_goal (rename_shift_variable n0 m0 l0 k0) g)) /\
  (forall h rank n l d B (e : environment B) c p t,
    ranked_uniform_back h rank n l d B e c p t ->
    forall n0 m0 l0 k0 depth d' (e' : environment B),
      n = n0 + depth -> l = l0 + depth -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l (erase_context d) -> environment_wf n l e ->
      clause_wf n l (erase_clause c) ->
      context_wf (m0 + depth) (k0 + depth) (erase_context d') ->
      marked_rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      ranked_uniform_back h rank (m0 + depth) (k0 + depth) d' B e'
        (marked_full_rename_clause (rename_shift_variable n0 m0 l0 k0) c)
        p (rename_full_term (rename_shift_variable n0 m0 l0 k0) t)).
Proof.
  apply ranked_uniform_mutind; intros; subst n; subst l; simpl in *.
  - constructor.
  - apply RU_eq.
    rewrite (rename_instantiate_rel B a e e' _ H8).
    rewrite (rename_instantiate_rel B b e e' _ H8). now rewrite e0.
  - apply RU_and; [eapply H | eapply H0]; eauto; tauto.
  - apply RU_or_l. eapply H; eauto; tauto.
  - apply RU_or_r. eapply H; eauto; tauto.
  - eapply RU_exists with
      (t := rename_full_term (rename_shift_variable n0 m0 l0 k0) t).
    + exact (rename_shift_proof_term t n0 m0 l0 k0 depth H2 H3 p).
    + eapply (H n0 m0 l0 k0 depth); eauto.
      all: unfold rename_env_rel in *; intros [x|]; simpl; auto.
  - apply RU_forall.
    + exact H7.
    + intros x. rewrite (H9 x).
      exact (rename_shift_proof_term (e x) n0 m0 l0 k0 depth H2 H3 (H5 x)).
    + rewrite (proj1 erase_marked_full_rename).
      exact (proj1 rename_shift_formulas_wf _ (erase_goal g)
        n0 m0 l0 k0 depth H2 H3 H6).
    + replace (S (m0 + depth)) with (m0 + S depth) by lia.
      replace (S (k0 + depth)) with (k0 + S depth) by lia.
      eapply (H n0 m0 l0 k0 (S depth)); try reflexivity; try lia; eauto.
      * eapply (context_wf_mono (erase_context d) (n0 + depth) _
          (l0 + depth)); [lia|lia|exact H4].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono _ (n0 + depth) _ (l0 + depth));
             [lia|lia|apply H5].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ (erase_goal g) (n0 + depth) _
          (l0 + depth)); [lia|lia|exact H6].
      * eapply (context_wf_mono (erase_context d') (m0 + depth) _
          (k0 + depth)); [lia|lia|exact H7].
      * intros [x|]; simpl; [apply H9|].
        rewrite (rename_shift_variable_fresh_depth n0 m0 l0 k0 depth H2 H3).
        f_equal; f_equal; lia.
  - apply RU_implies. eapply (H n0 m0 l0 k0 depth); eauto.
    + constructor; [split; tauto|exact H4].
    + tauto.
    + constructor; [|exact H7]. unfold closure_wf; simpl. split.
      * intros x. rewrite (H9 x).
        exact (rename_shift_proof_term (e x) n0 m0 l0 k0 depth H2 H3 (H5 x)).
      * rewrite (proj2 erase_marked_full_rename).
        exact (proj2 rename_shift_formulas_wf _ (erase_clause c)
          n0 m0 l0 k0 depth H2 H3 (proj1 H6)).
    + intros c0 [Eq|InD].
      * inversion Eq; subst. eexists; split; [left; reflexivity|].
        constructor; exact H9.
      * destruct (H8 c0 InD) as [c' [InD' R]].
        exists c'; split; [right; exact InD'|exact R].
  - destruct (H8 c i) as [c' [Ic R]].
    pose proof H4 as W. apply Forall_forall with (x := erase_closure c) in W.
    2: { now apply erase_context_member_forward. }
    destruct R.
    eapply RU_atom with (c := {| marked_binders := B0;
      marked_body := marked_full_rename_clause
        (rename_shift_variable n0 m0 l0 k0) c;
      marked_env := e'0 |}); simpl; [exact Ic|].
    rewrite (rename_instantiate_rel B t e e' _ H9).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply (H n0 m0 l0 k0 depth); eauto.
  - apply RUB_fact. rewrite (rename_instantiate_rel B head e e' _ H8).
    now rewrite e0.
  - apply RUB_rule.
    + rewrite (rename_instantiate_rel B head e e' _ H9). now rewrite e0.
    + eapply (H n0 m0 l0 k0 depth); eauto; tauto.
  - apply RUB_and_l. eapply H; eauto; tauto.
  - apply RUB_and_r. eapply H; eauto; tauto.
  - eapply RUB_forall with
      (witness := rename_full_term (rename_shift_variable n0 m0 l0 k0) witness).
    + exact (rename_shift_proof_term witness n0 m0 l0 k0 depth H2 H3 p0).
    + eapply (H n0 m0 l0 k0 depth); eauto.
      all: unfold rename_env_rel in *; intros [x|]; simpl; auto.
Qed.

(** Корректный старый контекст сдвигается в себя без потери меток. *)
Lemma marked_rename_old_context : forall d n m l k,
  context_wf n l (erase_context d) ->
  marked_rename_context_rel (rename_shift_variable n m l k) d d.
Proof.
  intros d n m l k W c I. exists c; split; [exact I|].
  pose proof W as C.
  apply Forall_forall with (x := erase_closure c) in C.
  2: { now apply erase_context_member_forward. }
  destruct c as [B body env].
  unfold closure_wf, erase_closure in C. simpl in C.
  destruct C as [E F].
  rewrite <- (proj2 marked_shift_old_formulas B body n m l k F) at 2.
  constructor. intros x. symmetry. apply rename_shift_old_runtime. apply E.
Qed.

(** Локальный перенос под всеобщей целью переименовывает свежую eigen-переменную
    и сохраняет исходную помеченную формулу, высоту и ранг. *)
Lemma ranked_forall_bound : forall h rank n m level d B
    (e : environment B) (g : marked_goal (option B)),
  n <= m -> context_wf n level (erase_context d) ->
  environment_wf n level e -> goal_wf n level (erase_goal g) ->
  ranked_uniform h rank (S n) (S level) d (option B)
    (extend_environment (EVar (n, S level)) e) g ->
  ranked_uniform h rank (S m) (S level) d (option B)
    (extend_environment (EVar (m, S level)) e) g.
Proof.
  intros h rank n m level d B e g Bound D E G U.
  pose proof (proj1 ranked_shift_mutual _ _ _ _ _ _ _ _ U
    n m level level 1 d (extend_environment (EVar (m, S level)) e)) as H.
  simpl in H.
  assert (DS : context_wf (S n) (S level) (erase_context d)).
  { eapply (context_wf_mono (erase_context d) n (S n) level (S level));
      [lia|lia|exact D]. }
  assert (ES : environment_wf (S n) (S level)
      (extend_environment (EVar (n, S level)) e)).
  { intros [x|]; simpl.
    - eapply (runtime_wf_mono (e x) n (S n) level (S level));
        [lia|lia|apply E].
    - split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia]. }
  assert (GS : goal_wf (S n) (S level) (erase_goal g)).
  { eapply (proj1 formulas_wf_mono _ (erase_goal g) n (S n) level (S level));
      [lia|lia|exact G]. }
  assert (DM : context_wf (S m) (S level) (erase_context d)).
  { eapply (context_wf_mono (erase_context d) n (S m) level (S level));
      [lia|lia|exact D]. }
  assert (R : marked_rename_context_rel
      (rename_shift_variable n m level level) d d).
  { now apply marked_rename_old_context. }
  assert (ER : rename_env_rel (rename_shift_variable n m level level)
      (extend_environment (EVar (n, S level)) e)
      (extend_environment (EVar (m, S level)) e)).
  { intros [x|]; simpl.
    - symmetry. apply rename_shift_old_runtime, E.
    - rewrite rename_shift_variable_fresh by lia. reflexivity. }
  rewrite !Nat.add_1_r in H.
  specialize (H eq_refl eq_refl Bound (le_n _) DS ES GS DM R ER).
  rewrite (proj1 marked_shift_old_formulas (option B) g n m level level G)
    in H.
  exact H.
Qed.

(** Увеличение границы идентификаторов сохраняет высоту, ранг, метки и
    исходную секвенцию; глобальная корректность корня не предполагается. *)
Theorem ranked_bound_mutual :
  (forall h rank n level d B (e : environment B) g,
    ranked_uniform h rank n level d B e g ->
    forall m, n <= m -> ranked_uniform h rank m level d B e g) /\
  (forall h rank n level d B (e : environment B) c p t,
    ranked_uniform_back h rank n level d B e c p t ->
    forall m, n <= m -> ranked_uniform_back h rank m level d B e c p t).
Proof.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [|eapply H; eauto].
    destruct p as [Ids Scoped].
    split; [eapply ids_below_mono; eauto|exact Scoped].
  - apply RU_forall.
    + eapply context_wf_mono; [exact H0|apply le_n|exact c].
    + intros x. eapply runtime_wf_mono; [exact H0|apply le_n|apply e0].
    + eapply (proj1 formulas_wf_mono); [exact H0|apply le_n|exact g0].
    + eapply ranked_forall_bound; eauto.
  - apply RU_implies. eapply H; eauto.
  - eapply RU_atom; [exact i|]. eapply H; eauto.
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|]. eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [|eapply H; eauto].
    destruct p0 as [Ids Scoped].
    split; [eapply ids_below_mono; eauto|exact Scoped].
Qed.

(** Фактический ответ левой части конъюнкции переносит помеченный вывод
    правой части на остаточное решение и новую границу без изменения высоты
    или ранга. Ограничены лишь исходные данные листа, а не все образы [rho]. *)
Theorem ranked_rule_conjunction_transport :
  forall h rank B (a b : RuleFormulas.goal B)
    (ctx : RuleFormulas.context) (env : environment B) level s rho lt mid,
  RuleSearch.leaf_wf ctx env level (RuleFormulas.GAnd a b) s ->
  ranked_uniform h rank (next_id s) level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env) (marked_solution_goal rho
      (marked_translate_goal b)) ->
  RuleSearch.executes
    (RuleSearch.RRunning (RuleSearch.RLeaf ctx env level a s)) lt ->
  in_stream (RuleSearch.RAnswer mid) lt ->
  represents_below (next_id s) rho mid ->
  exists q, RuleSearch.leaf_wf ctx env level b mid /\
    store_model q (store mid) /\ scoped_instance q /\
    ranked_uniform h rank (next_id mid) level
      (marked_solution_context q (marked_translate_context ctx)) B
      (solution_environment q env) (marked_solution_goal q
        (marked_translate_goal b)) /\
    forall out, represents_below (next_id mid) q out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank B a b ctx env level s rho lt mid W U Ex In Rep.
  assert (WA : RuleSearch.leaf_wf ctx env level a s).
  { unfold RuleSearch.leaf_wf in *; simpl in *; tauto. }
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RuleSearch.RLeaf ctx env level a s) mid lt Ex) In)
    as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
    (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA) Reach)
    as Structural.
  destruct (RuleSearchInvariants.structural_step u (RuleSearch.RAnswer mid) next
    (next_id s) Structural Step) as [_ [SW Bound]].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 SW)) Rep)
    as [q [SC [Model Same]]].
  destruct W as [_ [CW [EW [AW BW]]]].
  assert (PW : context_wf (next_id s) level
    (erase_context (marked_translate_context ctx))).
  { rewrite erase_marked_translate_context.
    now apply RuleSearchBridge.translate_context_wf. }
  assert (PB : goal_wf (next_id s) level
    (erase_goal (marked_translate_goal b))).
  { rewrite (proj1 erase_marked_translate).
    apply (proj2 (proj1 RuleTranslation.translate_wf _ b _ _)). exact BW. }
  exists q. split.
  - unfold RuleSearch.leaf_wf. split; [exact SW|]. split.
    + eapply RuleSearchInvariants.context_wf_mono;
        [exact Bound|apply le_n|exact CW].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply EW].
      * eapply (proj1 RuleFormulas.formulas_wf_mono);
          [exact Bound|apply le_n|exact BW].
  - split; [exact Model|]. split; [exact SC|]. split.
    + eapply (proj1 ranked_bound_mutual); [|exact Bound].
      eapply ranked_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Унификация головы помеченного правила переносит вывод его тела к
    остаточной модели, сохраняя высоту и ранг. Условие ограниченности
    относится к исходной секвенции; образы целевого решения не ограничены. *)
Theorem ranked_backchain_rule_unifier : forall h rank B d
    (env : environment B) level (body : marked_goal B) p head target s rho,
  PureSearchInvariants.backchain_wf (erase_context d) env level
    (DImplies (erase_goal body) p head) target s ->
  store_model rho (store s) -> scoped_instance rho ->
  instance rho (instantiate env head) = instance rho target ->
  ranked_uniform h rank (next_id s) level (marked_solution_context rho d) B
    (solution_environment rho env) (marked_solution_goal rho body) ->
  exists mid q,
    Unification.unify [(instantiate env head, target)] s (Some mid) /\
    PureSearchInvariants.leaf_wf (erase_context d) env level
      (erase_goal body) mid /\
    store_model q (store mid) /\ scoped_instance q /\
    ranked_uniform h rank (next_id mid) level (marked_solution_context q d) B
      (solution_environment q env) (marked_solution_goal q body) /\
    forall out, represents_below (next_id mid) q out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank B d env level body p head target s rho W M SC Eq U.
  destruct W as [SW [D [E [[Body Head] Target]]]].
  destruct (instantiate_wf head env (next_id s) level (instantiate env head)
    Head E eq_refl) as [HB _].
  destruct (PureSearchPreparation.equation_has_representing_unifier
    _ _ _ _ SW HB (proj1 Target) M SC Eq) as [mid [Unify Rep]].
  destruct (PureSearchInvariants.unification_state_wf
    _ _ _ _ SW HB (proj1 Target) Unify) as [MW Bound].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 MW)) Rep)
    as [q [QS [QM Same]]].
  exists mid, q. split; [exact Unify|]. split.
  - unfold PureSearchInvariants.leaf_wf. split; [exact MW|]. split.
    + eapply context_wf_mono; [exact Bound|apply le_n|exact D].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply E].
      * eapply (proj1 formulas_wf_mono); [exact Bound|apply le_n|exact Body].
  - split; [exact QM|]. split; [exact QS|]. split.
    + eapply (proj1 ranked_bound_mutual); [|exact Bound].
      eapply ranked_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Поточечно равные решения одинаково действуют на терм без равенства
    функций и без условий ограниченности образов. *)
Lemma marked_solution_term_pointwise : forall B (t : term B) rho q,
  (forall x, rho x = q x) -> solution_term rho t = solution_term q t.
Proof.
  intros B t. induction t; intros rho q E; simpl; try reflexivity.
  - now rewrite E.
  - now rewrite (IHt1 rho q E), (IHt2 rho q E).
Qed.

(** Поточечное равенство решений сохраняет все помеченные формулы буквально. *)
Lemma marked_solution_formulas_pointwise :
  (forall B (g : marked_goal B) rho q,
    (forall x, rho x = q x) ->
    marked_solution_goal rho g = marked_solution_goal q g) /\
  (forall B (c : marked_clause B) rho q,
    (forall x, rho x = q x) ->
    marked_solution_clause rho c = marked_solution_clause q c).
Proof.
  apply marked_formula_ind; simpl; intros; f_equal;
    eauto using marked_solution_term_pointwise.
Qed.

(** Композиция подстановок проходит через каждый узел и сохраняет метки. *)
Lemma marked_solution_formulas_compose :
  (forall B (g : marked_goal B) rho sigma,
    marked_solution_goal rho (marked_solution_goal sigma g) =
    marked_solution_goal (fun x => instance rho (sigma x)) g) /\
  (forall B (c : marked_clause B) rho sigma,
    marked_solution_clause rho (marked_solution_clause sigma c) =
    marked_solution_clause (fun x => instance rho (sigma x)) c).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : forall rho sigma, _ = _ |- _ => rewrite H end;
    repeat rewrite RuleReductionSyntacticMatchTransport.solution_term_compose;
    reflexivity.
Qed.

(** Модель store поглощает его нормальную подстановку на каждом терме;
    не предполагается никакой общей границы идентификаторов модели. *)
Lemma marked_instance_absorb_store : forall st
    (S : store_normalizes st) rho t,
  store_model rho st ->
  instance rho (instance (normal_substitution st S) t) = instance rho t.
Proof.
  intros st S rho t M.
  rewrite instance_compose.
  induction t; simpl; try reflexivity.
  - now rewrite (model_absorbs_normal_substitution st S rho M v).
  - now rewrite IHt1, IHt2.
Qed.

(** Подстановка модели после нормальной подстановки store не меняет
    помеченные формулы, даже когда их свободные имена не ограничены. *)
Lemma marked_solution_absorb_store : forall st
    (S : store_normalizes st) rho,
  store_model rho st ->
  (forall B (g : marked_goal B),
    marked_solution_goal rho
      (marked_solution_goal (normal_substitution st S) g) =
    marked_solution_goal rho g) /\
  (forall B (c : marked_clause B),
    marked_solution_clause rho
      (marked_solution_clause (normal_substitution st S) c) =
    marked_solution_clause rho c).
Proof.
  intros st S rho M. split; intros.
  - rewrite (proj1 marked_solution_formulas_compose).
    apply (proj1 marked_solution_formulas_pointwise).
    intros x. now apply model_absorbs_normal_substitution.
  - rewrite (proj2 marked_solution_formulas_compose).
    apply (proj2 marked_solution_formulas_pointwise).
    intros x. now apply model_absorbs_normal_substitution.
Qed.

(** После поглощения store два замыкания имеют одинаковую помеченную
    формулу и поточечно одинаковые окружения. *)
Lemma marked_closure_absorb_store : forall st
    (S : store_normalizes st) rho c,
  store_model rho st ->
  marked_closure_pointwise
    (marked_solution_closure rho
      (marked_solution_closure (normal_substitution st S) c))
    (marked_solution_closure rho c).
Proof.
  intros st S rho [B body env] M.
  unfold marked_solution_closure. simpl.
  rewrite (proj2 (marked_solution_absorb_store st S rho M) B body).
  constructor. intro x. unfold solution_environment.
  now apply marked_instance_absorb_store.
Qed.

(** Поглощение сохраняет каждое вхождение программы и его метки. *)
Lemma marked_context_absorb_store : forall st
    (S : store_normalizes st) rho d,
  store_model rho st ->
  marked_context_pointwise
    (marked_solution_context rho
      (marked_solution_context (normal_substitution st S) d))
    (marked_solution_context rho d).
Proof.
  intros st S rho d M. unfold marked_solution_context.
  rewrite map_map. split; intros c I; apply in_map_iff in I;
    destruct I as [c0 [E I]]; subst c.
  - exists (marked_solution_closure rho c0). split.
    + now apply in_map.
    + now apply marked_closure_absorb_store.
  - exists (marked_solution_closure rho
      (marked_solution_closure (normal_substitution st S) c0)). split.
    + apply in_map_iff. exists c0. auto.
    + now apply marked_closure_absorb_store.
Qed.

(** Модель ответа поглощает нормальную подстановку store в продолжении,
    включая произвольное помеченное производное замыкание. Высота и ранг
    сохраняются точно; корректность исходной секвенции не требуется. *)
Theorem ranked_continuation_absorb_store : forall h rank B
    (base : marked_context) (env : environment B) (g : marked_goal B)
    derived level bound st (S : store_normalizes st) residual,
  store_model residual st ->
  ranked_uniform h rank bound level
    (marked_solution_context residual
      (derived :: marked_solution_context (normal_substitution st S) base)) B
    (solution_environment residual
      (solution_environment (normal_substitution st S) env))
    (marked_solution_goal residual
      (marked_solution_goal (normal_substitution st S) g)) ->
  ranked_uniform h rank bound level
    (marked_solution_context residual (derived :: base)) B
    (solution_environment residual env) (marked_solution_goal residual g).
Proof.
  intros h rank B base env g derived level bound st S residual M U.
  rewrite (proj1 (marked_solution_absorb_store st S residual M) B g) in U.
  pose proof (marked_context_absorb_store st S residual base M) as [F R].
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact U| |].
  - cbn [marked_solution_context]. split; intros c [E|I].
    + subst c. exists (marked_solution_closure residual derived). split.
      * now left.
      * destruct derived as [D body e]. constructor. reflexivity.
    + destruct (F c I) as [c' [I' Rel]]. exists c'; split; [now right|exact Rel].
    + subst c. exists (marked_solution_closure residual derived). split.
      * now left.
      * destruct derived as [D body e]. constructor. reflexivity.
    + destruct (R c I) as [c' [I' Rel]]. exists c'; split; [now right|exact Rel].
  - intro x. unfold solution_environment.
    now apply marked_instance_absorb_store.
Qed.

(** Всякий помеченный контекст поточечно соответствует самому себе:
    в частности, одинаковые стёртые замыкания не смешивают метки. *)
Lemma marked_context_pointwise_refl : forall d, marked_context_pointwise d d.
Proof.
  intros d. split; intros c I; exists c; split; [exact I| |exact I|].
  all: destruct c as [B body env]; constructor; reflexivity.
Qed.

(** Допустимая ограниченная подстановка переносит оба помеченных вывода,
    сохраняя точные высоту и ранг. Она применяется к формулам, окружению,
    контексту и цели обратного вывода согласованно. *)
Theorem ranked_substitute_mutual :
  (forall h rank n l ctx B (env : environment B) g,
    ranked_uniform h rank n l ctx B env g ->
    forall rho, substitution_wf n l rho ->
    ranked_uniform h rank n l (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_goal rho g)) /\
  (forall h rank n l ctx B (env : environment B) d p t,
    ranked_uniform_back h rank n l ctx B env d p t ->
    forall rho, substitution_wf n l rho ->
    ranked_uniform_back h rank n l (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_clause rho d) p
      (instance rho t)).
Proof.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - apply RU_eq. rewrite !instantiate_solution_term, e0. reflexivity.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists with (t := instance rho t).
    + now apply instance_proof_term.
    + eapply (proj1 ranked_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply marked_context_pointwise_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply RU_forall.
    + rewrite erase_solution_context. now apply solution_context_wf.
    + now apply solution_environment_wf.
    + rewrite (proj1 erase_marked_solution).
      now apply (proj1 solution_formulas_wf).
    + eapply (proj1 ranked_uniform_pointwise_mutual).
      * eapply H. apply (substitution_wf_mono n (S n) l (S l) rho);
          [lia|lia|assumption].
      * apply marked_context_pointwise_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply RU_implies. eapply H; eauto.
  - eapply RU_atom with (c := marked_solution_closure rho c).
    + apply in_map. exact i.
    + rewrite instantiate_solution_term. eapply H; eauto.
  - apply RUB_fact. rewrite instantiate_solution_term, e0. reflexivity.
  - apply RUB_rule.
    + rewrite instantiate_solution_term, e0. reflexivity.
    + eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall with (witness := instance rho witness).
    + now apply instance_proof_term.
    + eapply (proj2 ranked_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply marked_context_pointwise_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.

(** Совпадение только на именах ограниченной области сохраняет помеченный
    синтаксис корректной формулы, не сравнивая решения вне этой области. *)
Lemma marked_solution_formulas_scoped_agree :
  (forall B (g : marked_goal B) n l rho q,
    goal_wf n l (erase_goal g) ->
    RuleReductionSyntacticUniformReduction.scoped_agree n l rho q ->
    marked_solution_goal rho g = marked_solution_goal q g) /\
  (forall B (c : marked_clause B) n l rho q,
    clause_wf n l (erase_clause c) ->
    RuleReductionSyntacticUniformReduction.scoped_agree n l rho q ->
    marked_solution_clause rho c = marked_solution_clause q c).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using RuleReductionSyntacticUniformReduction.solution_term_scoped_agree.
Qed.

(** Два решения, совпадающих на области корректного контекста, дают
    соответствующие замыкания с исходными метками. *)
Lemma marked_solution_context_scoped_agree : forall d n l rho q,
  context_wf n l (erase_context d) ->
  RuleReductionSyntacticUniformReduction.scoped_agree n l rho q ->
  marked_context_pointwise (marked_solution_context rho d)
    (marked_solution_context q d).
Proof.
  intros d n l rho q W A.
  assert (Rel : forall c, In c d ->
    marked_closure_pointwise (marked_solution_closure rho c)
      (marked_solution_closure q c)).
  { intros [B body env] I.
    pose proof W as C.
    apply Forall_forall with (x := erase_closure
      {| marked_binders := B; marked_body := body; marked_env := env |}) in C.
    2: { now apply erase_context_member_forward. }
    unfold closure_wf, erase_closure in C. simpl in C.
    destruct C as [E F].
    unfold marked_solution_closure; simpl.
    rewrite (proj2 marked_solution_formulas_scoped_agree B body n l rho q F A).
    constructor. intro x. unfold solution_environment.
    eapply RuleReductionSyntacticUniformReduction.instance_scoped_agree; eauto. }
  unfold marked_solution_context. split; intros c I;
    apply in_map_iff in I; destruct I as [c0 [<- I]].
  - exists (marked_solution_closure q c0). split; [now apply in_map|now apply Rel].
  - exists (marked_solution_closure rho c0). split; [now apply in_map|now apply Rel].
Qed.

(** Безопасное продолжение совпадает с подстановкой на конечном прямоугольнике
    допустимых идентификаторов и уровней, вне него выдавая константу.
    Этот прямоугольник не является списком реально встречающихся имён:
    он может содержать и неиспользуемые переменные. *)
Definition marked_scoped_cap (n l : nat) (rho : variable -> runtime_term)
    (x : variable) : runtime_term :=
  if lt_dec (fst x) n then
    if le_dec (snd x) l then rho x else Cst 0
  else Cst 0.

(** Безопасное продолжение глобально допустимо, если лишь образы конечной
    области допустимы; за пределами этой области [rho] произвольна. *)
Lemma marked_scoped_cap_wf : forall n l rho,
  (forall x, fst x < n -> snd x <= l -> proof_term n l (rho x)) ->
  substitution_wf n l (marked_scoped_cap n l rho).
Proof.
  intros n l rho W x. unfold marked_scoped_cap.
  destruct (lt_dec (fst x) n); [destruct (le_dec (snd x) l)|].
  - now apply W.
  - split; [unfold ids_below; simpl; tauto|simpl; exact I].
  - split; [unfold ids_below; simpl; tauto|simpl; exact I].
Qed.

(** Безопасное продолжение совпадает с исходным решением на всей области
    исходных корректных данных. *)
Lemma marked_scoped_cap_agree : forall n l rho,
  RuleReductionSyntacticUniformReduction.scoped_agree n l
    (marked_scoped_cap n l rho) rho.
Proof.
  intros n l rho x I L. unfold marked_scoped_cap.
  destruct (lt_dec (fst x) n); [|lia].
  destruct (le_dec (snd x) l); [reflexivity|lia].
Qed.

(** Корректная исходная секвенция допускает подстановку, ограниченную лишь
    на конечной области её имён; вне неё образы решения не ограничиваются.
    Высота и ранг вывода сохраняются точно. *)
Theorem ranked_substitute_scoped_finite :
  (forall h rank n l ctx B (env : environment B) g rho,
    ranked_uniform h rank n l ctx B env g ->
    context_wf n l (erase_context ctx) -> environment_wf n l env ->
    goal_wf n l (erase_goal g) ->
    (forall x, fst x < n -> snd x <= l -> proof_term n l (rho x)) ->
    ranked_uniform h rank n l (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_goal rho g)) /\
  (forall h rank n l ctx B (env : environment B) c p t rho,
    ranked_uniform_back h rank n l ctx B env c p t ->
    context_wf n l (erase_context ctx) -> environment_wf n l env ->
    clause_wf n l (erase_clause c) -> runtime_wf n l t ->
    (forall x, fst x < n -> snd x <= l -> proof_term n l (rho x)) ->
    ranked_uniform_back h rank n l (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_clause rho c) p
      (instance rho t)).
Proof.
  split.
  - intros h rank n l ctx B env g rho U C E G W.
    set (q := marked_scoped_cap n l rho).
    assert (Q : substitution_wf n l q) by (unfold q; now apply marked_scoped_cap_wf).
    assert (A : RuleReductionSyntacticUniformReduction.scoped_agree n l q rho)
      by (unfold q; apply marked_scoped_cap_agree).
    pose proof (proj1 ranked_substitute_mutual _ _ _ _ _ _ _ _ U q Q) as V.
    rewrite (proj1 marked_solution_formulas_scoped_agree B g n l q rho G A) in V.
    eapply (proj1 ranked_uniform_pointwise_mutual); [exact V| |].
    + eapply marked_solution_context_scoped_agree; eauto.
    + intro x. unfold solution_environment.
      eapply RuleReductionSyntacticUniformReduction.instance_scoped_agree; eauto.
  - intros h rank n l ctx B env c p t rho U C E G T W.
    set (q := marked_scoped_cap n l rho).
    assert (Q : substitution_wf n l q) by (unfold q; now apply marked_scoped_cap_wf).
    assert (A : RuleReductionSyntacticUniformReduction.scoped_agree n l q rho)
      by (unfold q; apply marked_scoped_cap_agree).
    pose proof (proj2 ranked_substitute_mutual _ _ _ _ _ _ _ _ _ _ U q Q) as V.
    rewrite (proj2 marked_solution_formulas_scoped_agree B c n l q rho G A) in V.
    rewrite (RuleReductionSyntacticUniformReduction.instance_scoped_agree t n l q rho T A)
      in V.
    eapply (proj2 ranked_uniform_pointwise_mutual); [exact V| |].
    + eapply marked_solution_context_scoped_agree; eauto.
    + intro x. unfold solution_environment.
      eapply RuleReductionSyntacticUniformReduction.instance_scoped_agree; eauto.
Qed.

(** Кандидат локального рангового контракта сформулирован только через
    символическую подготовку, две факторизации и помеченные чистые выводы.
    Граница и ранг вывода запроса при [query_solution] независимы от рангов
    двух исходных ветвей при [target] и от выходной границы [m].
    Никакой ответ, исполнение или сертификат поиска не предполагаются.

    Выходной ранг не превосходит максимум рангов двух исходных ветвей;
    благодаря отмеченному корню это меньше ранга родительского вывода.
    Высота выходного вывода не оценивается.

    Это условное исследовательское свойство, а не доказанная продуктивность
    и не утверждение о следовании из прежнего инварианта. Для последующего
    широкого lifting используется отдельный вариант с независимой границей
    исходных ветвей, а не неявное уменьшение этой границы. *)
Definition ranked_symbolic_local {B} (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) (ctx : RuleFormulas.context)
    (env : environment B) old level : Prop :=
  RuleFormulas.context_wf old level ctx -> environment_wf old level env ->
  RuleFormulas.goal_wf old level (RuleFormulas.GRule q n a d k) ->
  forall initial vs a' d' matching,
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  forall b_theta m h_theta r_theta hq hk rq rk target query_solution residual,
  old + n <= m ->
  scoped_instance target -> scoped_instance query_solution ->
  scoped_instance residual ->
  RulePreparationSymbolicInterface.symbolic_factor old query_solution initial query_solution ->
  RulePreparationSymbolicInterface.symbolic_factor (old + n) target query_solution residual ->
  (forall x, instance residual (query_solution x) = residual x) ->
  ranked_uniform h_theta r_theta b_theta level
    (marked_solution_context query_solution (marked_translate_context ctx)) B
    (solution_environment query_solution env)
    (marked_solution_goal query_solution (marked_translate_goal q)) ->
  ranked_uniform hq rq old level
    (marked_solution_context target (marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d);
    marked_env := env |} in
  ranked_uniform hk rk old level
    (marked_solution_context target (law :: marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal k)) ->
  let derived := {| marked_binders := B;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived query_solution
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    marked_env := env |} in
  exists h rank, rank <= Nat.max rq rk /\
    ranked_uniform h rank m level
      (marked_solution_context residual
        (derived :: marked_solution_context query_solution
          (marked_translate_context ctx))) B
      (solution_environment residual (solution_environment query_solution env))
      (marked_solution_goal residual
        (marked_solution_goal query_solution (marked_translate_goal k))).

(** Символическое замыкание проверяет локальный кандидат на каждой достижимой
    конструкции и каждом контексте достижимых программных формул. Само
    определение не утверждает, что это свойство выполнено. *)
Definition ranked_symbolic_invariant {B} (root : RuleFormulas.goal B)
    (program : RuleFormulas.context) : Prop :=
  forall C (q : RuleFormulas.goal C) n
    (a : RuleFormulas.goal (RuleFormulas.binders n C))
    (d : RuleFormulas.clause (RuleFormulas.binders n C)) k ctx
    (env : environment C) old level,
  symbolic_reachable root program
    (Symbolic_goal C (RuleFormulas.GRule q n a d k)) ->
  (forall c, In c ctx ->
    symbolic_reachable root program
      (Symbolic_clause (RuleFormulas.closure_binders c)
        (RuleFormulas.closure_clause c))) ->
  RuleFormulas.context_wf old level ctx -> environment_wf old level env ->
  RuleFormulas.goal_wf old level (RuleFormulas.GRule q n a d k) ->
  ranked_symbolic_local q n a d k ctx env old level.

(** Подстановка переносит посылку существования вместе с конкретным
    допустимым свидетелем, сохраняя высоту и ранг посылки. *)
Lemma ranked_substitute_exists_child : forall h rank n l d B
    (env : environment B) (g : marked_goal (option B)) witness rho,
  proof_term n l witness -> substitution_wf n l rho ->
  ranked_uniform h rank n l d (option B)
    (extend_environment witness env) g ->
  proof_term n l (instance rho witness) /\
  ranked_uniform h rank n l (marked_solution_context rho d) (option B)
    (extend_environment (instance rho witness) (solution_environment rho env))
    (marked_solution_goal rho g).
Proof.
  intros h rank n l d B env g witness rho W S U. split.
  - now apply instance_proof_term.
  - eapply (proj1 ranked_uniform_pointwise_mutual).
    + eapply (proj1 ranked_substitute_mutual); eauto.
    + apply marked_context_pointwise_refl.
    + intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.

(** Подстановка не меняет свежую eigen-переменную и переносит посылку
    всеобщей цели на увеличенных границе и уровне без изменения ранга. *)
Lemma ranked_substitute_forall_child : forall h rank n l d B
    (env : environment B) (g : marked_goal (option B)) rho,
  substitution_wf n l rho ->
  ranked_uniform h rank (S n) (S l) d (option B)
    (extend_environment (EVar (n, S l)) env) g ->
  ranked_uniform h rank (S n) (S l) (marked_solution_context rho d) (option B)
    (extend_environment (EVar (n, S l)) (solution_environment rho env))
    (marked_solution_goal rho g).
Proof.
  intros h rank n l d B env g rho S U.
  eapply (proj1 ranked_uniform_pointwise_mutual).
  - eapply (proj1 ranked_substitute_mutual); [exact U|].
    apply (substitution_wf_mono n (Datatypes.S n) l (Datatypes.S l) rho);
      [lia|lia|exact S].
  - apply marked_context_pointwise_refl.
  - intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.

(** Тот же конкретный свидетель переносится под всеобщим квантором
    программной формулы, а цель обратной цепочки инстанцируется согласованно. *)
Lemma ranked_substitute_back_forall_child : forall h rank n l d B
    (env : environment B) (c : marked_clause (option B)) p target witness rho,
  proof_term n l witness -> substitution_wf n l rho ->
  ranked_uniform_back h rank n l d (option B)
    (extend_environment witness env) c p target ->
  proof_term n l (instance rho witness) /\
  ranked_uniform_back h rank n l (marked_solution_context rho d) (option B)
    (extend_environment (instance rho witness) (solution_environment rho env))
    (marked_solution_clause rho c) p (instance rho target).
Proof.
  intros h rank n l d B env c p target witness rho W S U. split.
  - now apply instance_proof_term.
  - eapply (proj2 ranked_uniform_pointwise_mutual).
    + eapply (proj2 ranked_substitute_mutual); eauto.
    + apply marked_context_pointwise_refl.
    + intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.
