From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFullSpec.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module MS := RuleMatchingSyntax.
Module Spec := RuleMatchingSyntaxFullSpec.

(** * Символическая граница полноты

    При доказательстве полноты недостаточно знать, что запрос и сопоставление
    успешны: продолжение должно остаться выводимым после замены исходного
    закона конкретной производной программной формулой. Ниже это требование
    сформулировано как гипотеза об отдельной секвенции, а не выведено из
    успешности подготовки. Символическое построение производной и его связь
    с [derive_ctx] описаны в [RulePreparationSymbolicGeneralization].

    В термах различаются логическая переменная [LVar], eigen-переменная
    [EVar] и связанная переменная [BVar]; runtime-терм не содержит свободных
    связанных переменных. Формулы интерфейса принадлежат полному чистому
    переводу: вложенные конструкции [GRule] не исключаются.

    Условная теорема полноты использует соответствующие гипотезы инвариантов;
    этот интерфейс сам по себе не доказывает их для достижимых секвенций и
    не утверждает безусловную полноту поиска. *)

(** Одна остаточная подстановка факторизует целевую на всех старых
    идентификаторах, независимо от уровня имени. *)
Definition symbolic_factor (bound : nat)
    (target query residual : variable -> runtime_term) : Prop :=
  forall x, fst x < bound ->
    instance residual (query x) = target x.

(** Локальный контракт для конкретной символической производной [derived].
    [uniform] выражает выводимость чистой секвенции, а не непосредственно
    истинность в произвольной модели. [query_solution] — допустимая
    подстановка, при которой запрос выводим из [base]; [target] делает
    выводимым продолжение из [law :: base]. Три подстановки удовлетворяют
    [scoped_instance], и одна [residual] факторизует [target] через
    [query_solution] на всех идентификаторах ниже [old]. При этих гипотезах
    контракт требует выводимость продолжения из [derived] и образа [base],
    сначала при [query_solution], затем при [residual].

    Это только локальный интерфейс: параметр [derived] здесь ещё не
    фиксирован; в [RuleSearchCompleteness] используется конкретная
    символическая производная. Ни ответ поиска, ни
    исполнение, ни произвольное входное хранилище не предполагаются. *)
Definition symbolic_continuation_sufficient {B}
    (base : PF.context) (env : environment B) (level old : nat)
    (query continuation : PF.goal B) (law derived : PF.closure) : Prop :=
  forall bound target query_solution residual,
    scoped_instance target ->
    scoped_instance query_solution ->
    scoped_instance residual ->
    symbolic_factor old target query_solution residual ->
    uniform bound level (solution_context query_solution base) B
      (solution_environment query_solution env)
      (solution_goal query_solution query) ->
    uniform bound level (solution_context target (law :: base)) B
      (solution_environment target env)
      (solution_goal target continuation) ->
    uniform bound level
      (solution_context residual (derived :: solution_context query_solution base))
      B (solution_environment residual
        (solution_environment query_solution env))
      (solution_goal residual (solution_goal query_solution continuation)).

(** Факторизация сохраняет каждое старое имя; ограничение на уровень
    намеренно отсутствует. *)
Lemma symbolic_factor_old_name : forall old target query residual x,
  symbolic_factor old target query residual -> fst x < old ->
  instance residual (query x) = target x.
Proof. intros; eauto. Qed.

(** Декларативная разрешимость одностороннего сопоставления гарантирует
    непринятие отказа полным matcher для произвольной цели, включая вложенный
    [GRule]. Это чисто синтаксический факт и не обещание ответа запроса. *)
Lemma symbolic_matching_not_rejected :
  forall B (env : environment B) beq xs g h s sigma,
  Spec.goal_solution env xs s g h sigma ->
  exists out, MS.match_goal_full env beq xs g h s = Some out.
Proof.
  intros. eapply (proj1 Spec.matching_full_complete); eauto.
Qed.

(** Конкретная производная: замыкание единственного факта [1(0)]. *)
Definition counterexample_derived : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 1 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Одного конкретного факта недостаточно для другого экземпляра цели. *)
Lemma counterexample_specific_fact :
  ~ uniform 0 0 [counterexample_derived] Empty_set closed_environment
      (PF.GAtom 1 (Cst 1)).
Proof.
  intro U.
  pose proof (herbrand_uniform_atomic_back _ _ _ _ _ _ U) as H.
  simpl in H. destruct H as [c [[E|[]] Back]].
  subst c. unfold counterexample_derived in Back. simpl in Back.
  inversion Back; subst.
  destruct h; simpl in H5; try discriminate.
  injection H5 as N. subst n.
  pose proof (f_equal
    (fun z : {A : Type & term A} =>
      match projT2 z with Cst k => k | _ => 2 end) H6) as E.
  discriminate E.
Qed.

(** Универсальный закон: для связанной переменной [BVar] из [0(X)]
    следует [1(X)], в частности при экземпляре [1]. *)
Definition counterexample_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause :=
       PF.DForall (PF.DImplies (PF.GAtom 0 (BVar None)) 1 (BVar None));
     PF.closure_env := closed_environment |}.

(** Программный факт, нужный другому экземпляру закона. *)
Definition counterexample_input : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 0 (Cst 1);
     PF.closure_env := closed_environment |}.

(** Факт для успешного запроса [0(0)]. *)
Definition counterexample_query_fact : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 0 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Запрос выводится из исходной программы. *)
Lemma counterexample_query_succeeds :
  uniform 0 0 [counterexample_query_fact; counterexample_input]
    Empty_set closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  eapply U_atom with (c := counterexample_query_fact); [now left|].
  unfold counterexample_query_fact; simpl. apply UB_fact. reflexivity.
Qed.

(** Сопоставление образца [0(X)] с запросом [0(0)] успешно и связывает
    выделенную переменную с нулём. *)
Lemma counterexample_match_succeeds :
  MS.match_goal_full closed_environment
    (fun x : Empty_set => match x with end) [(0, 0)]
    (RF.GAtom 0 (LVar (0, 0))) (RF.GAtom 0 (Cst 0)) StoreImpl.empty =
  Some (StoreImpl.set (0, 0) (Cst 0) StoreImpl.empty).
Proof.
  unfold MS.match_goal_full, MS.build_gpair, MS.match_gpair, MS.env_opening.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Другой экземпляр действительно выводим из закона и факта. *)
Lemma counterexample_law_applies :
  uniform 0 0 [counterexample_law; counterexample_query_fact;
    counterexample_input]
    Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  eapply U_atom with (c := counterexample_law); [now left|].
  unfold counterexample_law; simpl.
  eapply UB_forall with (witness := Cst 1).
  - split; [intros i H; contradiction|exact I].
  - eapply UB_rule; [reflexivity|].
    eapply U_atom with (c := counterexample_input);
      [now right; right; left|].
    unfold counterexample_input; simpl. apply UB_fact. reflexivity.
Qed.

(** Даже вместе с обоими фактами исходной программы производная [1(0)]
    не позволяет получить [1(1)]. Вместе с предыдущими леммами это показывает,
    почему успех запроса и сопоставления не заменяет гипотезу достаточности
    продолжения: исходный закон допускает нужный другой экземпляр. *)
Lemma counterexample_derived_insufficient :
  ~ uniform 0 0 [counterexample_derived; counterexample_query_fact;
      counterexample_input]
      Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  intro U.
  pose proof (herbrand_uniform_atomic_back _ _ _ _ _ _ U) as H.
  simpl in H. destruct H as [c [[E|[E|[E|[]]]] Back]]; subst c.
  - unfold counterexample_derived in Back. simpl in Back.
    inversion Back; subst.
    destruct h; simpl in H5; try discriminate.
    injection H5 as N. subst n.
    pose proof (f_equal
      (fun z : {A : Type & term A} =>
        match projT2 z with Cst k => k | _ => 2 end) H6) as E.
    discriminate E.
  - unfold counterexample_query_fact in Back. simpl in Back.
    inversion Back.
  - unfold counterexample_input in Back. simpl in Back.
    inversion Back.
Qed.
