From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  tests.RuleSearchCompletenessWide
  Rule.Derived.RuleDerivedTelescope.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.

(** Пара и стрелка кодируются одним конструктором термов. *)
Definition pkg_pair {B} (x y : term B) : term B := Con x y.

(** Предикаты различаются номерами, а аргументы произвольной арности
    представлены вложенными парами. *)
Definition pkg_offer {B} (c h : term B) : RF.goal B :=
  RF.GAtom 0 (pkg_pair c h).

(** Поднятие внешних имён через один локальный квантор. *)
Fixpoint pkg_lift {B} (t : term B) : term (option B) :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => BVar (Some x)
  | Cst x => Cst x
  | Con a b => Con (pkg_lift a) (pkg_lift b)
  end.

(** Произведение факта и правила использует одно и то же имя носителя.
    Внутренний [None] обозначает тип, а [Some None] — носитель. *)
Definition pkg_package {B} (c h : term B) : RF.clause B :=
  RF.DAnd
    (RF.DForall
      (RF.DAtom 1
        (pkg_pair (pkg_pair (pkg_lift c) (pkg_lift h))
          (pkg_pair (BVar None) (BVar None)))))
    (RF.DForall
      (RF.DImplies
        (RF.GAnd
          (RF.GAtom 1
            (pkg_pair (pkg_pair (pkg_lift c) (pkg_lift h))
              (pkg_pair (BVar None) (BVar None))))
          (RF.GAtom 3 (BVar None)))
        2 (pkg_pair (pkg_lift c) (BVar None)))).

(** В исходной ветви требуются два конкретных факта. *)
Definition pkg_fast {B} (c : term B) : RF.goal B :=
  RF.GAnd
    (RF.GAtom 1 (pkg_pair (pkg_pair c (pkg_pair c (Cst 2)))
      (pkg_pair (Cst 2) (Cst 2))))
    (RF.GAtom 1 (pkg_pair (pkg_pair c (pkg_pair c (Cst 3)))
      (pkg_pair (Cst 3) (Cst 3)))).

(** Публичная ветвь использует выведенное правило и оба допустимых типа. *)
Definition pkg_public {B} (c : term B) : RF.goal B :=
  RF.GAnd (RF.GAtom 2 (pkg_pair c (Cst 2)))
    (RF.GAtom 2 (pkg_pair c (Cst 3))).

(** Внешние логические переменные не связаны квантором правила. *)
Definition pkg_rule : RF.goal Empty_set :=
  RF.GRule (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None))
    (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0)))).

(** Корень содержит два лексических вхождения одного и того же правила. *)
Definition pkg_root : RF.goal Empty_set :=
  RF.GAnd pkg_rule (RF.GImplies (RF.DAtom 4 (LVar (1, 0))) pkg_rule).

(** Факт допустимости конкретного типа. *)
Definition pkg_ok (t : nat) : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 3 (Cst t);
     RF.closure_env := closed_environment |}.

(** Предложение произвольного носителя обусловлено обоими фактами. *)
Definition pkg_producer (c : nat) : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DForall
       (RF.DImplies
         (RF.GAnd (RF.GAtom 3 (Cst 2)) (RF.GAtom 3 (Cst 3)))
         0 (pkg_pair (Cst c) (BVar None)));
     RF.closure_env := closed_environment |}.

(** Исходная программа содержит оба типа и оба производителя. *)
Definition pkg_program : RF.context :=
  [pkg_ok 2; pkg_ok 3; pkg_producer 0; pkg_producer 1].

(** Полная подготовка действительно связывает свежее имя с [Z];
    это вычисление использует полный matcher реализации. *)
Example pkg_prepare_identity :
  symbolic_prepare 2 0 (fun x => LVar x) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
  Some ([(2, 0)],
    pkg_offer (LVar (0, 0)) (LVar (2, 0)),
    pkg_package (LVar (0, 0)) (LVar (2, 0)),
    StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty).
Proof.
  unfold symbolic_prepare, pkg_offer, pkg_pair, pkg_package.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

Print Assumptions pkg_prepare_identity.

(** Некакноническая начальная подстановка затрагивает и ещё не выделенное
    имя. Подобные подстановки допускает символический контракт. *)
Definition pkg_noncanonical (x : variable) : runtime_term :=
  if Nat.eqb (fst x) 1 then Cst 5
  else if Nat.eqb (fst x) 2 then Cst 5 else LVar x.

(** Нестандартность подстановки не нарушает ограничения уровней. *)
Lemma pkg_noncanonical_scoped : scoped_instance pkg_noncanonical.
Proof.
  intros [i l]. unfold pkg_noncanonical. simpl.
  destruct (Nat.eqb i 1), (Nat.eqb i 2); simpl; auto.
Qed.

(** В этом случае полный matcher не добавляет запись: обе стороны уже
    содержат одинаковую константу. *)
Example pkg_prepare_noncanonical :
  symbolic_prepare 2 0 pkg_noncanonical closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
  Some ([(2, 0)],
    pkg_offer (LVar (0, 0)) (LVar (2, 0)),
    pkg_package (LVar (0, 0)) (LVar (2, 0)), StoreImpl.empty).
Proof.
  unfold symbolic_prepare, pkg_offer, pkg_pair, pkg_package,
    pkg_noncanonical.
  cbn. reflexivity.
Qed.

Print Assumptions pkg_prepare_noncanonical.
Print Assumptions pkg_noncanonical_scoped.

(** Решение совпадает с начальной подстановкой на старых именах, но
    выбирает другой образ для свежего имени. *)
Definition pkg_theta (x : variable) : runtime_term :=
  if Nat.eqb (fst x) 0 then Cst 0
  else if Nat.eqb (fst x) 1 then Cst 5
  else if Nat.eqb (fst x) 2 then Cst 9 else LVar x.

(** Выбранное решение допустимо по уровням. *)
Lemma pkg_theta_scoped : scoped_instance pkg_theta.
Proof.
  intros [i l]. unfold pkg_theta. simpl.
  destruct (Nat.eqb i 0), (Nat.eqb i 1), (Nat.eqb i 2); simpl; auto.
Qed.

(** На старой границе решение совместимо с неканоническим входом. *)
Lemma pkg_noncanonical_factor :
  RulePreparationSymbolicInterface.symbolic_factor 2 pkg_theta pkg_noncanonical pkg_theta.
Proof.
  intros [i l] H. simpl in H.
  assert (i = 0 \/ i = 1) by lia. destruct H0 as [E|E];
    subst i; reflexivity.
Qed.

(** При пустом сопоставлении образ носителя в производной получается из
    [theta] свежего имени, а не из образа [Z]. Неиспользованный квантор
    всё равно сохраняется при закрытии списка оставшихся имён. *)
Example pkg_noncanonical_derived :
  RulePreparationSymbolicGeneralization.symbolic_derived pkg_theta
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0)))
    (pkg_offer (LVar (0, 0)) (LVar (2, 0)))
    (pkg_package (LVar (0, 0)) (LVar (2, 0))) [(2, 0)] [] =
  RulePreparationDerive.close_many [(2, 0)]
    (pkg_package (Cst 0) (Cst 9)).
Proof.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived, pkg_theta,
    pkg_offer, pkg_pair, pkg_package.
  cbn. repeat rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

Print Assumptions pkg_noncanonical_derived.
Print Assumptions pkg_theta_scoped.
Print Assumptions pkg_noncanonical_factor.

(** Открытый пакет с произвольным runtime-носителем; его идентификаторы
    никак не ограничены границей вывода. *)
Definition pkg_marked_package (c : nat) (h : runtime_term) : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := marked_translate_clause
       (pkg_package (Cst c) (lift_runtime h));
     marked_env := closed_environment |}.

(** Помеченное замыкание факта допустимости типа. *)
Definition pkg_marked_ok (t : nat) : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := MDAtom 3 (Cst t);
     marked_env := closed_environment |}.

(** Из открытого пакета и двух фактов получается публичный интерфейс
    нулевого ранга. У носителя нет условия [proof_term]: в обратной цепочке
    свидетелями служат только константы. *)
Lemma pkg_open_public_rank_zero :
  forall c h ctx bound level,
  In (pkg_marked_package c h) ctx ->
  In (pkg_marked_ok 2) ctx ->
  In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 bound level ctx Empty_set
    closed_environment (marked_translate_goal (pkg_public (Cst c))).
Proof.
  intros c h ctx bound level Pack Ok2 Ok3.
  exists 9. simpl.
  apply (RU_and 8 0 0 bound level ctx Empty_set closed_environment false).
  all: eapply RU_atom with (c := pkg_marked_package c h); [exact Pack|].
  all: unfold pkg_marked_package; simpl.
  all: apply RUB_and_r.
  all: eapply RUB_forall with (witness := Cst _).
  1,3: split; [intros i I; contradiction|simpl; auto].
  all: eapply RUB_rule; [reflexivity|].
  all: eapply (RU_and 3 0 0 bound level ctx _ _ false).
  all: try (eapply RU_atom with (c := pkg_marked_package c h);
    [exact Pack|]; unfold pkg_marked_package; simpl;
    apply RUB_and_l; eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_fact; reflexivity).
  - eapply RU_atom with (c := pkg_marked_ok 2); [exact Ok2|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
  - eapply RU_atom with (c := pkg_marked_ok 3); [exact Ok3|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
Qed.

Print Assumptions pkg_open_public_rank_zero.

(** Выбор публичной ветви сохраняет нулевой ранг при независимых границах.
    Остаточная подстановка применяется к носителю без ограничения снизу
    или сверху на идентификаторы её образов. *)
Corollary pkg_open_test_rank_zero :
  forall c h beta ctx bound m level,
  In (pkg_marked_package c (instance beta h)) ctx ->
  In (pkg_marked_ok 2) ctx ->
  In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 (Nat.max bound m) level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros c h beta ctx bound m level Pack Ok2 Ok3.
  destruct (pkg_open_public_rank_zero c (instance beta h) ctx
    (Nat.max bound m) level Pack Ok2 Ok3) as [height Der].
  exists (S height). simpl. apply RU_or_r. exact Der.
Qed.

Print Assumptions pkg_open_test_rank_zero.

(** Поднятие runtime-терма не вводит связанных имён. *)
Lemma pkg_lift_runtime : forall B (t : runtime_term),
  pkg_lift (lift_runtime (B := B) t) = lift_runtime t.
Proof.
  intros B t. induction t as [x|x|x|x|a IHa b IHb]; simpl;
    try reflexivity; try contradiction. now rewrite IHa, IHb.
Qed.

(** Подстановка в открытом пакете преобразует носитель целиком, одинаково
    в производителе и потребителе. *)
Lemma pkg_solution_package : forall rho c h,
  solution_clause rho
    (RuleTranslation.translate_clause
      (pkg_package (Cst c) (lift_runtime h) : RF.clause Empty_set)) =
  RuleTranslation.translate_clause
    (pkg_package (Cst c) (lift_runtime (instance rho h))).
Proof.
  intros rho c h. unfold pkg_package.
  rewrite !pkg_lift_runtime.
  cbn [RuleTranslation.translate_clause RuleTranslation.translate_goal
    solution_clause solution_goal solution_term pkg_pair].
  rewrite !RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  reflexivity.
Qed.

(** Внешний телескоп раскрывается одинаковыми допустимыми константами.
    Получающийся носитель может быть произвольным термом: одновременная
    подстановка применяется к обоим его вхождениям одинаково. *)
Lemma pkg_parallel_open :
  forall xs beta c h,
  NoDup xs ->
  pure_open_many (repeat (Cst 4) (length xs))
    (solution_clause beta
      (RuleTranslation.translate_clause
        (RulePreparationDerive.close_many xs
          (pkg_package (Cst c) (lift_runtime h) : RF.clause Empty_set)))) =
  Some (RuleTranslation.translate_clause
    (pkg_package (Cst c)
      (lift_runtime (instance
        (fun x => if in_dec variable_eq_dec x xs
          then quantified_witness_assignment xs
            (repeat (Cst 4) (length xs)) x
          else beta x) h)))).
Proof.
  intros xs beta c h ND.
  rewrite close_many_parallel_open; [|exact ND|apply repeat_length].
  rewrite pkg_solution_package. reflexivity.
Qed.

Print Assumptions pkg_lift_runtime.
Print Assumptions pkg_solution_package.
Print Assumptions pkg_parallel_open.

(** Все свидетели внешнего телескопа допустимы при любой границе вывода;
    допустимость образов [beta] здесь не используется. *)
Lemma pkg_parallel_witnesses_wf : forall (xs : list variable) bound level,
  Forall (proof_term bound level) (repeat (Cst 4) (length xs)).
Proof.
  intros xs bound level. apply Forall_forall. intros t InT.
  apply repeat_spec in InT. subst t. split.
  - intros i I. contradiction.
  - exact I.
Qed.

Print Assumptions pkg_parallel_witnesses_wf.

(** Помеченный перевод открытого пакета также коммутирует с произвольной
    одновременной подстановкой без ограничений на её образы. *)
Lemma pkg_marked_solution_package : forall rho c h,
  marked_solution_clause rho
    (marked_translate_clause
      (pkg_package (Cst c) (lift_runtime h) : RF.clause Empty_set)) =
  marked_translate_clause
    (pkg_package (Cst c) (lift_runtime (instance rho h))).
Proof.
  intros rho c h. unfold pkg_package.
  rewrite !pkg_lift_runtime.
  cbn [marked_translate_clause marked_translate_goal
    marked_solution_clause marked_solution_goal solution_term pkg_pair].
  rewrite !RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  reflexivity.
Qed.

(** Замыкание точного помеченного перевода после остаточной подстановки. *)
Definition pkg_solved_package (rho : variable -> runtime_term)
    (c : nat) (h : runtime_term) : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := marked_solution_clause rho
       (marked_translate_clause
         (pkg_package (Cst c) (lift_runtime h)));
     marked_env := closed_environment |}.

(** Для пустого телескопа закрытый пакет совпадает с открытым после
    применения подстановки; функциональная экстенсиональность не нужна. *)
Lemma pkg_solved_package_open : forall rho c h,
  pkg_solved_package rho c h = pkg_marked_package c (instance rho h).
Proof.
  intros rho c h. unfold pkg_solved_package, pkg_marked_package.
  now rewrite pkg_marked_solution_package.
Qed.

(** Частный случай пустого списка обобщения для настоящей подстановки:
    ранг нулевой независимо от образов остаточного решения. *)
Theorem pkg_empty_telescope_test_rank_zero :
  forall c h rho ctx bound m level,
  In (pkg_solved_package rho c h) ctx ->
  In (pkg_marked_ok 2) ctx -> In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 (Nat.max bound m) level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros c h rho ctx bound m level Pack Ok2 Ok3.
  rewrite pkg_solved_package_open in Pack.
  eapply pkg_open_test_rank_zero; eauto.
Qed.

Print Assumptions pkg_marked_solution_package.
Print Assumptions pkg_solved_package_open.
Print Assumptions pkg_empty_telescope_test_rank_zero.

(** Остаточная обратная цепочка после последовательного выбора свидетелей
    программных кванторов. Связанные имена остаются в лексическом
    окружении: синтаксическая подстановка здесь не выполняется. *)
Fixpoint pkg_ranked_spine (ws : list runtime_term) h rank bound level ctx
    {B} (env : environment B) (d : marked_clause B) p t : Prop :=
  match ws with
  | [] => ranked_uniform_back h rank bound level ctx B env d p t
  | w :: rest =>
      match d in marked_clause C return environment C -> Prop with
      | MDForall body => fun e =>
          pkg_ranked_spine rest h rank bound level ctx
            (extend_environment w e) body p t
      | _ => fun _ => False
      end env
  end.

(** Реальный обратный подъём по телескопу сохраняет ранг и добавляет ровно
    по одному уровню высоты на каждый выбранный программный квантор.
    Ни контекст, ни формула, ни окружение не обязаны быть корректными:
    достаточно допустимости самих свидетелей. *)
Lemma pkg_ranked_spine_back :
  forall ws h rank bound level ctx B (env : environment B) d p t,
  Forall (proof_term bound level) ws ->
  pkg_ranked_spine ws h rank bound level ctx env d p t ->
  ranked_uniform_back (length ws + h) rank bound level ctx B env d p t.
Proof.
  induction ws as [|w ws IH]; intros h rank bound level ctx B env d p t W S.
  - exact S.
  - inversion W as [|? ? HW HT]; subst.
    destruct d as [B q head|B body q head|B body|B left right];
      simpl in S; try contradiction.
    simpl. eapply RUB_forall; [exact HW|].
    eapply IH; eauto.
Qed.

(** Одинаковый вектор констант допустим независимо от границы и может
    использоваться как в ветви производителя, так и потребителя. *)
Corollary pkg_ranked_spine_back_four :
  forall (xs : list variable) h rank bound level ctx B
    (env : environment B) d p t,
  pkg_ranked_spine (repeat (Cst 4) (length xs)) h rank bound level
    ctx env d p t ->
  ranked_uniform_back (length xs + h) rank bound level ctx B env d p t.
Proof.
  intros xs h rank bound level ctx B env d p t S.
  pose proof (pkg_ranked_spine_back (repeat (Cst 4) (length xs))
    h rank bound level ctx B env d p t
    (pkg_parallel_witnesses_wf xs bound level) S) as Back.
  now rewrite repeat_length in Back.
Qed.

Print Assumptions pkg_ranked_spine_back.
Print Assumptions pkg_ranked_spine_back_four.

(** Однопеременный телескоп действительно связывает носитель: его значение
    при выборе программного квантора не берётся из остаточной подстановки. *)
Definition pkg_one_closed (rho : variable -> runtime_term) (c : nat)
    : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := marked_solution_clause rho
       (marked_translate_clause
         (RulePreparationDerive.close_many [(2, 0)]
           (pkg_package (Cst c) (LVar (2, 0)))));
     marked_env := closed_environment |}.

(** Для настоящего закрытия нетривиального носителя обе обратные цепочки
    используют одно и то же значение внешнего квантора. Подстановка [rho]
    остаётся произвольной, а граница и уровень не ограничивают её образы. *)
Theorem pkg_one_closed_test_rank_zero :
  forall rho c ctx bound level,
  In (pkg_one_closed rho c) ctx ->
  In (pkg_marked_ok 2) ctx ->
  In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 bound level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros rho c ctx bound level Pack Ok2 Ok3.
  exists 12. simpl. apply RU_or_r.
  apply (RU_and 10 0 0 bound level ctx Empty_set closed_environment false).
  all: eapply RU_atom with (c := pkg_one_closed rho c); [exact Pack|].
  all: unfold pkg_one_closed, pkg_package, pkg_pair; cbn.
  all: eapply RUB_forall with (witness := Cst 4);
    [split; [intros i I; contradiction|exact I]|].
  all: apply RUB_and_r.
  all: eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|].
  all: eapply RUB_rule; [reflexivity|].
  all: eapply (RU_and 4 0 0 bound level ctx _ _ false).
  all: try (eapply RU_atom with (c := pkg_one_closed rho c);
    [exact Pack|]; unfold pkg_one_closed, pkg_package, pkg_pair; cbn;
    eapply RUB_forall with (witness := Cst 4);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_and_l; eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_fact; reflexivity).
  - eapply RU_atom with (c := pkg_marked_ok 2); [exact Ok2|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
  - eapply RU_atom with (c := pkg_marked_ok 3); [exact Ok3|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
Qed.

Print Assumptions pkg_one_closed_test_rank_zero.

(** В носителе одновременно присутствуют обобщаемое имя и свободное имя,
    образ которого задаётся произвольной остаточной подстановкой. *)
Definition pkg_mixed_closed (rho : variable -> runtime_term) (c : nat)
    : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := marked_solution_clause rho
       (marked_translate_clause
         (RulePreparationDerive.close_many [(2, 0)]
           (pkg_package (Cst c)
             (Con (LVar (2, 0)) (LVar (100, 0))))));
     marked_env := closed_environment |}.

(** Свободная часть носителя может иметь произвольные идентификаторы и
    уровни; она не становится свидетелем ни одного квантора вывода. *)
Theorem pkg_mixed_closed_test_rank_zero :
  forall rho c ctx bound level,
  In (pkg_mixed_closed rho c) ctx ->
  In (pkg_marked_ok 2) ctx ->
  In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 bound level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros rho c ctx bound level Pack Ok2 Ok3.
  exists 12. simpl. apply RU_or_r.
  apply (RU_and 10 0 0 bound level ctx Empty_set closed_environment false).
  all: eapply RU_atom with (c := pkg_mixed_closed rho c); [exact Pack|].
  all: unfold pkg_mixed_closed, pkg_package, pkg_pair; cbn.
  all: eapply RUB_forall with (witness := Cst 4);
    [split; [intros i I; contradiction|exact I]|].
  all: apply RUB_and_r.
  all: eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|].
  all: eapply RUB_rule; [reflexivity|].
  all: eapply (RU_and 4 0 0 bound level ctx _ _ false).
  all: try (eapply RU_atom with (c := pkg_mixed_closed rho c);
    [exact Pack|]; unfold pkg_mixed_closed, pkg_package, pkg_pair; cbn;
    eapply RUB_forall with (witness := Cst 4);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_and_l; eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_fact; reflexivity).
  - eapply RU_atom with (c := pkg_marked_ok 2); [exact Ok2|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
  - eapply RU_atom with (c := pkg_marked_ok 3); [exact Ok3|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
Qed.

Print Assumptions pkg_mixed_closed_test_rank_zero.

(** Синтаксический признак наличия нужного числа программных кванторов:
    формулы за телескопом и значения свидетелей не ограничиваются. *)
Fixpoint pkg_has_marked_spine (ws : list runtime_term) {B}
    (d : marked_clause B) : Prop :=
  match ws with
  | [] => True
  | _ :: rest =>
      match d with
      | MDForall body => pkg_has_marked_spine rest body
      | _ => False
      end
  end.

(** Успешное раскрытие стёртого синтаксиса устанавливает наличие всех тех
    же кванторов в помеченном синтаксисе, не сравнивая метки и окружения. *)
Lemma pkg_open_many_has_marked_spine :
  forall ws B (d : marked_clause B) opened,
  pure_open_many ws (erase_clause d) = Some opened ->
  pkg_has_marked_spine ws d.
Proof.
  induction ws as [|w ws IH]; intros B d opened Open; simpl; [exact I|].
  destruct d as [B p t|B g p t|B body|B a b]; simpl in Open;
    try discriminate.
  destruct (pure_open_many ws (erase_clause body)) eqn:Tail;
    try discriminate.
  eapply IH; exact Tail.
Qed.

(** Конкретная производная Package имеет полный помеченный телескоп после
    произвольной остаточной подстановки. Этим устанавливается структурная
    часть моста от [pkg_parallel_open] к [pkg_ranked_spine_back]. *)
Lemma pkg_closed_has_marked_spine :
  forall xs beta c h,
  NoDup xs ->
  pkg_has_marked_spine (repeat (Cst 4) (length xs))
    (marked_solution_clause beta
      (marked_translate_clause
        (RulePreparationDerive.close_many xs
          (pkg_package (Cst c) (lift_runtime h) : RF.clause Empty_set)))).
Proof.
  intros xs beta c h ND.
  eapply pkg_open_many_has_marked_spine.
  rewrite (proj2 erase_marked_solution), (proj2 erase_marked_translate).
  apply pkg_parallel_open. exact ND.
Qed.

Print Assumptions pkg_open_many_has_marked_spine.
Print Assumptions pkg_closed_has_marked_spine.

(** Раскрытие одной связанной позиции в голове атома равносильно чтению
    исходной головы в расширенном окружении. Ограничения корректности
    терма, окружения и свидетеля для этого равенства не нужны. *)
Lemma pkg_open_head_environment :
  forall B (head : term (option B)) (env : environment B) w,
  instantiate env
    (RuleInstantiation.rename_open_term (fun x : option B => x) w head) =
  instantiate (extend_environment w env) head.
Proof.
  intros B head env w.
  rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
  apply instantiate_environment_pointwise. intros [x|]; reflexivity.
Qed.

(** Обратный перенос открытой головы факта через один квантор не требует
    ограничивать содержащиеся в голове runtime-термы. *)
Lemma pkg_open_fact_back :
  forall B (head : term (option B)) (env : environment B) w
    h bound level ctx p target,
  instantiate env
    (RuleInstantiation.rename_open_term (fun x : option B => x) w head) =
    target ->
  ranked_uniform_back h 0 bound level ctx (option B)
    (extend_environment w env) (MDAtom p head) p target.
Proof.
  intros B head env w h bound level ctx p target Eq.
  apply RUB_fact. now rewrite <- pkg_open_head_environment.
Qed.

Print Assumptions pkg_open_head_environment.
Print Assumptions pkg_open_fact_back.

(** Поднятие терма под квантор сохраняет его runtime-значение независимо
    от значения нового связанного имени. *)
Lemma pkg_instantiate_lift :
  forall B (t : term B) (env : environment B) w,
  instantiate (extend_environment w env) (pkg_lift t) = instantiate env t.
Proof.
  intros B t. induction t; intros env w; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Открытый помеченный пакет в произвольном лексическом окружении. *)
Definition pkg_env_package B (env : environment B) (c h : term B)
    : marked_closure :=
  {| marked_binders := B;
     marked_body := marked_translate_clause (pkg_package c h);
     marked_env := env |}.

(** Пакет может использовать связанные имена с любыми runtime-значениями;
    два его компонента читают носитель из одного и того же окружения. *)
Theorem pkg_env_public_rank_zero :
  forall B (env : environment B) c h ctx bound level,
  In (pkg_env_package B env c h) ctx ->
  In (pkg_marked_ok 2) ctx ->
  In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 bound level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (pkg_public (lift_runtime (instantiate env c)))).
Proof.
  intros B env c h ctx bound level Pack Ok2 Ok3.
  exists 9. simpl.
  apply (RU_and 8 0 0 bound level ctx Empty_set closed_environment false).
  all: eapply RU_atom with (c := pkg_env_package B env c h); [exact Pack|].
  all: unfold pkg_env_package; simpl.
  all: apply RUB_and_r.
  all: eapply RUB_forall with (witness := Cst _).
  1,3: split; [intros i I; contradiction|exact I].
  all: eapply RUB_rule.
  1,3: simpl; rewrite pkg_instantiate_lift, instantiate_lift_runtime;
    reflexivity.
  all: eapply (RU_and 3 0 0 bound level ctx _ _ false).
  all: try (eapply RU_atom with (c := pkg_env_package B env c h);
    [exact Pack|]; unfold pkg_env_package; simpl;
    apply RUB_and_l; eapply RUB_forall with (witness := Cst _);
    [split; [intros i I; contradiction|exact I]|];
    apply RUB_fact; simpl; rewrite !pkg_instantiate_lift; reflexivity).
  - eapply RU_atom with (c := pkg_marked_ok 2); [exact Ok2|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
  - eapply RU_atom with (c := pkg_marked_ok 3); [exact Ok3|].
    unfold pkg_marked_ok; simpl. apply RUB_fact. reflexivity.
Qed.

Print Assumptions pkg_instantiate_lift.
Print Assumptions pkg_env_public_rank_zero.

(** Закрытие имени коммутирует с подъёмом терма через внутренний квантор. *)
Lemma pkg_close_lift :
  forall B (t : term B) x sh ms,
  RulePreparationDerive.closeTerm x (RulePreparationDerive.shLift sh)
    (RulePreparationDerive.ms_lift ms) (pkg_lift t) =
  pkg_lift (RulePreparationDerive.closeTerm x sh ms t).
Proof.
  intros B t. induction t; intros x sh ms; simpl; try reflexivity.
  - destruct (variable_eq_dec v x); reflexivity.
  - now rewrite IHt1, IHt2.
Qed.

(** Закрытие сохраняет парную структуру Package и преобразует носитель
    одинаково в обеих компонентах. *)
Lemma pkg_close_package :
  forall B (h : term B) c x sh ms,
  RulePreparationDerive.closeCen x sh ms (pkg_package (Cst c) h) =
  pkg_package (Cst c) (RulePreparationDerive.closeTerm x sh ms h).
Proof.
  intros. unfold pkg_package, pkg_pair. simpl.
  now rewrite !pkg_close_lift.
Qed.

(** Форма пакета под любым числом программных кванторов. *)
Inductive pkg_clause_shape (c : nat) : forall B, RF.clause B -> Prop :=
| pkg_shape_base : forall B (h : term B),
    pkg_clause_shape c B (pkg_package (Cst c) h)
| pkg_shape_forall : forall B (d : RF.clause (option B)),
    pkg_clause_shape c (option B) d ->
    pkg_clause_shape c B (RF.DForall d).

(** Закрытие произвольного имени не меняет форму пакета. *)
Lemma pkg_shape_close :
  forall c B (d : RF.clause B), pkg_clause_shape c B d ->
  forall x sh ms,
  pkg_clause_shape c (option B) (RulePreparationDerive.closeCen x sh ms d).
Proof.
  intros c B d Shape. induction Shape; intros x sh ms.
  - rewrite pkg_close_package. constructor.
  - simpl. constructor. apply IHShape.
Qed.

(** Произвольный список обобщения сохраняет форму пакета. *)
Lemma pkg_shape_close_many :
  forall xs c B (h : term B),
  pkg_clause_shape c B
    (RulePreparationDerive.close_many xs (pkg_package (Cst c) h)).
Proof.
  intros xs c B h. induction xs as [|x xs IH]; simpl.
  - constructor.
  - constructor. unfold RulePreparationDerive.close_body.
    now apply pkg_shape_close.
Qed.

Print Assumptions pkg_close_lift.
Print Assumptions pkg_close_package.
Print Assumptions pkg_shape_close_many.

(** Логическая подстановка коммутирует с подъёмом связанных имён. *)
Lemma pkg_solution_lift :
  forall B (t : term B) rho,
  solution_term rho (pkg_lift t) = pkg_lift (solution_term rho t).
Proof.
  intros B t. induction t; intros rho; simpl; try reflexivity.
  - symmetry. apply pkg_lift_runtime.
  - now rewrite IHt1, IHt2.
Qed.

(** Подстановка преобразует общий открытый Package, сохраняя его структуру. *)
Lemma pkg_marked_solution_general :
  forall B (h : term B) c rho,
  marked_solution_clause rho
    (marked_translate_clause (pkg_package (Cst c) h)) =
  marked_translate_clause (pkg_package (Cst c) (solution_term rho h)).
Proof.
  intros. unfold pkg_package, pkg_pair. simpl.
  now rewrite !pkg_solution_lift.
Qed.

(** Помеченная форма пакета под программными кванторами. *)
Inductive pkg_marked_shape (c : nat) : forall B, marked_clause B -> Prop :=
| pkg_marked_shape_base : forall B (h : term B),
    pkg_marked_shape c B (marked_translate_clause (pkg_package (Cst c) h))
| pkg_marked_shape_forall : forall B (d : marked_clause (option B)),
    pkg_marked_shape c (option B) d ->
    pkg_marked_shape c B (MDForall d).

(** Перевод сохраняет форму пакета и метки его обычной конъюнкции. *)
Lemma pkg_shape_marked :
  forall c B (d : RF.clause B), pkg_clause_shape c B d ->
  pkg_marked_shape c B (marked_translate_clause d).
Proof.
  intros c B d Shape. induction Shape; simpl.
  - constructor.
  - now constructor.
Qed.

(** Любая остаточная подстановка сохраняет форму помеченного пакета. *)
Lemma pkg_marked_shape_solution :
  forall c B (d : marked_clause B), pkg_marked_shape c B d ->
  forall rho, pkg_marked_shape c B (marked_solution_clause rho d).
Proof.
  intros c B d Shape. induction Shape; intros rho.
  - rewrite pkg_marked_solution_general. constructor.
  - simpl. constructor. apply IHShape.
Qed.

(** Настоящий результат закрытия и подстановки имеет требуемую форму без
    предположений о носителе, границе или уникальности имён в списке. *)
Lemma pkg_closed_marked_shape :
  forall xs c B (h : term B) rho,
  pkg_marked_shape c B
    (marked_solution_clause rho (marked_translate_clause
      (RulePreparationDerive.close_many xs (pkg_package (Cst c) h)))).
Proof.
  intros. apply pkg_marked_shape_solution, pkg_shape_marked.
  apply pkg_shape_close_many.
Qed.

Print Assumptions pkg_solution_lift.
Print Assumptions pkg_marked_solution_general.
Print Assumptions pkg_closed_marked_shape.

(** Значение носителя после специализации всех внешних кванторов одним и
    тем же свидетелем [4]. Никакой корректности окружения не требуется. *)
Inductive pkg_shape_value (c : nat) :
    forall B, environment B -> marked_clause B -> runtime_term -> Prop :=
| pkg_value_base : forall B (env : environment B) (h : term B),
    pkg_shape_value c B env (marked_translate_clause (pkg_package (Cst c) h))
      (instantiate env h)
| pkg_value_forall : forall B (env : environment B) d value,
    pkg_shape_value c (option B) (extend_environment (Cst 4) env) d value ->
    pkg_shape_value c B env (MDForall d) value.

(** Для каждой формы вычисляется согласованное значение носителя. *)
Lemma pkg_shape_has_value :
  forall c B (d : marked_clause B), pkg_marked_shape c B d ->
  forall env, exists value, pkg_shape_value c B env d value.
Proof.
  intros c B d Shape. induction Shape; intros env.
  - eexists. constructor.
  - destruct (IHShape (extend_environment (Cst 4) env)) as [value Value].
    exists value. now constructor.
Qed.

(** Производитель выдаёт оба типа с одним и тем же значением носителя. *)
Lemma pkg_shape_producer :
  forall c B (env : environment B) d value,
  pkg_shape_value c B env d value ->
  forall bound level ctx,
  exists height, forall ty,
    ranked_uniform_back height 0 bound level ctx B env d 1
      (Con (Con (Cst c) value) (Con (Cst ty) (Cst ty))).
Proof.
  intros c B env d value Value. induction Value;
    intros bound level ctx.
  - exists 2. intro ty. simpl. apply RUB_and_l.
    eapply RUB_forall with (witness := Cst ty).
    + split; [intros i I; contradiction|exact I].
    + apply RUB_fact. simpl. now rewrite pkg_instantiate_lift.
  - destruct (IHValue bound level ctx) as [height Back].
    exists (S height). intro ty.
    eapply RUB_forall with (witness := Cst 4).
    + split; [intros i I; contradiction|exact I].
    + apply Back.
Qed.

Print Assumptions pkg_shape_has_value.
Print Assumptions pkg_shape_producer.

(** Потребитель использует тот же носитель, что и заданная цепочка
    производителя; все выбранные свидетели являются константами. *)
Lemma pkg_shape_consumer :
  forall c B (env : environment B) d value,
  pkg_shape_value c B env d value ->
  forall bound level ctx root hp,
  In root ctx ->
  In (pkg_marked_ok 2) ctx -> In (pkg_marked_ok 3) ctx ->
  (forall ty, ranked_uniform_back hp 0 bound level ctx
    (marked_binders root) (marked_env root) (marked_body root) 1
    (Con (Con (Cst c) value) (Con (Cst ty) (Cst ty)))) ->
  exists height, forall ty,
  (ty = 2 \/ ty = 3) ->
  ranked_uniform_back height 0 bound level ctx B env d 2
    (Con (Cst c) (Cst ty)).
Proof.
  intros c B env d value Value. induction Value;
    intros bound level ctx root hp Root Ok2 Ok3 Producer.
  - exists (S (S (S (S (S hp))))). intros ty Ty.
    simpl. apply RUB_and_r.
    eapply RUB_forall with (witness := Cst ty).
    + split; [intros i I; contradiction|exact I].
    + eapply RUB_rule; [reflexivity|].
      apply (RU_and (S hp) 0 0 bound level ctx _ _ false).
      * eapply RU_atom with (c := root); [exact Root|].
        simpl. rewrite pkg_instantiate_lift. apply Producer.
      * destruct Ty as [E|E]; subst ty.
        -- eapply RU_atom with (c := pkg_marked_ok 2); [exact Ok2|].
           simpl. apply RUB_fact. reflexivity.
        -- eapply RU_atom with (c := pkg_marked_ok 3); [exact Ok3|].
           simpl. apply RUB_fact. reflexivity.
  - destruct (IHValue bound level ctx root hp Root Ok2 Ok3 Producer)
      as [height Back].
    exists (S height). intros ty Ty.
    eapply RUB_forall with (witness := Cst 4).
    + split; [intros i I; contradiction|exact I].
    + now apply Back.
Qed.

Print Assumptions pkg_shape_consumer.

(** Замыкание настоящего помеченного результата закрытия и остаточной
    подстановки; список допускает и повторения имён. *)
Definition pkg_closed_package (xs : list variable)
    (beta : variable -> runtime_term) (c : nat) (h : runtime_term)
    : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := marked_solution_clause beta
       (marked_translate_clause
         (RulePreparationDerive.close_many xs
           (pkg_package (Cst c) (lift_runtime h))));
     marked_env := closed_environment |}.

(** Общий вывод публичной ветви из закрытого Package и двух фактов OK.
    В обоих применениях пакета каждый внешний квантор специализируется
    константой [4], а внутренний квантор — соответственно [2] или [3].
    Ранг равен нулю; носитель, подстановка и граница произвольны.
    В отличие от леммы параллельного раскрытия повторы [xs] допустимы:
    каждая позиция телескопа получает одинаковую константу. *)
Theorem pkg_closed_test_rank_zero :
  forall xs beta c h ctx bound level,
  In (pkg_closed_package xs beta c h) ctx ->
  In (pkg_marked_ok 2) ctx -> In (pkg_marked_ok 3) ctx ->
  exists height, ranked_uniform height 0 bound level ctx Empty_set
    closed_environment
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros xs beta c h ctx bound level Pack Ok2 Ok3.
  set (root := pkg_closed_package xs beta c h) in *.
  assert (Shape : pkg_marked_shape c Empty_set (marked_body root)).
  { unfold root, pkg_closed_package. simpl. apply pkg_closed_marked_shape. }
  destruct (pkg_shape_has_value c Empty_set (marked_body root) Shape
    (marked_env root)) as [value Value].
  destruct (pkg_shape_producer c Empty_set (marked_env root) (marked_body root)
    value Value bound level ctx) as [hp Producer].
  destruct (pkg_shape_consumer c Empty_set (marked_env root) (marked_body root)
    value Value bound level ctx root hp Pack Ok2 Ok3 Producer)
    as [hc Consumer].
  exists (S (S (S hc))). simpl. apply RU_or_r.
  apply (RU_and (S hc) 0 0 bound level ctx Empty_set closed_environment false).
  - eapply RU_atom with (c := root); [exact Pack|].
    simpl. apply Consumer. now left.
  - eapply RU_atom with (c := root); [exact Pack|].
    simpl. apply Consumer. now right.
Qed.

Print Assumptions pkg_closed_test_rank_zero.

(** Подстановка расширенного языка сохраняет обе компоненты Package. *)
Lemma pkg_sigma_package :
  forall B (c h : term B) rho,
  RulePreparationDerive.sigma_subst_clause rho (pkg_package c h) =
  pkg_package (solution_term rho c) (solution_term rho h).
Proof.
  intros. unfold pkg_package, pkg_pair. simpl.
  now rewrite !pkg_solution_lift.
Qed.

(** Подготовка всегда раскрывает заключение одной свежей переменной;
    конкретный результат полного matcher здесь не ограничивается. *)
Lemma pkg_prepare_opened :
  forall old level initial vs a d matching,
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  vs = [(old, level)] /\
  a = pkg_offer (LVar (0, 0)) (LVar (old, level)) /\
  d = pkg_package (LVar (0, 0)) (LVar (old, level)).
Proof.
  intros old level initial vs a d matching Prep.
  unfold symbolic_prepare in Prep. cbn zeta in Prep.
  match type of Prep with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prep; subst. unfold symbolic_fresh in *.
  cbn in *. rewrite !Nat.add_0_r in *. repeat split; reflexivity.
Qed.

Print Assumptions pkg_sigma_package.
Print Assumptions pkg_prepare_opened.

(** Полный matcher при положительной старой границе не записывает [X]:
    его разрешённая область состоит только из свежего имени. *)
Lemma pkg_prepare_x_unmatched :
  forall old level initial vs a d matching,
  0 < old ->
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  StoreImpl.lookup (0, 0) matching = None.
Proof.
  intros old level initial vs a d matching Old Prep.
  unfold symbolic_prepare in Prep. cbn zeta in Prep.
  match type of Prep with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prep; subst.
  destruct (StoreImpl.lookup (0, 0) matching) eqn:Lookup; [|reflexivity].
  pose proof (proj1 RuleMatchingSyntaxFullSpec.matching_full_exact_new_domain
    _ _ _ _ _ _ _ _ Matched (0, 0) (StoreImpl.lookup_empty (0, 0)))
    as Domain.
  destruct (proj1 Domain (ex_intro _ r Lookup)) as [Member _].
  unfold symbolic_fresh in Member. simpl in Member.
  rewrite Nat.add_0_r in Member.
  destruct Member as [E|[]]. inversion E. lia.
Qed.

Print Assumptions pkg_prepare_x_unmatched.

(** Точная форма символической производной после произвольной допустимой
    подготовки. Носитель вычисляется в порядке «matcher, затем theta»;
    он не отождествляется с образом [Z]. *)
Lemma pkg_prepared_derived_exact :
  forall old level initial vs a d matching theta ctx c,
  0 < old ->
  theta (0, 0) = Cst c ->
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  exists xs,
  RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx =
  RulePreparationDerive.close_many xs
    (pkg_package (Cst c)
      (lift_runtime (instance theta
        (match StoreImpl.lookup (old, level) matching with
         | Some t => t | None => LVar (old, level) end)))).
Proof.
  intros old level initial vs a d matching theta ctx c Old X Prep.
  pose proof (pkg_prepare_x_unmatched old level initial vs a d matching
    Old Prep) as NotX.
  destruct (pkg_prepare_opened old level initial vs a d matching Prep)
    as [V [A D]]. subst vs a d.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  eexists. rewrite !pkg_sigma_package. simpl.
  rewrite NotX. simpl. rewrite X.
  rewrite RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  reflexivity.
Qed.

Print Assumptions pkg_prepared_derived_exact.

(** Без каких-либо ограничений на область matcher производная остаётся
    закрытием Package от двух явно подставленных runtime-термов. *)
Lemma pkg_prepared_derived_any :
  forall old level initial vs a d matching theta ctx,
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  exists xs,
  RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx =
  RulePreparationDerive.close_many xs
    (pkg_package
      (lift_runtime (instance theta
        (match StoreImpl.lookup (0, 0) matching with
         | Some t => t | None => LVar (0, 0) end)))
      (lift_runtime (instance theta
        (match StoreImpl.lookup (old, level) matching with
         | Some t => t | None => LVar (old, level) end)))).
Proof.
  intros old level initial vs a d matching theta ctx Prep.
  destruct (pkg_prepare_opened old level initial vs a d matching Prep)
    as [V [A D]]. subst vs a d.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  eexists. rewrite !pkg_sigma_package. simpl.
  rewrite !RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  reflexivity.
Qed.

(** Корректность исходной конструкции требует существования обоих старых
    логических имён, поэтому свежий идентификатор больше единицы. *)
Lemma pkg_rule_old_bound : forall old level,
  RF.goal_wf old level pkg_rule -> 2 <= old.
Proof.
  intros old level W. unfold pkg_rule, pkg_offer, pkg_pair in W.
  simpl in W. intuition lia.
Qed.

Print Assumptions pkg_prepared_derived_any.
Print Assumptions pkg_rule_old_bound.

(** Запрос действительно выводим для обоих производителей программы;
    носитель выбран константой, а оба факта OK используются в теле. *)
Lemma pkg_program_offer :
  forall bound level c,
  (c = 0 \/ c = 1) ->
  uniform bound level
    (RuleTranslationContext.translate_context pkg_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal (pkg_offer (Cst c) (Cst 5))).
Proof.
  intros bound level c Choice.
  eapply U_atom with
    (c := RuleTranslationContext.translate_closure (pkg_producer c)).
  - unfold RuleTranslationContext.translate_context, pkg_program.
    apply in_map. simpl. destruct Choice as [E|E]; subst c; auto.
  - unfold RuleTranslationContext.translate_closure, pkg_producer.
    simpl. eapply UB_forall with (witness := Cst 5).
    + split; [intros i I; contradiction|exact I].
    + eapply UB_rule; [reflexivity|].
      apply U_and.
      * eapply U_atom with
          (c := RuleTranslationContext.translate_closure (pkg_ok 2)).
        -- unfold RuleTranslationContext.translate_context, pkg_program.
           simpl. auto.
        -- unfold RuleTranslationContext.translate_closure, pkg_ok.
           simpl. apply UB_fact. reflexivity.
      * eapply U_atom with
          (c := RuleTranslationContext.translate_closure (pkg_ok 3)).
        -- unfold RuleTranslationContext.translate_context, pkg_program.
           simpl. auto.
        -- unfold RuleTranslationContext.translate_closure, pkg_ok.
           simpl. apply UB_fact. reflexivity.
Qed.

Print Assumptions pkg_program_offer.

(** Список голов программной формулы учитывает оба конъюнкта и все
    программные кванторы, но не включает атомы целей в теле правила. *)
Fixpoint pkg_heads {B} (d : RF.clause B) : list nat :=
  match d with
  | RF.DAtom p _ | RF.DImplies _ p _ => [p]
  | RF.DForall body => pkg_heads body
  | RF.DAnd a b => pkg_heads a ++ pkg_heads b
  end.

(** Подстановка не изменяет предикаты голов. *)
Lemma pkg_heads_sigma :
  forall B (d : RF.clause B) sigma,
  pkg_heads (RulePreparationDerive.sigma_subst_clause sigma d) = pkg_heads d.
Proof.
  fix IH 2. intros B d sigma. destruct d; simpl; try reflexivity.
  - apply IH.
  - now rewrite !IH.
Qed.

(** Закрытие одного имени не изменяет предикаты голов. *)
Lemma pkg_heads_close :
  forall B (d : RF.clause B) x sh ms,
  pkg_heads (RulePreparationDerive.closeCen x sh ms d) = pkg_heads d.
Proof.
  fix IH 2. intros B d x sh ms. destruct d; simpl; try reflexivity.
  - apply IH.
  - now rewrite !IH.
Qed.

(** Закрытие любого списка имён сохраняет головы производной. *)
Lemma pkg_heads_close_many :
  forall xs B (d : RF.clause B),
  pkg_heads (RulePreparationDerive.close_many xs d) = pkg_heads d.
Proof.
  induction xs as [|x xs IH]; intros B d; simpl; [reflexivity|].
  unfold RulePreparationDerive.close_body.
  rewrite pkg_heads_close. apply IH.
Qed.

(** Всякая конкретная производная имеет ровно головы Stored и Usable.
    Результат не ограничивает matcher, его образы, окружение или theta. *)
Lemma pkg_prepared_derived_heads :
  forall old level initial vs a d matching theta ctx,
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  pkg_heads (RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx) = [1; 2].
Proof.
  intros old level initial vs a d matching theta ctx Prep.
  destruct (pkg_prepare_opened old level initial vs a d matching Prep)
    as [V [A D]]. subst vs a d.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  rewrite pkg_heads_close_many, !pkg_heads_sigma.
  reflexivity.
Qed.

Print Assumptions pkg_heads_sigma.
Print Assumptions pkg_heads_close.
Print Assumptions pkg_heads_close_many.
Print Assumptions pkg_prepared_derived_heads.

(** Упакованное отношение голов не требует равенства типов связанных имён. *)
Definition pkg_child_heads_property (parent child : symbolic_formula) : Prop :=
  match parent, child with
  | Symbolic_clause _ d, Symbolic_clause _ e =>
      forall p, In p (pkg_heads e) -> In p (pkg_heads d)
  | _, _ => True
  end.

(** Программная непосредственная подформула не создаёт новых голов:
    снятие [DForall] и выбор ветви [DAnd] лишь выбирают старые головы. *)
Lemma pkg_child_heads :
  forall parent child, symbolic_child parent child ->
  pkg_child_heads_property parent child.
Proof.
  intros parent child Child. destruct Child; simpl; auto using in_or_app.
Qed.

Print Assumptions pkg_child_heads.

(** В производных допустимы только программные головы Stored и Usable;
    цели в их телах не содержат вложенных конструкций [GRule]. *)
Fixpoint pkg_tame_goal {B} (g : RF.goal B) : bool :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => true
  | RF.GAnd a b | RF.GOr a b => pkg_tame_goal a && pkg_tame_goal b
  | RF.GExists a | RF.GForall a => pkg_tame_goal a
  | RF.GImplies d a => pkg_tame_clause d && pkg_tame_goal a
  | RF.GRule _ _ _ _ _ => false
  end
with pkg_tame_clause {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom p _ => Nat.eqb p 1 || Nat.eqb p 2
  | RF.DImplies g p _ =>
      (Nat.eqb p 1 || Nat.eqb p 2) && pkg_tame_goal g
  | RF.DForall a => pkg_tame_clause a
  | RF.DAnd a b => pkg_tame_clause a && pkg_tame_clause b
  end.

(** Одновременная подстановка сохраняет точный вычислимый классификатор. *)
Lemma pkg_tame_sigma :
  (forall B (g : RF.goal B) rho,
    pkg_tame_goal (RulePreparationDerive.sigma_subst_goal rho g) =
      pkg_tame_goal g) /\
  (forall B (d : RF.clause B) rho,
    pkg_tame_clause (RulePreparationDerive.sigma_subst_clause rho d) =
      pkg_tame_clause d).
Proof.
  apply RF.formula_mutual_ind; simpl; intros;
    repeat match goal with
    | H : forall rho, _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Закрытие сохраняет классификатор у формул без вложенного [GRule].
    Эта лемма проходит через тела программных импликаций. *)
Lemma pkg_tame_close :
  (forall B (g : RF.goal B), pkg_tame_goal g = true ->
    forall x sh ms,
    pkg_tame_goal (RulePreparationDerive.closeGen x sh ms g) = true) /\
  (forall B (d : RF.clause B), pkg_tame_clause d = true ->
    forall x sh ms,
    pkg_tame_clause (RulePreparationDerive.closeCen x sh ms d) = true).
Proof.
  apply RF.formula_mutual_ind; simpl; intros;
    repeat rewrite Bool.andb_true_iff in *;
    try discriminate; intuition eauto.
Qed.

(** Закрытие списка имён не создаёт запрещённых голов и новых [GRule]. *)
Lemma pkg_tame_close_many :
  forall xs B (d : RF.clause B),
  pkg_tame_clause d = true ->
  pkg_tame_clause (RulePreparationDerive.close_many xs d) = true.
Proof.
  induction xs as [|x xs IH]; intros B d Tame; simpl; [exact Tame|].
  unfold RulePreparationDerive.close_body.
  apply (proj2 pkg_tame_close). now apply IH.
Qed.

(** Всякая символическая производная этого правила вместе с её телами
    удовлетворяет классификатору, независимо от matcher и подстановок. *)
Lemma pkg_prepared_derived_tame :
  forall old level initial vs a d matching theta ctx,
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  pkg_tame_clause (RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx) = true.
Proof.
  intros old level initial vs a d matching theta ctx Prep.
  destruct (pkg_prepare_opened old level initial vs a d matching Prep)
    as [V [A D]]. subst vs a d.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  apply pkg_tame_close_many.
  rewrite !(proj2 pkg_tame_sigma). reflexivity.
Qed.

Print Assumptions pkg_tame_sigma.
Print Assumptions pkg_tame_close.
Print Assumptions pkg_tame_close_many.
Print Assumptions pkg_prepared_derived_tame.

(** Проверка над объединением категорий целей и программных формул. *)
Definition pkg_tame_formula (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_goal _ g => pkg_tame_goal g
  | Symbolic_clause _ d => pkg_tame_clause d
  end.

(** Любая непосредственная подформула классифицированной производной
    остаётся классифицированной, включая тело программной импликации. *)
Lemma pkg_tame_child :
  forall parent child, symbolic_child parent child ->
  pkg_tame_formula parent = true -> pkg_tame_formula child = true.
Proof.
  intros parent child Child. destruct Child; simpl;
    repeat rewrite Bool.andb_true_iff; intuition discriminate.
Qed.

(** Следовательно, из классифицированной производной нельзя получить
    ни новую подформулу [GRule], ни программную голову Offer или OK. *)
Lemma pkg_tame_no_rule :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B)) d k,
  pkg_tame_formula (Symbolic_goal B (RF.GRule q n a d k)) <> true.
Proof. intros. discriminate. Qed.

(** Головы классифицированной производной имеют только номера 1 или 2. *)
Lemma pkg_tame_heads :
  forall B (d : RF.clause B), pkg_tame_clause d = true ->
  forall p, In p (pkg_heads d) -> p = 1 \/ p = 2.
Proof.
  fix IH 2. intros B d Tame p Member.
  destruct d; simpl in *.
  - destruct Member as [E|[]]. subst p.
    apply Bool.orb_true_iff in Tame.
    destruct Tame as [E|E]; apply Nat.eqb_eq in E; auto.
  - apply Bool.andb_true_iff in Tame as [Head _].
    destruct Member as [E|[]]. subst p.
    apply Bool.orb_true_iff in Head.
    destruct Head as [E|E]; apply Nat.eqb_eq in E; auto.
  - eapply IH; eauto.
  - apply Bool.andb_true_iff in Tame as [Left Right].
    apply in_app_or in Member as [LeftIn|RightIn]; eauto.
Qed.

Print Assumptions pkg_tame_child.
Print Assumptions pkg_tame_no_rule.
Print Assumptions pkg_tame_heads.

(** Переименование и раскрытие связанных имён сохраняют классификатор. *)
Lemma pkg_tame_rename_open :
  (forall B (g : RF.goal B), pkg_tame_goal g = true ->
    forall C (pm : B -> option C) w,
    pkg_tame_goal (RuleInstantiation.rename_open_goal pm w g) = true) /\
  (forall B (d : RF.clause B), pkg_tame_clause d = true ->
    forall C (pm : B -> option C) w,
    pkg_tame_clause (RuleInstantiation.rename_open_clause pm w d) = true).
Proof.
  apply RF.formula_mutual_ind; simpl; intros;
    repeat rewrite Bool.andb_true_iff in *;
    try discriminate; intuition eauto.
Qed.

(** Подготовительное раскрытие произвольного телескопа сохраняет
    классификатор заключения. *)
Lemma pkg_tame_open_telescope :
  forall n B (d : RF.clause (RF.binders n B)) default ts,
  pkg_tame_clause d = true ->
  pkg_tame_clause
    (RuleInstantiation.open_telescope_clause default ts n d) = true.
Proof.
  induction n as [|n IH]; intros B d default ts Tame; simpl.
  - exact Tame.
  - apply IH. unfold RuleInstantiation.open_clause.
    now apply (proj2 pkg_tame_rename_open).
Qed.

(** Каждый встречающийся [GRule] обязан иметь классифицированное
    заключение; проверка рекурсивно охватывает все подформулы. *)
Fixpoint pkg_good_goal {B} (g : RF.goal B) : bool :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => true
  | RF.GAnd a b | RF.GOr a b => pkg_good_goal a && pkg_good_goal b
  | RF.GExists a | RF.GForall a => pkg_good_goal a
  | RF.GImplies d a => pkg_good_clause d && pkg_good_goal a
  | RF.GRule q _ a d k =>
      pkg_tame_clause d && pkg_good_goal q && pkg_good_goal a &&
      pkg_good_clause d && pkg_good_goal k
  end
with pkg_good_clause {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom _ _ => true
  | RF.DImplies g _ _ => pkg_good_goal g
  | RF.DForall a => pkg_good_clause a
  | RF.DAnd a b => pkg_good_clause a && pkg_good_clause b
  end.

(** Проверка применима к объединённому типу символических формул. *)
Definition pkg_good_formula (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_goal _ g => pkg_good_goal g
  | Symbolic_clause _ d => pkg_good_clause d
  end.

(** Проверка наследуется всеми непосредственными подформулами. *)
Lemma pkg_good_child :
  forall parent child, symbolic_child parent child ->
  pkg_good_formula parent = true -> pkg_good_formula child = true.
Proof.
  intros parent child Child. destruct Child; simpl;
    repeat rewrite Bool.andb_true_iff; intuition discriminate.
Qed.

(** Классифицированная формула не содержит [GRule] и потому автоматически
    удовлетворяет более слабой рекурсивной проверке. *)
Lemma pkg_tame_good :
  (forall B (g : RF.goal B), pkg_tame_goal g = true -> pkg_good_goal g = true) /\
  (forall B (d : RF.clause B),
    pkg_tame_clause d = true -> pkg_good_clause d = true).
Proof.
  apply RF.formula_mutual_ind; simpl; intros;
    repeat rewrite Bool.andb_true_iff in *;
    try discriminate; intuition eauto.
Qed.

(** Любая подготовка корректно классифицированной конструкции создаёт
    производную с головами только Stored/Usable и без вложенного [GRule]. *)
Lemma pkg_good_prepared_derived :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k
    env old level initial vs a' d' matching theta ctx,
  pkg_good_goal (RF.GRule q n a d k) = true ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  pkg_tame_clause (RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx) = true.
Proof.
  intros B q n a d k env old level initial vs a' d' matching theta ctx Good Prep.
  simpl in Good. repeat rewrite Bool.andb_true_iff in Good.
  assert (Tame : pkg_tame_clause d = true) by tauto.
  unfold symbolic_prepare in Prep. cbn zeta in Prep.
  match type of Prep with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prep; subst.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  apply pkg_tame_close_many.
  rewrite !(proj2 pkg_tame_sigma).
  now apply pkg_tame_open_telescope.
Qed.

Print Assumptions pkg_tame_rename_open.
Print Assumptions pkg_tame_open_telescope.
Print Assumptions pkg_good_child.
Print Assumptions pkg_tame_good.
Print Assumptions pkg_good_prepared_derived.

(** Рекурсивный инвариант выполняется для всего символического замыкания,
    включая произвольные допустимые контексты и неканонические подготовки. *)
Theorem pkg_reachable_good :
  forall f, symbolic_reachable pkg_root pkg_program f ->
  pkg_good_formula f = true.
Proof.
  intros f Reach. induction Reach.
  - reflexivity.
  - unfold pkg_program in H. simpl in H.
    repeat destruct H as [E|H]; try contradiction; subst c; reflexivity.
  - eapply pkg_good_child; eauto.
  - apply (proj2 pkg_tame_good).
    eapply pkg_good_prepared_derived; [exact IHReach|exact H7].
Qed.

Print Assumptions pkg_reachable_good.

(** Исходное дерево включает корень, каждую формулу программы и все их
    непосредственные подформулы, но не добавляет символические производные. *)
Inductive pkg_source : symbolic_formula -> Prop :=
| pkg_source_root : pkg_source (Symbolic_goal Empty_set pkg_root)
| pkg_source_program : forall c, In c pkg_program ->
    pkg_source (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))
| pkg_source_child : forall parent child,
    pkg_source parent -> symbolic_child parent child -> pkg_source child.

(** Всё символическое замыкание разделяется на исходное дерево и
    классифицированные производные вместе с их произвольными подформулами.
    В частности, тела [DImplies] и вложенные под ними формулы не теряются. *)
Theorem pkg_reachable_source_or_tame :
  forall f, symbolic_reachable pkg_root pkg_program f ->
  pkg_source f \/ pkg_tame_formula f = true.
Proof.
  intros f Reach. induction Reach.
  - left. constructor.
  - left. now apply pkg_source_program.
  - destruct IHReach as [Source|Tame].
    + left. eapply pkg_source_child; eauto.
    + right. eapply pkg_tame_child; eauto.
  - right. simpl.
    eapply pkg_good_prepared_derived; [|exact H7].
    exact (pkg_reachable_good _ Reach).
Qed.

Print Assumptions pkg_reachable_source_or_tame.

(** Рекурсивное условие единственности правила использует равенство
    упакованных формул, не отождествляя типы связанных имён. *)
Fixpoint pkg_only_rule_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => True
  | RF.GAnd a b | RF.GOr a b => pkg_only_rule_goal a /\ pkg_only_rule_goal b
  | RF.GExists a | RF.GForall a => pkg_only_rule_goal a
  | RF.GImplies d a => pkg_only_rule_clause d /\ pkg_only_rule_goal a
  | RF.GRule q n a d k =>
      Symbolic_goal _ (RF.GRule q n a d k) = Symbolic_goal Empty_set pkg_rule /\
      pkg_only_rule_goal q /\ pkg_only_rule_goal a /\
      pkg_only_rule_clause d /\ pkg_only_rule_goal k
  end
with pkg_only_rule_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => pkg_only_rule_goal g
  | RF.DForall a => pkg_only_rule_clause a
  | RF.DAnd a b => pkg_only_rule_clause a /\ pkg_only_rule_clause b
  end.

(** Проверка применяется к объединённой категории формул. *)
Definition pkg_only_rule_formula (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal _ g => pkg_only_rule_goal g
  | Symbolic_clause _ d => pkg_only_rule_clause d
  end.

(** Единственность правила сохраняется при переходе к подформуле. *)
Lemma pkg_only_rule_child :
  forall parent child, symbolic_child parent child ->
  pkg_only_rule_formula parent -> pkg_only_rule_formula child.
Proof. intros parent child Child; destruct Child; simpl; intuition. Qed.

(** В исходном дереве оба вхождения являются одной упакованной формулой. *)
Lemma pkg_source_only_rule :
  forall f, pkg_source f -> pkg_only_rule_formula f.
Proof.
  intros f Source. induction Source.
  - simpl. repeat split; reflexivity.
  - unfold pkg_program in H. simpl in H.
    repeat destruct H as [E|H]; try contradiction; subst c; simpl; auto.
  - eapply pkg_only_rule_child; eauto.
Qed.

(** Каждая достижимая конструкция [GRule] совпадает с исходной формулой
    как упакованный синтаксис. Новые правила не возникают в производных. *)
Theorem pkg_reachable_rule_exact :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B)) d k,
  symbolic_reachable pkg_root pkg_program (Symbolic_goal B (RF.GRule q n a d k)) ->
  Symbolic_goal B (RF.GRule q n a d k) = Symbolic_goal Empty_set pkg_rule.
Proof.
  intros B q n a d k Reach.
  destruct (pkg_reachable_source_or_tame _ Reach) as [Source|Tame].
  - pose proof (pkg_source_only_rule _ Source) as Only. exact (proj1 Only).
  - discriminate Tame.
Qed.

Print Assumptions pkg_source_only_rule.
Print Assumptions pkg_reachable_rule_exact.

(** Тело каждого исходного производителя Offer требует оба факта OK. *)
Definition pkg_offer_body {B} : RF.goal B :=
  RF.GAnd (RF.GAtom 3 (Cst 2)) (RF.GAtom 3 (Cst 3)).

(** Исходные формулы проверяются рекурсивно: факты Offer запрещены,
    правила OK запрещены, а правила Offer имеют указанное тело и один из
    двух константных тегов. Факты OK содержат только константы [2] и [3].
    Прочие предикаты и термы не ограничиваются. *)
Fixpoint pkg_source_policy_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => True
  | RF.GAnd a b | RF.GOr a b =>
      pkg_source_policy_goal a /\ pkg_source_policy_goal b
  | RF.GExists a | RF.GForall a => pkg_source_policy_goal a
  | RF.GImplies d a => pkg_source_policy_clause d /\ pkg_source_policy_goal a
  | RF.GRule q _ a d k =>
      pkg_source_policy_goal q /\ pkg_source_policy_goal a /\
      pkg_source_policy_clause d /\ pkg_source_policy_goal k
  end
with pkg_source_policy_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom p t =>
      match p with
      | 0 => False
      | 3 => t = Cst 2 \/ t = Cst 3
      | _ => True
      end
  | RF.DImplies g p t =>
      pkg_source_policy_goal g /\
      match p with
      | 0 => g = pkg_offer_body /\
          exists h, t = Con (Cst 0) h \/ t = Con (Cst 1) h
      | 3 => False
      | _ => True
      end
  | RF.DForall a => pkg_source_policy_clause a
  | RF.DAnd a b => pkg_source_policy_clause a /\ pkg_source_policy_clause b
  end.

(** Политика на объединённом синтаксисе. *)
Definition pkg_source_policy (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal _ g => pkg_source_policy_goal g
  | Symbolic_clause _ d => pkg_source_policy_clause d
  end.

(** Политика сохраняется всеми непосредственными подформулами. *)
Lemma pkg_source_policy_child :
  forall parent child, symbolic_child parent child ->
  pkg_source_policy parent -> pkg_source_policy child.
Proof.
  intros parent child Child. destruct Child; simpl; intros; intuition.
Qed.

(** Все исходные формулы удовлетворяют политике голов и тел. *)
Lemma pkg_source_policy_valid :
  forall f, pkg_source f -> pkg_source_policy f.
Proof.
  intros f Source. induction Source.
  - simpl. intuition.
  - unfold pkg_program in H. simpl in H.
    repeat destruct H as [E|H]; try contradiction; subst c;
      simpl; try (intuition eauto).
  - eapply pkg_source_policy_child; eauto.
Qed.

(** Достижимая программная формула с головой Offer или OK принадлежит
    исходному дереву и удовлетворяет точной политике этих предикатов. *)
Theorem pkg_reachable_offer_ok_source :
  forall B (d : RF.clause B),
  symbolic_reachable pkg_root pkg_program (Symbolic_clause B d) ->
  (In 0 (pkg_heads d) \/ In 3 (pkg_heads d)) ->
  pkg_source (Symbolic_clause B d) /\ pkg_source_policy_clause d.
Proof.
  intros B d Reach Heads.
  destruct (pkg_reachable_source_or_tame _ Reach) as [Source|Tame].
  - split; [exact Source|]. exact (pkg_source_policy_valid _ Source).
  - simpl in Tame.
    destruct Heads as [H|H];
      pose proof (pkg_tame_heads B d Tame _ H) as Impossible; lia.
Qed.

Print Assumptions pkg_source_policy_child.
Print Assumptions pkg_source_policy_valid.
Print Assumptions pkg_reachable_offer_ok_source.

(** Любая достижимая непосредственная голова правила Offer имеет один из
    двух тегов и обязательно требует оба факта OK. *)
Corollary pkg_reachable_offer_rule :
  forall B (g : RF.goal B) (t : term B),
  symbolic_reachable pkg_root pkg_program
    (Symbolic_clause B (RF.DImplies g 0 t)) ->
  g = pkg_offer_body /\
  exists h, t = Con (Cst 0) h \/ t = Con (Cst 1) h.
Proof.
  intros B g t Reach.
  destruct (pkg_reachable_offer_ok_source B (RF.DImplies g 0 t) Reach)
    as [_ Policy].
  - left. simpl. auto.
  - exact (proj2 Policy).
Qed.

(** Достижимые атомарные факты OK бывают только двумя исходными фактами
    по значению аргумента, независимо от типа и значения окружения. *)
Corollary pkg_reachable_ok_fact :
  forall B (t : term B),
  symbolic_reachable pkg_root pkg_program
    (Symbolic_clause B (RF.DAtom 3 t)) ->
  t = Cst 2 \/ t = Cst 3.
Proof.
  intros B t Reach.
  destruct (pkg_reachable_offer_ok_source B (RF.DAtom 3 t) Reach)
    as [_ Policy].
  - right. simpl. auto.
  - exact Policy.
Qed.

(** Факт Offer и правило с головой OK не могут быть достижимы. *)
Corollary pkg_reachable_no_offer_fact :
  forall B (t : term B),
  ~ symbolic_reachable pkg_root pkg_program
      (Symbolic_clause B (RF.DAtom 0 t)).
Proof.
  intros B t Reach.
  destruct (pkg_reachable_offer_ok_source B (RF.DAtom 0 t) Reach)
    as [_ Policy]; [left; simpl; auto|exact Policy].
Qed.

(** Программное правило с головой OK не является символически достижимым. *)
Corollary pkg_reachable_no_ok_rule :
  forall B (g : RF.goal B) (t : term B),
  ~ symbolic_reachable pkg_root pkg_program
      (Symbolic_clause B (RF.DImplies g 3 t)).
Proof.
  intros B g t Reach.
  destruct (pkg_reachable_offer_ok_source B (RF.DImplies g 3 t) Reach)
    as [_ Policy]; [right; simpl; auto|exact (proj2 Policy)].
Qed.

Print Assumptions pkg_reachable_offer_rule.
Print Assumptions pkg_reachable_ok_fact.
Print Assumptions pkg_reachable_no_offer_fact.
Print Assumptions pkg_reachable_no_ok_rule.

(** Политика чистой программной формулы, достаточная для обращения
    обратной цепочки Offer и не зависящая от лексического окружения. *)
Fixpoint pkg_pure_offer_policy {B} (d : PureFormulas.clause B) : Prop :=
  match d with
  | PureFormulas.DAtom p _ => if Nat.eqb p 0 then False else True
  | PureFormulas.DImplies g p t =>
      if Nat.eqb p 0 then
        g = PureFormulas.GAnd
          (PureFormulas.GAtom 3 (Cst 2)) (PureFormulas.GAtom 3 (Cst 3)) /\
        exists h, t = Con (Cst 0) h \/ t = Con (Cst 1) h
      else True
  | PureFormulas.DForall body => pkg_pure_offer_policy body
  | PureFormulas.DAnd a b => pkg_pure_offer_policy a /\ pkg_pure_offer_policy b
  end.

(** Исходная политика голов сохраняется при чистом переводе и любой
    одновременной подстановке решения. *)
Lemma pkg_pure_offer_policy_solution :
  forall B (d : RF.clause B), pkg_source_policy_clause d ->
  forall rho,
  pkg_pure_offer_policy
    (solution_clause rho (RuleTranslation.translate_clause d)).
Proof.
  fix IH 2. intros B d Policy rho. destruct d; simpl in *.
  - destruct n; simpl in *; try contradiction; exact I.
  - destruct n; simpl in *.
    + destruct Policy as [_ [Body [h [E|E]]]]; subst g t;
        simpl; split; try reflexivity; eexists; auto.
    + exact I.
  - apply IH. exact Policy.
  - destruct Policy. split; apply IH; assumption.
Qed.

Print Assumptions pkg_pure_offer_policy_solution.

(** Обращение любой обратной цепочки Offer для классифицированной чистой
    формулы: голова содержит один из двух тегов, а текущий контекст
    обслуживает оба требуемых атома OK. *)
Lemma pkg_pure_offer_back :
  forall bound level ctx B (env : environment B) d p target,
  uniform_back bound level ctx B env d p target ->
  p = 0 -> pkg_pure_offer_policy d ->
  (exists h, target = Con (Cst 0) h \/ target = Con (Cst 1) h) /\
  (exists c, In c ctx /\
    uniform_back bound level ctx (PureFormulas.closure_binders c)
      (PureFormulas.closure_env c) (PureFormulas.closure_clause c) 3 (Cst 2)) /\
  (exists c, In c ctx /\
    uniform_back bound level ctx (PureFormulas.closure_binders c)
      (PureFormulas.closure_env c) (PureFormulas.closure_clause c) 3 (Cst 3)).
Proof.
  intros bound level ctx B env d p target Back.
  induction Back; intros P Policy; subst p; simpl in Policy; try contradiction.
  - destruct Policy as [Body [w [Head|Head]]]; subst; simpl in *.
    all: split; [eexists; eauto|].
    all: match goal with
    | U : uniform _ _ _ _ _ (PureFormulas.GAnd _ _) |- _ =>
        apply uniform_and_observation in U; destruct U as [Left Right]
    end.
    all: split.
    all: apply herbrand_uniform_atomic_back in Left;
      apply herbrand_uniform_atomic_back in Right; simpl in *; eauto.
  - destruct Policy. eauto.
  - destruct Policy. eauto.
  - eauto.
Qed.

Print Assumptions pkg_pure_offer_back.

(** Головы чистой программной формулы в том же порядке, что и в
    расширенном синтаксисе. *)
Fixpoint pkg_pure_heads {B} (d : PureFormulas.clause B) : list nat :=
  match d with
  | PureFormulas.DAtom p _ | PureFormulas.DImplies _ p _ => [p]
  | PureFormulas.DForall body => pkg_pure_heads body
  | PureFormulas.DAnd a b => pkg_pure_heads a ++ pkg_pure_heads b
  end.

(** Перевод и подстановка не изменяют множество возможных голов. *)
Lemma pkg_pure_heads_translation :
  forall B (d : RF.clause B) rho,
  pkg_pure_heads (solution_clause rho (RuleTranslation.translate_clause d)) =
    pkg_heads d.
Proof.
  fix IH 2. intros B d rho. destruct d; simpl; try reflexivity.
  - apply IH.
  - now rewrite !IH.
Qed.

(** Обратная цепочка выбирает один из предикатов программной формулы. *)
Lemma pkg_pure_back_head :
  forall bound level ctx B (env : environment B) d p t,
  uniform_back bound level ctx B env d p t -> In p (pkg_pure_heads d).
Proof.
  intros bound level ctx B env d p t Back.
  induction Back; simpl; auto using in_or_app.
Qed.

Print Assumptions pkg_pure_heads_translation.
Print Assumptions pkg_pure_back_head.

(** Произвольный вывод запроса в контексте достижимых формул выбирает
    красный или синий тег и предъявляет обратные цепочки обоих атомов OK.
    Ни каноничности решения, ни конкретной трассы поиска не требуется. *)
Theorem pkg_query_inversion :
  forall (ctx : RF.context) rho bound level,
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx))
    Empty_set (solution_environment rho closed_environment)
    (solution_goal rho
      (RuleTranslation.translate_goal
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))))) ->
  (rho (0, 0) = Cst 0 \/ rho (0, 0) = Cst 1) /\
  (exists c, In c (solution_context rho
      (RuleTranslationContext.translate_context ctx)) /\
    uniform_back bound level
      (solution_context rho (RuleTranslationContext.translate_context ctx))
      (PureFormulas.closure_binders c) (PureFormulas.closure_env c)
      (PureFormulas.closure_clause c) 3 (Cst 2)) /\
  (exists c, In c (solution_context rho
      (RuleTranslationContext.translate_context ctx)) /\
    uniform_back bound level
      (solution_context rho (RuleTranslationContext.translate_context ctx))
      (PureFormulas.closure_binders c) (PureFormulas.closure_env c)
      (PureFormulas.closure_clause c) 3 (Cst 3)).
Proof.
  intros ctx rho bound level Reach Query.
  apply herbrand_uniform_atomic_back in Query.
  simpl in Query.
  destruct Query as [selected [Member Back]].
  unfold solution_context, RuleTranslationContext.translate_context in Member.
  apply in_map_iff in Member. destruct Member as [translated [E Member]].
  apply in_map_iff in Member. destruct Member as [source [E' Member]].
  subst selected translated.
  unfold solution_closure, RuleTranslationContext.translate_closure in Back.
  simpl in Back.
  rewrite !instantiate_lift_runtime in Back.
  pose proof (pkg_pure_back_head _ _ _ _ _ _ _ _ Back) as Head.
  rewrite pkg_pure_heads_translation in Head.
  destruct (pkg_reachable_offer_ok_source _ _ (Reach source Member)
    (or_introl Head)) as [_ Policy].
  pose proof (pkg_pure_offer_policy_solution _ _ Policy rho) as PurePolicy.
  destruct (pkg_pure_offer_back _ _ _ _ _ _ _ _ Back eq_refl PurePolicy)
    as [[w [Tag|Tag]] [OK2 OK3]].
  - injection Tag as Color _. split; [now left|]. auto.
  - injection Tag as Color _. split; [now right|]. auto.
Qed.

Print Assumptions pkg_query_inversion.

(** Свойство исходного дерева: если программная формула имеет голову OK,
    она сама является одним из двух атомарных фактов OK. *)
Fixpoint pkg_source_ok_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => True
  | RF.GAnd a b | RF.GOr a b => pkg_source_ok_goal a /\ pkg_source_ok_goal b
  | RF.GExists a | RF.GForall a => pkg_source_ok_goal a
  | RF.GImplies d a => pkg_source_ok_clause d /\ pkg_source_ok_goal a
  | RF.GRule q _ a d k =>
      pkg_source_ok_goal q /\ pkg_source_ok_goal a /\
      pkg_source_ok_clause d /\ pkg_source_ok_goal k
  end
with pkg_source_ok_clause {B} (d : RF.clause B) : Prop :=
  (In 3 (pkg_heads d) -> d = RF.DAtom 3 (Cst 2) \/ d = RF.DAtom 3 (Cst 3)) /\
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => pkg_source_ok_goal g
  | RF.DForall a => pkg_source_ok_clause a
  | RF.DAnd a b => pkg_source_ok_clause a /\ pkg_source_ok_clause b
  end.

(** Свойство формулируется на объединённом синтаксисе без равенства типов. *)
Definition pkg_source_ok_formula (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal _ g => pkg_source_ok_goal g
  | Symbolic_clause _ d => pkg_source_ok_clause d
  end.

(** Свойство наследуется непосредственными подформулами. *)
Lemma pkg_source_ok_child :
  forall parent child, symbolic_child parent child ->
  pkg_source_ok_formula parent -> pkg_source_ok_formula child.
Proof.
  intros parent child Child. destruct Child; simpl; intuition.
Qed.

(** Свойство проверяется на корне и четырёх исходных формулах программы. *)
Lemma pkg_source_ok_valid :
  forall f, pkg_source f -> pkg_source_ok_formula f.
Proof.
  intros f Source. induction Source.
  - simpl. intuition discriminate.
  - unfold pkg_program in H. simpl in H.
    repeat destruct H as [E|H]; try contradiction; subst c;
      simpl; intuition discriminate.
  - eapply pkg_source_ok_child; eauto.
Qed.

(** Достижимая программная формула с головой OK обязательно сама является
    атомарным фактом OK, даже при произвольном типе и окружении замыкания. *)
Theorem pkg_reachable_ok_exact :
  forall B (d : RF.clause B),
  symbolic_reachable pkg_root pkg_program (Symbolic_clause B d) ->
  In 3 (pkg_heads d) ->
  d = RF.DAtom 3 (Cst 2) \/ d = RF.DAtom 3 (Cst 3).
Proof.
  intros B d Reach Head.
  destruct (pkg_reachable_offer_ok_source B d Reach (or_intror Head))
    as [Source _].
  pose proof (pkg_source_ok_valid _ Source) as Valid.
  cbn [pkg_source_ok_formula] in Valid.
  destruct d; simpl in Valid; exact (proj1 Valid Head).
Qed.

Print Assumptions pkg_source_ok_child.
Print Assumptions pkg_source_ok_valid.
Print Assumptions pkg_reachable_ok_exact.

(** Наблюдение факта извлекается зависимым разбором вывода без
    предположений о единственности равенств типов. *)
Lemma pkg_pure_fact_observation :
  forall bound level ctx B (env : environment B) d p target,
  uniform_back bound level ctx B env d p target ->
  match d in PureFormulas.clause C return environment C -> Prop with
  | PureFormulas.DAtom q head =>
      fun e => q = p /\ instantiate e head = target
  | _ => fun _ => True
  end env.
Proof.
  intros bound level ctx B env d p target Back.
  destruct Back; simpl; auto.
Qed.

(** Обратная цепочка OK в инстанцированном достижимом контексте выбрала
    исходное атомарное замыкание именно с требуемой константой. *)
Lemma pkg_ok_back_source :
  forall (ctx : RF.context) rho bound level ty selected,
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  In selected (solution_context rho (RuleTranslationContext.translate_context ctx)) ->
  uniform_back bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx))
    (PureFormulas.closure_binders selected) (PureFormulas.closure_env selected)
    (PureFormulas.closure_clause selected) 3 (Cst ty) ->
  exists c, In c ctx /\ RF.closure_clause c = RF.DAtom 3 (Cst ty).
Proof.
  intros ctx rho bound level ty selected Reach Member Back.
  unfold solution_context, RuleTranslationContext.translate_context in Member.
  apply in_map_iff in Member. destruct Member as [translated [E Member]].
  apply in_map_iff in Member. destruct Member as [source [E' Member]].
  subst selected translated.
  destruct source as [B d env]. simpl in *.
  unfold solution_closure, RuleTranslationContext.translate_closure in Back.
  simpl in Back.
  pose proof (pkg_pure_back_head _ _ _ _ _ _ _ _ Back) as Head.
  rewrite pkg_pure_heads_translation in Head.
  destruct (pkg_reachable_ok_exact B d (Reach _ Member) Head) as [Eq|Eq];
    subst d; pose proof (pkg_pure_fact_observation _ _ _ _ _ _ _ _ Back) as Obs;
    simpl in Obs; destruct Obs as [_ Eq]; inversion Eq; subst ty.
  - exists {| RF.closure_binders := B; RF.closure_clause := RF.DAtom 3 (Cst 2);
              RF.closure_env := env |}. auto.
  - exists {| RF.closure_binders := B; RF.closure_clause := RF.DAtom 3 (Cst 3);
              RF.closure_env := env |}. auto.
Qed.

Print Assumptions pkg_pure_fact_observation.
Print Assumptions pkg_ok_back_source.

(** Инверсия произвольного вывода Offer: цвет фиксирован одним из двух
    исходных производителей, а оба атомарных факта OK действительно
    присутствуют в исходном контексте, с произвольными окружениями. *)
Theorem pkg_query_source_facts :
  forall (ctx : RF.context) rho bound level,
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx))
    Empty_set (solution_environment rho closed_environment)
    (solution_goal rho
      (RuleTranslation.translate_goal
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))))) ->
  (rho (0, 0) = Cst 0 \/ rho (0, 0) = Cst 1) /\
  (exists c, In c ctx /\ RF.closure_clause c = RF.DAtom 3 (Cst 2)) /\
  (exists c, In c ctx /\ RF.closure_clause c = RF.DAtom 3 (Cst 3)).
Proof.
  intros ctx rho bound level Reach Query.
  destruct (pkg_query_inversion ctx rho bound level Reach Query)
    as [Color [[c2 [In2 Back2]] [c3 [In3 Back3]]]].
  split; [exact Color|]. split.
  - exact (pkg_ok_back_source ctx rho bound level 2 c2 Reach In2 Back2).
  - exact (pkg_ok_back_source ctx rho bound level 3 c3 Reach In3 Back3).
Qed.

Print Assumptions pkg_query_source_facts.

(** Вариант потребителя для фактов OK с произвольными типами связанных
    имён и окружениями; сравниваются только их программные формулы. *)
Lemma pkg_shape_consumer_arbitrary_facts :
  forall c B (env : environment B) d value,
  pkg_shape_value c B env d value ->
  forall bound level ctx root hp ok2 ok3,
  In root ctx -> In ok2 ctx -> In ok3 ctx ->
  marked_body ok2 = MDAtom 3 (Cst 2) ->
  marked_body ok3 = MDAtom 3 (Cst 3) ->
  (forall ty, ranked_uniform_back hp 0 bound level ctx
    (marked_binders root) (marked_env root) (marked_body root) 1
    (Con (Con (Cst c) value) (Con (Cst ty) (Cst ty)))) ->
  exists height, forall ty,
  (ty = 2 \/ ty = 3) ->
  ranked_uniform_back height 0 bound level ctx B env d 2
    (Con (Cst c) (Cst ty)).
Proof.
  intros c B env d value Value. induction Value;
    intros bound level ctx root hp ok2 ok3 Root In2 In3 Eq2 Eq3 Producer.
  - exists (S (S (S (S (S hp))))). intros ty Ty.
    simpl. apply RUB_and_r.
    eapply RUB_forall with (witness := Cst ty).
    + split; [intros i I; contradiction|exact I].
    + eapply RUB_rule; [reflexivity|].
      apply (RU_and (S hp) 0 0 bound level ctx _ _ false).
      * eapply RU_atom with (c := root); [exact Root|].
        simpl. rewrite pkg_instantiate_lift. apply Producer.
      * destruct Ty as [E|E]; subst ty.
        -- eapply RU_atom with (c := ok2); [exact In2|].
           rewrite Eq2. apply RUB_fact. reflexivity.
        -- eapply RU_atom with (c := ok3); [exact In3|].
           rewrite Eq3. apply RUB_fact. reflexivity.
  - destruct (IHValue bound level ctx root hp ok2 ok3
      Root In2 In3 Eq2 Eq3 Producer) as [height Back].
    exists (S height). intros ty Ty.
    eapply RUB_forall with (witness := Cst 4).
    + split; [intros i I; contradiction|exact I].
    + now apply Back.
Qed.

(** Нулевая ранговая стоимость публичной ветви сохраняется для любых
    представлений фактов OK, включая замыкания с непустым окружением. *)
Theorem pkg_shape_test_arbitrary_facts :
  forall c ctx bound level root ok2 ok3,
  pkg_marked_shape c (marked_binders root) (marked_body root) ->
  In root ctx -> In ok2 ctx -> In ok3 ctx ->
  marked_body ok2 = MDAtom 3 (Cst 2) ->
  marked_body ok3 = MDAtom 3 (Cst 3) ->
  forall (env : environment Empty_set),
  exists height, ranked_uniform height 0 bound level ctx Empty_set env
    (marked_translate_goal
      (RF.GOr (pkg_fast (Cst c)) (pkg_public (Cst c)))).
Proof.
  intros c ctx bound level root ok2 ok3 Shape Root In2 In3 Eq2 Eq3 env.
  destruct (pkg_shape_has_value c (marked_binders root) (marked_body root)
    Shape (marked_env root)) as [value Value].
  destruct (pkg_shape_producer c (marked_binders root) (marked_env root)
    (marked_body root) value Value bound level ctx) as [hp Producer].
  destruct (pkg_shape_consumer_arbitrary_facts c (marked_binders root)
    (marked_env root) (marked_body root) value Value bound level ctx root hp
    ok2 ok3 Root In2 In3 Eq2 Eq3 Producer) as [hc Consumer].
  exists (S (S (S hc))). simpl. apply RU_or_r.
  apply (RU_and (S hc) 0 0 bound level ctx Empty_set env false).
  - eapply RU_atom with (c := root); [exact Root|].
    simpl. apply Consumer. now left.
  - eapply RU_atom with (c := root); [exact Root|].
    simpl. apply Consumer. now right.
Qed.

Print Assumptions pkg_shape_consumer_arbitrary_facts.
Print Assumptions pkg_shape_test_arbitrary_facts.

(** Конкретная производная и оба исходных факта достаточны для вывода
    продолжения при произвольной остаточной подстановке и любой границе. *)
Lemma pkg_prepared_ranked_transfer :
  forall old level initial vs a d matching theta residual ctx c bound,
  0 < old ->
  theta (0, 0) = Cst c ->
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  (exists fact, In fact ctx /\ RF.closure_clause fact = RF.DAtom 3 (Cst 2)) ->
  (exists fact, In fact ctx /\ RF.closure_clause fact = RF.DAtom 3 (Cst 3)) ->
  let derived := {| marked_binders := Empty_set;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) closed_environment
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx);
    marked_env := closed_environment |} in
  exists height, ranked_uniform height 0 bound level
    (marked_solution_context residual
      (derived :: marked_solution_context theta (marked_translate_context ctx)))
    Empty_set (solution_environment residual
      (solution_environment theta closed_environment))
    (marked_solution_goal residual
      (marked_solution_goal theta
        (marked_translate_goal
          (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))))).
Proof.
  intros old level initial vs a d matching theta residual ctx c bound
    Old Color Prep [f2 [In2 Eq2]] [f3 [In3 Eq3]].
  cbn zeta.
  destruct (pkg_prepared_derived_exact old level initial vs a d matching
    theta ctx c Old Color Prep) as [xs Derived].
  set (base := marked_solution_context theta (marked_translate_context ctx)).
  set (dc := {| marked_binders := Empty_set;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) closed_environment
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx);
    marked_env := closed_environment |}).
  set (root := marked_solution_closure residual dc).
  set (ok2 := marked_solution_closure residual
    (marked_solution_closure theta (marked_translate_closure f2))).
  set (ok3 := marked_solution_closure residual
    (marked_solution_closure theta (marked_translate_closure f3))).
  set (out := marked_solution_context residual (dc :: base)).
  assert (IR : In root out).
  { unfold root, out, marked_solution_context. simpl. now left. }
  assert (I2 : In ok2 out).
  { unfold ok2, out, marked_solution_context, base, marked_translate_context.
    simpl. right. apply in_map. apply in_map. apply in_map. exact In2. }
  assert (I3 : In ok3 out).
  { unfold ok3, out, marked_solution_context, base, marked_translate_context.
    simpl. right. apply in_map. apply in_map. apply in_map. exact In3. }
  assert (F2 : marked_body ok2 = MDAtom 3 (Cst 2)).
  { unfold ok2, marked_solution_closure, marked_translate_closure.
    simpl. rewrite Eq2. reflexivity. }
  assert (F3 : marked_body ok3 = MDAtom 3 (Cst 3)).
  { unfold ok3, marked_solution_closure, marked_translate_closure.
    simpl. rewrite Eq3. reflexivity. }
  assert (Shape : pkg_marked_shape c (marked_binders root) (marked_body root)).
  { unfold root, dc, marked_solution_closure. simpl. rewrite Derived.
    apply pkg_closed_marked_shape. }
  destruct (pkg_shape_test_arbitrary_facts c out bound level root ok2 ok3
    Shape IR I2 I3 F2 F3
    (solution_environment residual (solution_environment theta closed_environment)))
    as [height Test].
  exists height. fold out.
  cbn [marked_translate_goal marked_solution_goal pkg_fast pkg_public pkg_pair
    solution_term]. now rewrite Color.
Qed.

Print Assumptions pkg_prepared_ranked_transfer.

(** Широкий локальный контракт исходного правила следует из инверсии
    запроса: результат имеет ранг нуль на максимуме независимых границ. *)
Theorem pkg_local_wide :
  forall ctx old level,
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  ranked_symbolic_local_wide
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None))
    (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))
    ctx closed_environment old level.
Proof.
  intros ctx old level Reach.
  unfold ranked_symbolic_local_wide.
  intros CW EW GW initial vs a d matching Init Prep.
  intros bound btheta m ht rt hq hk rq rk target theta residual
    Bound Mid T Q R F1 F2 Abs QueryTheta Query Law.
  assert (Old : 0 < old).
  { pose proof (pkg_rule_old_bound old level GW). lia. }
  pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ QueryTheta) as U.
  rewrite erase_solution_context, erase_marked_translate_context,
    (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U) as Unranked.
  destruct (pkg_query_source_facts ctx theta btheta level Reach Unranked)
    as [[Color|Color] [Fact2 Fact3]].
  all: destruct (pkg_prepared_ranked_transfer old level initial vs a d matching
    theta residual ctx _ (Nat.max bound m) Old Color Prep Fact2 Fact3)
    as [height Transfer].
  all: exists (Nat.max bound m), height, 0; repeat split; try lia; exact Transfer.
Qed.

Print Assumptions pkg_local_wide.

(** Исходный локальный контракт получается из того же вывода нулевого
    ранга при неизменной границе; ограничения на образы residual нет. *)
Theorem pkg_local_old :
  forall ctx old level,
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  RF.goal_wf old level pkg_rule ->
  local_symbolic_rule
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None))
    (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))
    ctx closed_environment old level.
Proof.
  intros ctx old level Reach WF.
  assert (Old : 0 < old) by (pose proof (pkg_rule_old_bound old level WF); lia).
  unfold local_symbolic_rule.
  intros initial vs a d matching Init Prep bound target theta residual
    T Q R F1 F2 Query Law.
  destruct (pkg_query_source_facts ctx theta bound level Reach Query)
    as [[Color|Color] [Fact2 Fact3]].
  all: destruct (pkg_prepared_ranked_transfer old level initial vs a d matching
    theta residual ctx _ bound Old Color Prep Fact2 Fact3)
    as [height Transfer].
  all: pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ Transfer) as U.
  all: rewrite erase_solution_context in U.
  all: unfold erase_context at 1 in U; cbn [map] in U.
  all: rewrite erase_solution_context, erase_marked_translate_context,
    !(proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  all: unfold erase_closure in U; simpl in U.
  all: rewrite (proj2 erase_marked_translate) in U.
  all: apply (proj1 bounded_uniform_forget) in U; exact U.
Qed.

Print Assumptions pkg_local_old.

(** Полная подготовка не читает пустое внешнее окружение: внешних связанных
    имён в запросе и посылке нет. Равенства функций окружений не требуется. *)
Lemma pkg_prepare_empty_env :
  forall old level initial (env : environment Empty_set),
  symbolic_prepare old level initial env
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
  symbolic_prepare old level initial closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)).
Proof.
  intros. unfold symbolic_prepare, symbolic_fresh.
  cbn [pkg_offer pkg_pair RuleInstantiation.open_telescope_goal
    RuleInstantiation.open_goal RuleInstantiation.rename_open_goal
    RuleInstantiation.rename_open_term
    RulePreparation.close_goal RulePreparationDerive.sigma_subst_goal].
  reflexivity.
Qed.

Print Assumptions pkg_prepare_empty_env.

(** Символическая поддержка открытых запроса и заключения не читает
    пустое внешнее окружение, даже при произвольной подстановке решения. *)
Lemma pkg_derived_empty_env :
  forall old level initial vs a d matching theta ctx
    (env : environment Empty_set),
  symbolic_prepare old level initial env
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) env
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx =
  RulePreparationSymbolicGeneralization.symbolic_derived theta
    (fun x => StoreImpl.lookup x matching) closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx.
Proof.
  intros old level initial vs a d matching theta ctx env Prep.
  rewrite pkg_prepare_empty_env in Prep.
  destruct (pkg_prepare_opened old level initial vs a d matching Prep)
    as [V [A D]]. subst vs a d.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  cbn [RulePreparationSymbolicGeneralization.symbolic_goal_support
    RulePreparationSymbolicGeneralization.symbolic_clause_support
    RulePreparationSymbolicGeneralization.symbolic_term_support pkg_offer pkg_package
    pkg_pair pkg_lift].
  reflexivity.
Qed.

Print Assumptions pkg_derived_empty_env.

(** Замена окружения пустого типа внутри первого замыкания сохраняет
    помеченный контекст поточечно после произвольной подстановки. *)
Lemma pkg_empty_env_context_pointwise :
  forall residual body (e e' : environment Empty_set) tail,
  marked_context_pointwise
    (marked_solution_context residual
      ({| marked_binders := Empty_set; marked_body := body;
          marked_env := e |} :: tail))
    (marked_solution_context residual
      ({| marked_binders := Empty_set; marked_body := body;
          marked_env := e' |} :: tail)).
Proof.
  intros residual body e e' tail.
  unfold marked_solution_context. simpl. split; intros cl [E|Member].
  - subst cl. eexists. split; [now left|]. constructor. intros [].
  - exists cl. split; [now right|].
    destruct cl as [B d env]. constructor. reflexivity.
  - subst cl. eexists. split; [now left|]. constructor. intros [].
  - exists cl. split; [now right|].
    destruct cl as [B d env]. constructor. reflexivity.
Qed.

(** Ранговый перенос конкретной производной работает для любой функции
    пустого окружения, без функциональной экстенсиональности. *)
Lemma pkg_prepared_ranked_transfer_env :
  forall old level initial vs a d matching theta residual ctx c bound
    (env : environment Empty_set),
  0 < old -> theta (0, 0) = Cst c ->
  symbolic_prepare old level initial env
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
      Some (vs, a, d, matching) ->
  (exists fact, In fact ctx /\ RF.closure_clause fact = RF.DAtom 3 (Cst 2)) ->
  (exists fact, In fact ctx /\ RF.closure_clause fact = RF.DAtom 3 (Cst 3)) ->
  let derived := {| marked_binders := Empty_set;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) env
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))) a d vs ctx);
    marked_env := env |} in
  exists height, ranked_uniform height 0 bound level
    (marked_solution_context residual
      (derived :: marked_solution_context theta (marked_translate_context ctx)))
    Empty_set (solution_environment residual (solution_environment theta env))
    (marked_solution_goal residual
      (marked_solution_goal theta
        (marked_translate_goal
          (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))))).
Proof.
  intros old level initial vs a d matching theta residual ctx c bound env
    Old Color Prep Fact2 Fact3. cbn zeta.
  pose proof (pkg_derived_empty_env old level initial vs a d matching
    theta ctx env Prep) as Derived.
  rewrite pkg_prepare_empty_env in Prep.
  destruct (pkg_prepared_ranked_transfer old level initial vs a d matching
    theta residual ctx c bound Old Color Prep Fact2 Fact3) as [height Transfer].
  exists height. rewrite Derived.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Transfer| |].
  - apply pkg_empty_env_context_pointwise.
  - intros [].
Qed.

Print Assumptions pkg_empty_env_context_pointwise.
Print Assumptions pkg_prepared_ranked_transfer_env.

(** Инверсия запроса не зависит от представления пустого окружения. *)
Lemma pkg_query_source_facts_env :
  forall (ctx : RF.context) rho bound level (env : environment Empty_set),
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx))
    Empty_set (solution_environment rho env)
    (solution_goal rho
      (RuleTranslation.translate_goal
        (pkg_offer (LVar (0, 0)) (LVar (1, 0))))) ->
  (rho (0, 0) = Cst 0 \/ rho (0, 0) = Cst 1) /\
  (exists c, In c ctx /\ RF.closure_clause c = RF.DAtom 3 (Cst 2)) /\
  (exists c, In c ctx /\ RF.closure_clause c = RF.DAtom 3 (Cst 3)).
Proof.
  intros ctx rho bound level env Reach Query.
  apply (pkg_query_source_facts ctx rho bound level Reach).
  eapply uniform_env_pointwise; [exact Query|]. intros [].
Qed.

(** Широкий локальный контракт для любого пустого окружения. *)
Theorem pkg_local_wide_env :
  forall ctx old level (env : environment Empty_set),
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  ranked_symbolic_local_wide
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None))
    (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))
    ctx env old level.
Proof.
  intros ctx old level env Reach.
  unfold ranked_symbolic_local_wide.
  intros CW EW GW initial vs a d matching Init Prep.
  intros bound btheta m ht rt hq hk rq rk target theta residual
    Bound Mid T Q R F1 F2 Abs QueryTheta Query Law.
  assert (Old : 0 < old).
  { pose proof (pkg_rule_old_bound old level GW). lia. }
  pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ QueryTheta) as U.
  rewrite erase_solution_context, erase_marked_translate_context,
    (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U) as Unranked.
  destruct (pkg_query_source_facts_env ctx theta btheta level env Reach Unranked)
    as [[Color|Color] [Fact2 Fact3]].
  all: destruct (pkg_prepared_ranked_transfer_env old level initial vs a d
    matching theta residual ctx _ (Nat.max bound m) env Old Color Prep Fact2 Fact3)
    as [height Transfer].
  all: exists (Nat.max bound m), height, 0; repeat split; try lia; exact Transfer.
Qed.

Print Assumptions pkg_query_source_facts_env.
Print Assumptions pkg_local_wide_env.

(** Исходный локальный контракт для любого пустого окружения. *)
Theorem pkg_local_old_env :
  forall ctx old level (env : environment Empty_set),
  (forall c, In c ctx ->
    symbolic_reachable pkg_root pkg_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  RF.goal_wf old level pkg_rule ->
  local_symbolic_rule
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None))
    (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))
    ctx env old level.
Proof.
  intros ctx old level env Reach WF.
  assert (Old : 0 < old) by (pose proof (pkg_rule_old_bound old level WF); lia).
  unfold local_symbolic_rule.
  intros initial vs a d matching Init Prep bound target theta residual
    T Q R F1 F2 Query Law.
  destruct (pkg_query_source_facts_env ctx theta bound level env Reach Query)
    as [[Color|Color] [Fact2 Fact3]].
  all: destruct (pkg_prepared_ranked_transfer_env old level initial vs a d
    matching theta residual ctx _ bound env Old Color Prep Fact2 Fact3)
    as [height Transfer].
  all: pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ Transfer) as U.
  all: rewrite erase_solution_context in U.
  all: unfold erase_context at 1 in U; cbn [map] in U.
  all: rewrite erase_solution_context, erase_marked_translate_context,
    !(proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  all: unfold erase_closure in U; simpl in U.
  all: rewrite (proj2 erase_marked_translate) in U.
  all: apply (proj1 bounded_uniform_forget) in U; exact U.
Qed.

Print Assumptions pkg_local_old_env.

(** Исходное локальное обязательство упаковано зависимым наблюдением:
    перенос по равенству символических узлов не использует [Eqdep]. *)
Definition pkg_old_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall ctx old level,
      (forall c, In c ctx ->
        symbolic_reachable pkg_root pkg_program
          (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
      forall env : environment B,
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k => fun e =>
           RF.goal_wf old level (RF.GRule q n a d k) ->
           local_symbolic_rule q n a d k ctx e old level
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Широкое обязательство упаковывается тем же способом. *)
Definition pkg_wide_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall ctx old level,
      (forall c, In c ctx ->
        symbolic_reachable pkg_root pkg_program
          (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
      forall env : environment B,
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k => fun e =>
           ranked_symbolic_local_wide q n a d k ctx e old level
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Оба обязательства выполняются для единственного исходного правила. *)
Lemma pkg_old_obligation_rule :
  pkg_old_obligation (Symbolic_goal Empty_set pkg_rule).
Proof.
  cbn [pkg_old_obligation pkg_rule].
  intros ctx old level Reach env WF.
  now apply pkg_local_old_env.
Qed.

(** Исходное правило удовлетворяет также широкому ранговому обязательству. *)
Lemma pkg_wide_obligation_rule :
  pkg_wide_obligation (Symbolic_goal Empty_set pkg_rule).
Proof.
  cbn [pkg_wide_obligation pkg_rule].
  intros ctx old level Reach env.
  now apply pkg_local_wide_env.
Qed.

(** Глобальный исходный символический инвариант выполнен для всех
    символически достижимых контекстов и всех допустимых окружений. *)
Theorem pkg_symbolic_invariant : symbolic_invariant pkg_root pkg_program.
Proof.
  unfold symbolic_invariant.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (pkg_reachable_rule_exact B q n a d k Reach) as Exact.
  pose proof pkg_old_obligation_rule as Contract.
  rewrite <- Exact in Contract. cbn [pkg_old_obligation] in Contract.
  exact (Contract ctx old level Context env GW).
Qed.

(** Глобальный широкий ранговый инвариант выполнен с независимыми
    границами и без предположения о существовании исполнения поиска. *)
Theorem pkg_ranked_symbolic_invariant_wide :
  ranked_symbolic_invariant_wide pkg_root pkg_program.
Proof.
  unfold ranked_symbolic_invariant_wide.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (pkg_reachable_rule_exact B q n a d k Reach) as Exact.
  pose proof pkg_wide_obligation_rule as Contract.
  rewrite <- Exact in Contract. cbn [pkg_wide_obligation] in Contract.
  exact (Contract ctx old level Context env).
Qed.

Print Assumptions pkg_old_obligation_rule.
Print Assumptions pkg_wide_obligation_rule.
Print Assumptions pkg_symbolic_invariant.
Print Assumptions pkg_ranked_symbolic_invariant_wide.

(** Совпадающий runtime-терм, ограниченный старой границей, проходит
    сопоставление без изменения хранилища выделенной свежей переменной. *)
Lemma pkg_match_old_self :
  forall (t : runtime_term) old level s,
  ids_below old t ->
  Matching.match_term [(old, level)] t t s = Some s.
Proof.
  induction t as [x|x|z|c|a IHa b IHb]; intros old level s Below; simpl.
  - change ((if in_dec variable_eq_dec x [(old, level)] then
       match StoreImpl.lookup x s with
       | Some t => if runtime_term_eq_dec t (LVar x) then Some s else None
       | None => Some (StoreImpl.set x (LVar x) s)
       end
     else if runtime_term_eq_dec (LVar x) (LVar x) then Some s else None) =
       Some s).
    destruct (in_dec variable_eq_dec x [(old, level)]) as [In|Not].
    + simpl in In. destruct In as [Eq|[]]. subst x.
      unfold ids_below in Below. simpl in Below.
      specialize (Below old (or_introl eq_refl)). lia.
    + destruct (runtime_term_eq_dec (LVar x) (LVar x)); congruence.
  - change ((if runtime_term_eq_dec (EVar x) (EVar x)
      then Some s else None) = Some s).
    destruct (runtime_term_eq_dec (EVar x) (EVar x)); congruence.
  - destruct z.
  - change ((if runtime_term_eq_dec (Cst c) (Cst c)
      then Some s else None) = Some s).
    destruct (runtime_term_eq_dec (Cst c) (Cst c)); congruence.
  - apply ids_below_pair in Below as [A B].
    rewrite (IHa old level s A), (IHb old level s B). reflexivity.
Qed.

Print Assumptions pkg_match_old_self.

(** Свежая переменная не меняется нормализацией ограниченного store. *)
Lemma pkg_normal_fresh :
  forall s (S : store_normalizes s) v,
  StoreImpl.lookup v s = None -> normal_form s S (LVar v) = LVar v.
Proof.
  intros s S v Lookup. apply (proj1 (normal_iff_normal_form s S _ _)).
  constructor. constructor. exact Lookup.
Qed.

(** Реальная подготовка точно связывает новую переменную с нормальной
    формой [Z] при любом корректном старом store. *)
Lemma pkg_actual_prepare_exact :
  forall level s (Sn : store_normalizes (store s))
    (env : environment Empty_set),
  store_below (next_id s) (store s) -> 0 < next_id s ->
  RulePreparation.prepare level s Sn env
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
  Some ([(next_id s, level)],
    pkg_offer (LVar (0, 0)) (LVar (next_id s, level)),
    pkg_package (LVar (0, 0)) (LVar (next_id s, level)),
    StoreImpl.set (next_id s, level)
      (normal_form (store s) Sn (LVar (1, 0))) StoreImpl.empty,
    {| store := store s; next_id := S (next_id s) |}).
Proof.
  intros level s Sn env Below Old.
  assert (Fresh : StoreImpl.lookup (next_id s, level) (store s) = None).
  { destruct (StoreImpl.lookup (next_id s, level) (store s)) as [t|] eqn:E;
      [|reflexivity].
    exfalso. destruct (Below _ _ E) as [H _]. simpl in H. lia. }
  assert (XBound : ids_below (next_id s)
    (normal_form (store s) Sn (LVar (0, 0)))).
  { eapply normal_ids_below; [apply normal_form_correct|exact Below|].
    unfold ids_below. simpl. intros i [E|[]]. subst i. exact Old. }
  unfold RulePreparation.prepare, RulePreparation.match_closed_goals.
  cbn [RulePreparation.allocate_fresh RuleInstantiation.open_telescope_goal
    RuleInstantiation.open_telescope_clause RuleInstantiation.open_goal
    RuleInstantiation.open_clause RuleInstantiation.rename_open_goal
    RuleInstantiation.rename_open_clause RuleInstantiation.rename_open_term
    pkg_offer pkg_pair RulePreparation.close_goal
    RulePreparation.subst_binders_goal RulePreparation.subst_binders_clause
    RulePreparation.subst_binders_term RulePreparation.norm_goal
    RulePreparation.norm_clause RulePreparation.norm_term RulePreparation.norm_var].
  cbv beta iota zeta delta [fst snd hd map lift_runtime
    RulePreparation.subst_binders_term RulePreparation.norm_term
    RulePreparation.norm_var].
  rewrite (pkg_normal_fresh _ Sn _ Fresh).
  unfold RuleMatchingSyntax.match_goal_full, RuleMatchingSyntax.build_gpair,
    RuleMatchingSyntax.match_gpair, RuleMatchingSyntax.env_opening.
  cbn.
  rewrite !RuleMatchingSyntaxFormulas.reveal_lift_runtime.
  rewrite RuleMatchingSyntaxSoundness.match_term_full_lift.
  rewrite pkg_match_old_self by exact XBound.
  rewrite StoreImpl.lookup_empty.
  rewrite RuleMatchingSyntaxSoundness.term_to_runtime_lift.
  destruct (Nat.eq_dec (next_id s) (next_id s)); [|contradiction].
  destruct (Nat.eq_dec level level); [reflexivity|contradiction].
Qed.

Print Assumptions pkg_actual_prepare_exact.

(** Следующий переход реальной LTS после подготовки существует для любого
    контекста, в том числе для контекста с локальной гипотезой Anchor. *)
Lemma pkg_actual_prepare_step :
  forall ctx level s (Sn : store_normalizes (store s))
    (env : environment Empty_set),
  store_below (next_id s) (store s) -> 0 < next_id s ->
  exists next,
  RuleSearch.step
    (RuleSearch.RPrepare ctx env level
      (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
      (pkg_offer (LVar (0, 0)) (BVar None))
      (pkg_package (LVar (0, 0)) (BVar None))
      (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0)))) s)
    RuleSearch.RTick (RuleSearch.RRunning next).
Proof.
  intros ctx level s Sn env Below Old.
  eexists. eapply RuleSearch.Step_prepare_success.
  exact (pkg_actual_prepare_exact level s Sn env Below Old).
Qed.

(** Исходный store пуст, а оба имени [X] и [Z] уже выделены. *)
Definition pkg_initial_state : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.

(** Пустой store нормализуем без дополнительных предположений. *)
Lemma pkg_initial_normal : store_normalizes (store pkg_initial_state).
Proof.
  intros x t Lookup. simpl in Lookup.
  rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Фактическая подготовка начального правила записывает [fresh ↦ Z]
    и увеличивает счётчик ровно на единицу. *)
Lemma pkg_initial_actual_prepare :
  RulePreparation.prepare 0 pkg_initial_state pkg_initial_normal
    closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
    (pkg_offer (LVar (0, 0)) (BVar None))
    (pkg_package (LVar (0, 0)) (BVar None)) =
  Some ([(2, 0)],
    pkg_offer (LVar (0, 0)) (LVar (2, 0)),
    pkg_package (LVar (0, 0)) (LVar (2, 0)),
    StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty,
    {| store := StoreImpl.empty; next_id := 3 |}).
Proof.
  pose proof (pkg_actual_prepare_exact 0 pkg_initial_state pkg_initial_normal
    closed_environment) as E.
  assert (Below : store_below 2 StoreImpl.empty).
  { intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  specialize (E Below ltac:(change (0 < 2); lia)).
  simpl in E. rewrite (pkg_normal_fresh StoreImpl.empty pkg_initial_normal
    (1, 0) (StoreImpl.lookup_empty (1, 0))) in E.
  exact E.
Qed.

Print Assumptions pkg_actual_prepare_step.
Print Assumptions pkg_initial_normal.
Print Assumptions pkg_initial_actual_prepare.

(** Продолжение исходной конъюнкции содержит второе вхождение [R] под
    локальной гипотезой [Anchor Z]. *)
Definition pkg_root_continuation : RuleSearch.continuation :=
  {| RuleSearch.rcont_context := pkg_program;
     RuleSearch.rcont_binders := Empty_set;
     RuleSearch.rcont_env := closed_environment;
     RuleSearch.rcont_level := 0;
     RuleSearch.rcont_goal :=
       RF.GImplies (RF.DAtom 4 (LVar (1, 0))) pkg_rule |}.

(** Активная подготовка первого вхождения в исходном произведении. *)
Definition pkg_first_prepare_tree : RuleSearch.search_tree :=
  RuleSearch.RProduct
    (RuleSearch.RPrepare pkg_program closed_environment 0
      (pkg_offer (LVar (0, 0)) (LVar (1, 0))) 1
      (pkg_offer (LVar (0, 0)) (BVar None))
      (pkg_package (LVar (0, 0)) (BVar None))
      (RF.GOr (pkg_fast (LVar (0, 0))) (pkg_public (LVar (0, 0))))
      pkg_initial_state)
    pkg_root_continuation.

(** Два реальных шага LTS достигают активной подготовки первого [R].
    Утверждение не предполагает существования ответа или исполнения. *)
Theorem pkg_first_prepare_reachable :
  RuleSearch.tree_reaches
    (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state)
    pkg_first_prepare_tree.
Proof.
  unfold pkg_root, pkg_first_prepare_tree, pkg_root_continuation, pkg_rule.
  eapply RuleSearch.Reaches_step.
  - apply RuleSearch.Step_and.
  - eapply RuleSearch.Reaches_step.
    + eapply RuleSearch.Step_product_nonanswer_more with (l := RuleSearch.RTick).
      * exact I.
      * apply RuleSearch.Step_rule_enter.
    + apply RuleSearch.Reaches_refl.
Qed.

(** Конкретный успешный шаг полного matcher в активном первом вызове. *)
Theorem pkg_first_prepare_actual_step :
  exists next, RuleSearch.step pkg_first_prepare_tree RuleSearch.RTick
    (RuleSearch.RRunning next).
Proof.
  unfold pkg_first_prepare_tree.
  eapply ex_intro.
  eapply RuleSearch.Step_product_nonanswer_more with (l := RuleSearch.RTick).
  - exact I.
  - eapply RuleSearch.Step_prepare_success.
    exact pkg_initial_actual_prepare.
Qed.

Print Assumptions pkg_first_prepare_reachable.
Print Assumptions pkg_first_prepare_actual_step.

(** Локальная гипотеза второго вхождения хранит логическое имя [Z]. *)
Definition pkg_anchor_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 4 (LVar (1, 0));
     RF.closure_env := closed_environment |}.

(** Представительная подстановка запроса: красный тег и свободный [Z]. *)
Definition pkg_red_open (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Cst 0 else LVar x.

(** Без Anchor свободное имя [Z] обобщается в производной. *)
Example pkg_red_derived_without_anchor :
  RulePreparationSymbolicGeneralization.symbolic_derived pkg_red_open
    (fun x => StoreImpl.lookup x
      (StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty))
    closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0)))
    (pkg_offer (LVar (0, 0)) (LVar (2, 0)))
    (pkg_package (LVar (0, 0)) (LVar (2, 0))) [(2, 0)] pkg_program =
  RulePreparationDerive.close_many [(1, 0)]
    (pkg_package (Cst 0) (LVar (1, 0))).
Proof.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  cbn [RulePreparationSymbolicGeneralization.symbolic_goal_support
    RulePreparationSymbolicGeneralization.symbolic_clause_support
    RulePreparationSymbolicGeneralization.symbolic_context_support
    RulePreparationSymbolicGeneralization.symbolic_term_support
    pkg_offer pkg_package pkg_pair pkg_program pkg_ok pkg_producer
    pkg_lift pkg_red_open].
  cbv [pkg_red_open].
  cbn [RulePreparationSymbolicGeneralization.symbolic_context_support
    RulePreparationSymbolicGeneralization.symbolic_clause_support
    RulePreparationSymbolicGeneralization.symbolic_goal_support
    RulePreparationSymbolicGeneralization.symbolic_term_support pkg_program pkg_ok
    pkg_producer pkg_pair pkg_lift pkg_package
    RulePreparationDerive.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  repeat rewrite StoreImpl.lookup_set_neq by discriminate.
  repeat rewrite StoreImpl.lookup_empty.
  cbn.
  repeat rewrite StoreImpl.lookup_set_eq.
  repeat rewrite StoreImpl.lookup_set_neq by discriminate.
  repeat rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** При наличии Anchor то же имя захвачено контекстом и не обобщается. *)
Example pkg_red_derived_with_anchor :
  RulePreparationSymbolicGeneralization.symbolic_derived pkg_red_open
    (fun x => StoreImpl.lookup x
      (StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty))
    closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0)))
    (pkg_offer (LVar (0, 0)) (LVar (2, 0)))
    (pkg_package (LVar (0, 0)) (LVar (2, 0))) [(2, 0)]
    (pkg_anchor_closure :: pkg_program) =
  pkg_package (Cst 0) (LVar (1, 0)).
Proof.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  cbn [RulePreparationSymbolicGeneralization.symbolic_goal_support
    RulePreparationSymbolicGeneralization.symbolic_clause_support
    RulePreparationSymbolicGeneralization.symbolic_context_support
    RulePreparationSymbolicGeneralization.symbolic_term_support
    pkg_offer pkg_package pkg_pair pkg_program pkg_ok pkg_producer
    pkg_anchor_closure pkg_lift pkg_red_open].
  cbv [pkg_red_open].
  cbn [RulePreparationSymbolicGeneralization.symbolic_context_support
    RulePreparationSymbolicGeneralization.symbolic_clause_support
    RulePreparationSymbolicGeneralization.symbolic_goal_support
    RulePreparationSymbolicGeneralization.symbolic_term_support pkg_anchor_closure
    pkg_program pkg_ok pkg_producer pkg_pair pkg_lift pkg_package
    RulePreparationDerive.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  repeat rewrite StoreImpl.lookup_set_neq by discriminate.
  repeat rewrite StoreImpl.lookup_empty.
  cbn.
  repeat rewrite StoreImpl.lookup_set_eq.
  repeat rewrite StoreImpl.lookup_set_neq by discriminate.
  repeat rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

Print Assumptions pkg_red_derived_without_anchor.
Print Assumptions pkg_red_derived_with_anchor.

(** Два полученных синтаксических результата действительно различны:
    первый имеет внешний программный квантор, второй — конъюнкцию. *)
Corollary pkg_red_anchor_changes_derivative :
  RulePreparationSymbolicGeneralization.symbolic_derived pkg_red_open
    (fun x => StoreImpl.lookup x
      (StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty))
    closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0)))
    (pkg_offer (LVar (0, 0)) (LVar (2, 0)))
    (pkg_package (LVar (0, 0)) (LVar (2, 0))) [(2, 0)] pkg_program <>
  RulePreparationSymbolicGeneralization.symbolic_derived pkg_red_open
    (fun x => StoreImpl.lookup x
      (StoreImpl.set (2, 0) (LVar (1, 0)) StoreImpl.empty))
    closed_environment
    (pkg_offer (LVar (0, 0)) (LVar (1, 0)))
    (pkg_offer (LVar (0, 0)) (LVar (2, 0)))
    (pkg_package (LVar (0, 0)) (LVar (2, 0))) [(2, 0)]
    (pkg_anchor_closure :: pkg_program).
Proof.
  rewrite pkg_red_derived_without_anchor, pkg_red_derived_with_anchor.
  discriminate.
Qed.

Print Assumptions pkg_red_anchor_changes_derivative.

(** Подготовительное обязательство упаковано по синтаксическому узлу,
    чтобы переносить его на правило любого типа без [Eqdep]. *)
Definition pkg_prepare_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall (env : environment B) level s
        (Sn : store_normalizes (store s)),
      RuleSearch.state_wf s -> RF.goal_wf (next_id s) level g ->
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k => fun e =>
           exists vs a' d' matching prepared,
             RulePreparation.prepare level s Sn e q n a d =
               Some (vs, a', d', matching, prepared)
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Исходное правило всегда успешно подготавливается в корректном
    состоянии; условие существования чистого решения здесь не требуется. *)
Lemma pkg_prepare_obligation_rule :
  pkg_prepare_obligation (Symbolic_goal Empty_set pkg_rule).
Proof.
  cbn [pkg_prepare_obligation pkg_rule].
  intros env level s Sn State Goal.
  assert (Old : 0 < next_id s).
  { pose proof (pkg_rule_old_bound (next_id s) level Goal). lia. }
  destruct State as [Below _].
  do 5 eexists. exact (pkg_actual_prepare_exact level s Sn env Below Old).
Qed.

(** Любое символически достижимое правило этого примера успешно проходит
    реальную подготовку в корректном состоянии, независимо от контекста. *)
Theorem pkg_symbolic_rule_actual_prepare :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k (env : environment B) level s
    (Sn : store_normalizes (store s)),
  symbolic_reachable pkg_root pkg_program (Symbolic_goal B (RF.GRule q n a d k)) ->
  RuleSearch.state_wf s ->
  RF.goal_wf (next_id s) level (RF.GRule q n a d k) ->
  exists vs a' d' matching prepared,
    RulePreparation.prepare level s Sn env q n a d =
      Some (vs, a', d', matching, prepared).
Proof.
  intros B q n a d k env level s Sn Reach State Goal.
  pose proof (pkg_reachable_rule_exact B q n a d k Reach) as Exact.
  pose proof pkg_prepare_obligation_rule as Contract.
  rewrite <- Exact in Contract. cbn [pkg_prepare_obligation] in Contract.
  exact (Contract env level s Sn State Goal).
Qed.

Print Assumptions pkg_prepare_obligation_rule.
Print Assumptions pkg_symbolic_rule_actual_prepare.

(** Классифицированная производная не содержит новых конструкций [GRule]. *)
Lemma pkg_tame_only_rule :
  (forall B (g : RF.goal B), pkg_tame_goal g = true -> pkg_only_rule_goal g) /\
  (forall B (d : RF.clause B),
    pkg_tame_clause d = true -> pkg_only_rule_clause d).
Proof.
  apply RF.formula_mutual_ind; simpl; intros;
    repeat rewrite Bool.andb_true_iff in *;
    try discriminate; intuition eauto.
Qed.

(** Допустимая цель сохраняет классификатор заключений и единственность
    встречающегося правила. *)
Definition pkg_safe_goal {B} (g : RF.goal B) : Prop :=
  pkg_good_goal g = true /\ pkg_only_rule_goal g.

(** Допустимая программная формула удовлетворяет той же проверке. *)
Definition pkg_safe_clause {B} (d : RF.clause B) : Prop :=
  pkg_good_clause d = true /\ pkg_only_rule_clause d.

(** Контекст допустим покомпонентно, независимо от окружений замыканий. *)
Definition pkg_safe_context (ctx : RF.context) : Prop :=
  Forall (fun c => pkg_safe_clause (RF.closure_clause c)) ctx.

(** Допустимость сохранённого обычного продолжения. *)
Definition pkg_safe_cont (k : RuleSearch.continuation) : Prop :=
  pkg_safe_context (RuleSearch.rcont_context k) /\
  pkg_safe_goal (RuleSearch.rcont_goal k).

(** Для сохранённого продолжения правила дополнительно классифицируется
    открытое заключение, из которого будет построена производная. *)
Definition pkg_safe_rule_cont (k : RuleSearch.rule_continuation) : Prop :=
  pkg_safe_context (RuleSearch.rr_context k) /\
  pkg_safe_goal (RuleSearch.rr_continuation k) /\
  pkg_tame_clause (RuleSearch.rr_open_conclusion k) = true.

(** Синтаксический инвариант всех активных и сохранённых частей дерева. *)
Fixpoint pkg_safe_tree (tree : RuleSearch.search_tree) : Prop :=
  match tree with
  | RuleSearch.RLeaf ctx _ _ g _ => pkg_safe_context ctx /\ pkg_safe_goal g
  | RuleSearch.RSelect ctx rest _ _ _ _ =>
      pkg_safe_context ctx /\ pkg_safe_context rest
  | RuleSearch.RBackchain ctx _ _ d _ _ _ =>
      pkg_safe_context ctx /\ pkg_safe_clause d
  | RuleSearch.RPrepare ctx _ _ q n a d k _ =>
      pkg_safe_context ctx /\ pkg_safe_goal (RF.GRule q n a d k)
  | RuleSearch.RSum l r => pkg_safe_tree l /\ pkg_safe_tree r
  | RuleSearch.RProduct l k => pkg_safe_tree l /\ pkg_safe_cont k
  | RuleSearch.RRuleProduct l k => pkg_safe_tree l /\ pkg_safe_rule_cont k
  end.

(** Начальная программа удовлетворяет синтаксическому инварианту. *)
Lemma pkg_initial_safe_tree :
  pkg_safe_tree
    (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state).
Proof.
  unfold pkg_safe_tree, pkg_safe_context, pkg_safe_clause, pkg_safe_goal,
    pkg_program, pkg_ok, pkg_producer, pkg_root, pkg_rule, pkg_offer,
    pkg_package, pkg_fast, pkg_public, pkg_pair.
  simpl. repeat constructor.
Qed.

(** Вычисленная из любого нормализуемого ответа производная остаётся
    классифицированной, если открытое заключение классифицировано. *)
Lemma pkg_actual_derived_tame :
  forall B s (Sn : store_normalizes (store s)) (env : environment B)
    q a (d : RF.clause B) vs matching ctx,
  pkg_tame_clause d = true ->
  pkg_tame_clause
    (RulePreparationDerive.derive_ctx s Sn env q a d vs matching ctx) = true.
Proof.
  intros B s Sn env q a d vs matching ctx Tame.
  rewrite <- RulePreparationSymbolicGeneralization.symbolic_derived_derive_ctx.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived.
  apply pkg_tame_close_many.
  now rewrite !(proj2 pkg_tame_sigma).
Qed.

(** Возобновление сохранённого правила добавляет только допустимую
    производную и возвращается к сохранённому допустимому продолжению. *)
Lemma pkg_resume_rule_safe :
  forall k s (Sn : store_normalizes (store s)),
  pkg_safe_rule_cont k -> pkg_safe_tree (RuleSearch.resume_rule k s Sn).
Proof.
  intros k s Sn [Context [Goal Tame]].
  unfold RuleSearch.resume_rule. cbn [pkg_safe_tree].
  split; [|exact Goal].
  constructor; [|exact Context].
  unfold pkg_safe_clause. simpl.
  pose proof (pkg_actual_derived_tame _ _ Sn (RuleSearch.rr_env k)
    (RuleSearch.rr_query k) (RuleSearch.rr_open_premise k)
    (RuleSearch.rr_open_conclusion k) (RuleSearch.rr_fresh k)
    (RuleSearch.rr_match_store k) (RuleSearch.rr_context k) Tame) as Der.
  split; [now apply (proj2 pkg_tame_good)|now apply (proj2 pkg_tame_only_rule)].
Qed.

Print Assumptions pkg_tame_only_rule.
Print Assumptions pkg_initial_safe_tree.
Print Assumptions pkg_actual_derived_tame.
Print Assumptions pkg_resume_rule_safe.

(** Успешная фактическая подготовка раскрывает классифицированное
    заключение, не меняя его классификацию. *)
Lemma pkg_actual_prepare_tame :
  forall B level s (Sn : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching prepared,
  pkg_tame_clause d = true ->
  RulePreparation.prepare level s Sn env q n a d =
    Some (vs, a', d', matching, prepared) ->
  pkg_tame_clause d' = true.
Proof.
  intros B level s Sn env q n a d vs a' d' matching prepared Tame Prep.
  unfold RulePreparation.prepare in Prep.
  destruct (RulePreparation.allocate_fresh level n s) as [xs st] eqn:Alloc.
  cbn zeta in Prep.
  match type of Prep with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prep; subst. now apply pkg_tame_open_telescope.
Qed.

Print Assumptions pkg_actual_prepare_tame.

(** Один фактический переход сохраняет синтаксический инвариант дерева. *)
Lemma pkg_step_safe :
  forall tree label next, RuleSearch.step tree label next ->
  pkg_safe_tree tree ->
  match next with RuleSearch.RStop => True
  | RuleSearch.RRunning tree' => pkg_safe_tree tree' end.
Proof.
  intros tree label next Step. induction Step; intros Safe;
    cbn [pkg_safe_tree pkg_safe_goal pkg_safe_clause pkg_safe_cont
      pkg_safe_rule_cont pkg_good_goal pkg_good_clause
      pkg_only_rule_goal pkg_only_rule_clause] in *;
    repeat rewrite Bool.andb_true_iff in *; try tauto.
  all: unfold pkg_safe_goal, pkg_safe_clause, pkg_safe_cont,
    pkg_safe_rule_cont in *; simpl in *.
  all: repeat rewrite Bool.andb_true_iff in *;
    try solve [unfold pkg_safe_goal, pkg_safe_clause in *; tauto].
  - split; [|tauto].
    unfold pkg_safe_context in *. constructor; [|tauto].
    unfold pkg_safe_clause. simpl. tauto.
  - assert (Tame : pkg_tame_clause d' = true).
    { eapply pkg_actual_prepare_tame; [|eassumption]. tauto. }
    unfold pkg_safe_goal. tauto.
  - destruct Safe as [Ctx Rest]. unfold pkg_safe_context in Rest.
    inversion Rest as [|? ? Head Tail]; subst.
    unfold pkg_safe_clause in Head. simpl in Head. tauto.
  - change (pkg_safe_tree (RuleSearch.resume_rule k s S)).
    apply pkg_resume_rule_safe. unfold pkg_safe_rule_cont. tauto.
  - split.
    + change (pkg_safe_tree (RuleSearch.resume_rule k s S)).
      apply pkg_resume_rule_safe. unfold pkg_safe_rule_cont. tauto.
    + unfold pkg_safe_rule_cont in *. tauto.
Qed.

Print Assumptions pkg_step_safe.

(** Любой конечный фактический префикс сохраняет синтаксический инвариант. *)
Lemma pkg_reaches_safe :
  forall tree next, RuleSearch.tree_reaches tree next ->
  pkg_safe_tree tree -> pkg_safe_tree next.
Proof.
  intros tree next Reach. induction Reach; intros Safe.
  - exact Safe.
  - apply IHReach. exact (pkg_step_safe t l (RuleSearch.RRunning u) H Safe).
Qed.

(** Активное поддерево наследует синтаксический и структурный инварианты;
    у произведений внутренняя граница выбирается отдельно. *)
Lemma pkg_active_safe :
  forall tree sub, active_subtree tree sub ->
  forall bound, RuleSearchInvariants.tree_structural bound tree ->
  pkg_safe_tree tree ->
  exists inner, RuleSearchInvariants.tree_structural inner sub /\ pkg_safe_tree sub.
Proof.
  intros tree sub Active. induction Active; intros bound Structural Safe.
  - exists bound. auto.
  - cbn [RuleSearchInvariants.tree_structural pkg_safe_tree] in *.
    eapply (IHActive bound); tauto.
  - cbn [RuleSearchInvariants.tree_structural pkg_safe_tree] in *.
    eapply (IHActive bound); tauto.
  - cbn [RuleSearchInvariants.tree_structural pkg_safe_tree] in *.
    destruct Structural as [inner [_ [Left _]]].
    destruct Safe as [LeftSafe _]. eapply IHActive; eauto.
  - cbn [RuleSearchInvariants.tree_structural pkg_safe_tree] in *.
    destruct Structural as [inner [_ [Left _]]].
    destruct Safe as [LeftSafe _]. eapply IHActive; eauto.
Qed.

(** Исходное состояние и начальный лист корректны при границе [2]. *)
Lemma pkg_initial_leaf_wf :
  RuleSearch.leaf_wf pkg_program closed_environment 0 pkg_root pkg_initial_state.
Proof.
  unfold RuleSearch.leaf_wf. split.
  - unfold RuleSearch.state_wf, fresh_state, store_below, scoped_store.
    split.
    + intros x t Lookup. simpl in Lookup.
      rewrite StoreImpl.lookup_empty in Lookup. discriminate.
    + split; [exact pkg_initial_normal|].
      intros x t Lookup. simpl in Lookup.
      rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split.
    + unfold RF.context_wf, pkg_program.
      repeat (constructor;
        [unfold RF.closure_wf, pkg_ok, pkg_producer, pkg_pair;
         simpl; split; [intros []|]; simpl; tauto|]).
      constructor.
    + split.
      * intros [].
      * unfold pkg_root, pkg_rule, pkg_offer, pkg_package, pkg_fast,
          pkg_public, pkg_pair, pkg_initial_state.
        simpl. intuition lia.
Qed.

Print Assumptions pkg_reaches_safe.
Print Assumptions pkg_active_safe.
Print Assumptions pkg_initial_leaf_wf.

(** В каждом достижимом активном узле подготовки реально вызывается
    единственное допустимое правило и полный matcher завершается успехом.
    Дополнительное чистое решение запроса не предполагается. *)
Theorem pkg_reachable_active_prepare :
  forall u B ctx (env : environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (Sn : store_normalizes (store s)),
  RuleSearch.tree_reaches
    (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state) u ->
  active_subtree u (RuleSearch.RPrepare ctx env level q n a d k s) ->
  exists vs a' d' matching prepared,
    RulePreparation.prepare level s Sn env q n a d =
      Some (vs, a', d', matching, prepared).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active.
  assert (Root : RuleSearchInvariants.tree_structural 2
    (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state)).
  { simpl. split; [exact pkg_initial_leaf_wf|lia]. }
  pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _ Root Reach)
    as Structural.
  pose proof (pkg_reaches_safe _ _ Reach pkg_initial_safe_tree) as Safe.
  destruct (pkg_active_safe _ _ Active 2 Structural Safe) as [inner [W F]].
  cbn [RuleSearchInvariants.tree_structural RuleSearch.prepare_wf
    RuleSearch.leaf_wf] in W.
  cbn [pkg_safe_tree pkg_safe_goal pkg_only_rule_goal] in F.
  destruct F as [_ [_ [Exact _]]].
  destruct W as [[State [_ [_ Goal]]] _].
  pose proof pkg_prepare_obligation_rule as Contract.
  rewrite <- Exact in Contract. cbn [pkg_prepare_obligation] in Contract.
  exact (Contract env level s Sn State Goal).
Qed.

(** Точное глобальное условие [matching_well_formed] выполнено для
    начального дерева; никаких ответов поиска в предпосылку не добавлено. *)
Theorem pkg_initial_matching_well_formed :
  matching_well_formed
    (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active rho Scoped Model Uniform.
  eapply pkg_reachable_active_prepare; eassumption.
Qed.

Print Assumptions pkg_reachable_active_prepare.
Print Assumptions pkg_initial_matching_well_formed.

(** Образ производителя после произвольной подстановки. *)
Definition pkg_pure_producer (rho : variable -> runtime_term) c :=
  solution_closure rho (RuleTranslationContext.translate_closure (pkg_producer c)).

(** Образ факта OK после произвольной подстановки. *)
Definition pkg_pure_ok (rho : variable -> runtime_term) c :=
  solution_closure rho (RuleTranslationContext.translate_closure (pkg_ok c)).

(** Один производитель выводит Offer с произвольным допустимым носителем в
    любом расширении программы, содержащем оба исходных факта OK. *)
Lemma pkg_uniform_offer_from_program :
  forall rho c w bound level ctx B (env : environment B),
  proof_term bound level w ->
  In (pkg_pure_producer rho c) ctx ->
  In (pkg_pure_ok rho 2) ctx -> In (pkg_pure_ok rho 3) ctx ->
  uniform bound level ctx B env
    (PureFormulas.GAtom 0 (Con (Cst c) (lift_runtime w))).
Proof.
  intros rho c w bound level ctx B env W Prod Ok2 Ok3.
  eapply U_atom with (c := pkg_pure_producer rho c); [exact Prod|].
  unfold pkg_pure_producer, solution_closure,
    RuleTranslationContext.translate_closure, pkg_producer.
  simpl. rewrite instantiate_lift_runtime.
  eapply UB_forall with (witness := w); [exact W|].
  eapply UB_rule; [reflexivity|]. apply U_and.
  - eapply U_atom with (c := pkg_pure_ok rho 2); [exact Ok2|].
    unfold pkg_pure_ok, solution_closure,
      RuleTranslationContext.translate_closure, pkg_ok.
    simpl. apply UB_fact. reflexivity.
  - eapply U_atom with (c := pkg_pure_ok rho 3); [exact Ok3|].
    unfold pkg_pure_ok, solution_closure,
      RuleTranslationContext.translate_closure, pkg_ok.
    simpl. apply UB_fact. reflexivity.
Qed.

Print Assumptions pkg_uniform_offer_from_program.

(** Та же возможность для произвольного терма формулы, значение которого
    в текущем окружении равно допустимому runtime-свидетелю. *)
Lemma pkg_uniform_offer_term :
  forall rho c w bound level ctx B (env : environment B) (t : term B),
  proof_term bound level w -> instantiate env t = w ->
  In (pkg_pure_producer rho c) ctx ->
  In (pkg_pure_ok rho 2) ctx -> In (pkg_pure_ok rho 3) ctx ->
  uniform bound level ctx B env (PureFormulas.GAtom 0 (Con (Cst c) t)).
Proof.
  intros rho c w bound level ctx B env t W Value Prod Ok2 Ok3.
  pose proof (pkg_uniform_offer_from_program rho c w bound level ctx B env
    W Prod Ok2 Ok3) as Offer.
  apply herbrand_uniform_atomic_back in Offer.
  simpl in Offer. destruct Offer as [cl [Member Back]].
  eapply U_atom with (c := cl); [exact Member|].
  simpl in *. rewrite instantiate_lift_runtime in Back.
  now rewrite Value.
Qed.

Print Assumptions pkg_uniform_offer_term.

(** Чистое замыкание локального закона после выбранной подстановки. *)
Definition pkg_pure_law (rho : variable -> runtime_term) : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := solution_clause rho
       (RuleTranslation.law 1
         (RuleTranslation.translate_goal
           (pkg_offer (LVar (0, 0)) (BVar None)))
         (RuleTranslation.translate_clause
           (pkg_package (LVar (0, 0)) (BVar None))));
     PureFormulas.closure_env := solution_environment rho closed_environment |}.

(** Закон позволяет вывести обе конкретные Stored-ветви через исходного
    производителя Offer и оба факта OK. *)
Lemma pkg_uniform_fast_from_law :
  forall rho c bound level ctx B (env : environment B),
  rho (0, 0) = Cst c ->
  In (pkg_pure_law rho) ctx ->
  In (pkg_pure_producer rho c) ctx ->
  In (pkg_pure_ok rho 2) ctx -> In (pkg_pure_ok rho 3) ctx ->
  uniform bound level ctx B env
    (RuleTranslation.translate_goal (pkg_fast (Cst c))).
Proof.
  intros rho c bound level ctx B env Color Law Prod Ok2 Ok3.
  simpl. apply U_and.
  all: eapply U_atom with (c := pkg_pure_law rho); [exact Law|].
  all: unfold pkg_pure_law, RuleTranslation.law,
    RuleTranslation.guard_close, pkg_offer, pkg_package, pkg_pair in *.
  all: cbn [RuleTranslation.translate_goal RuleTranslation.translate_clause
    RuleGuard.pure_guard RuleGuard.guard_rename_goal RuleGuard.guard_rename_term
    solution_clause solution_goal solution_term pkg_lift].
  all: rewrite Color; simpl.
  all: eapply UB_forall with (witness := Con (Cst c) (Cst _)).
  1,3: split; [intros i I; contradiction|simpl; auto].
  all: apply UB_and_l.
  all: eapply UB_forall with (witness := Cst _).
  1,3: split; [intros i I; contradiction|exact I].
  all: eapply UB_rule; [reflexivity|].
  all: eapply pkg_uniform_offer_term; try eassumption; try reflexivity.
  all: split; [intros i I; contradiction|simpl; auto].
Qed.

Print Assumptions pkg_uniform_fast_from_law.

(** Один вызов [R] имеет чистый вывод из программы для любого допустимого
    значения [Z]; продолжение пользуется нетривиальной ветвью Fast. *)
Lemma pkg_uniform_rule_from_program :
  forall rho c z bound level ctx,
  rho (0, 0) = Cst c -> rho (1, 0) = z ->
  proof_term bound level z ->
  In (pkg_pure_producer rho c) ctx ->
  In (pkg_pure_ok rho 2) ctx -> In (pkg_pure_ok rho 3) ctx ->
  uniform bound level ctx Empty_set (solution_environment rho closed_environment)
    (solution_goal rho (RuleTranslation.translate_goal pkg_rule)).
Proof.
  intros rho c z bound level ctx Color Z W Prod Ok2 Ok3.
  cbn [pkg_rule RuleTranslation.translate_goal solution_goal pkg_offer pkg_pair
    solution_term]. rewrite Color, Z. simpl.
  apply U_and.
  - eapply pkg_uniform_offer_from_program; eassumption.
  - apply U_implies. apply U_or_l.
    change (uniform bound level
      (pkg_pure_law rho :: ctx) Empty_set
      (solution_environment rho closed_environment)
      (solution_goal rho (RuleTranslation.translate_goal
        (pkg_fast (LVar (0, 0)))))).
    replace (solution_goal rho
      (RuleTranslation.translate_goal (pkg_fast (LVar (0, 0)))))
      with (RuleTranslation.translate_goal (@pkg_fast Empty_set (Cst c))).
    2: { cbn [pkg_fast RuleTranslation.translate_goal solution_goal
           solution_term pkg_pair]. now rewrite Color. }
    eapply pkg_uniform_fast_from_law with (rho := rho).
    + exact Color.
    + now left.
    + now right.
    + now right.
    + now right.
Qed.

Print Assumptions pkg_uniform_rule_from_program.

(** Оба вхождения правила, включая второе под Anchor, имеют совместный
    чистый вывод для любого допустимого значения [Z] и любого из двух тегов. *)
Theorem pkg_uniform_root :
  forall rho c z bound level,
  (c = 0 \/ c = 1) -> rho (0, 0) = Cst c -> rho (1, 0) = z ->
  proof_term bound level z ->
  uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context pkg_program))
    Empty_set (solution_environment rho closed_environment)
    (solution_goal rho (RuleTranslation.translate_goal pkg_root)).
Proof.
  intros rho c z bound level Choice Color Z W.
  set (ctx := solution_context rho
    (RuleTranslationContext.translate_context pkg_program)).
  assert (Prod : In (pkg_pure_producer rho c) ctx).
  { unfold ctx, solution_context, RuleTranslationContext.translate_context,
      pkg_pure_producer, pkg_program.
    apply in_map. apply in_map. simpl.
    destruct Choice as [E|E]; subst c; auto. }
  assert (Ok2 : In (pkg_pure_ok rho 2) ctx).
  { unfold ctx, solution_context, RuleTranslationContext.translate_context,
      pkg_pure_ok, pkg_program. apply in_map. apply in_map. simpl; auto. }
  assert (Ok3 : In (pkg_pure_ok rho 3) ctx).
  { unfold ctx, solution_context, RuleTranslationContext.translate_context,
      pkg_pure_ok, pkg_program. apply in_map. apply in_map. simpl; auto. }
  fold ctx. cbn [pkg_root RuleTranslation.translate_goal solution_goal].
  apply U_and.
  - eapply pkg_uniform_rule_from_program; eassumption.
  - apply U_implies. eapply pkg_uniform_rule_from_program;
      try eassumption; now right.
Qed.

Print Assumptions pkg_uniform_root.

(** Каждое исполнение начального дерева выдаёт ответ, представляющий
    выбранное решение на всех уровнях старых идентификаторов [0] и [1].
    Значение [Z] произвольно, если оно допустимо на выбранной границе. *)
Theorem pkg_every_execution_represents :
  forall rho c z bound trace,
  (c = 0 \/ c = 1) -> rho (0, 0) = Cst c -> rho (1, 0) = z ->
  scoped_instance rho -> 2 <= bound -> proof_term bound 0 z ->
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state))
    trace ->
  exists out, in_stream (RuleSearch.RAnswer out) trace /\
    represents_below 2 rho out.
Proof.
  intros rho c z bound trace Choice Color Z Scoped Bound Witness Exec.
  assert (Model : store_model rho (store pkg_initial_state)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  pose proof (pkg_uniform_root rho c z bound 0 Choice Color Z Witness) as U.
  destruct ((proj1 uniform_has_bounded_height) _ _ _ _ _ _ U)
    as [height Height].
  assert (Ranked : exists rank, ranked_uniform height rank bound 0
    (marked_solution_context rho (marked_translate_context pkg_program))
    Empty_set (solution_environment rho closed_environment)
    (marked_solution_goal rho (marked_translate_goal pkg_root))).
  { eapply (proj1 bounded_uniform_marked_lift); [exact Height| |].
    - now rewrite erase_solution_context, erase_marked_translate_context.
    - now rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate). }
  destruct Ranked as [rank Ranked].
  eapply (proj1 (ranked_wide_conditional_lifting_mutual Empty_set pkg_root
    pkg_program pkg_symbolic_invariant pkg_ranked_symbolic_invariant_wide
    rank height) Empty_set pkg_program closed_environment 0 pkg_root
    pkg_initial_state rho trace bound).
  - apply Reach_root.
  - intros cl InCl. now apply Reach_program.
  - exact pkg_initial_leaf_wf.
  - exact pkg_initial_matching_well_formed.
  - exact Model.
  - exact Scoped.
  - exact Bound.
  - exact Ranked.
  - exact Exec.
Qed.

Print Assumptions pkg_every_execution_represents.

(** Начальное структурно корректное дерево имеет фактическое исполнение. *)
Lemma pkg_execution_exists :
  exists trace, RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state))
    trace.
Proof.
  eapply RuleSearchScheduling.structural_execution_exists with (bound := 2).
  simpl. split; [exact pkg_initial_leaf_wf|lia].
Qed.

(** Подстановка фиксирует цвет и [Z], оставляя все прочие имена
    тождественными, в том числе имена любых уровней. *)
Definition pkg_target (c : nat) (z : runtime_term) (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Cst c
  else if variable_eq_dec x (1, 0) then z else LVar x.

(** Допустимость значения [Z] на нулевом уровне обеспечивает допустимость
    всей подстановки, без ограничения её образов вне старой границы. *)
Lemma pkg_target_scoped :
  forall c z, scoped_term 0 z -> scoped_instance (pkg_target c z).
Proof.
  intros c z Scope [i l]. unfold pkg_target.
  destruct (variable_eq_dec (i, l) (0, 0)) as [E|E].
  - simpl. exact I.
  - destruct (variable_eq_dec (i, l) (1, 0)) as [F|F].
    + inversion F; subst. exact Scope.
    + simpl. lia.
Qed.

(** Для каждого из двух цветов и каждого допустимого значения [Z]
    существует фактическое исполнение с конечным вхождением ответа,
    представляющего одну и ту же целевую подстановку на всей старой
    границе, включая имена произвольного уровня. *)
Theorem pkg_actual_answer_for_color_and_handle :
  forall c z bound,
  (c = 0 \/ c = 1) -> 2 <= bound -> proof_term bound 0 z ->
  exists trace out,
    RuleSearch.executes
      (RuleSearch.RRunning
        (RuleSearch.RLeaf pkg_program closed_environment 0
          pkg_root pkg_initial_state)) trace /\
    in_stream (RuleSearch.RAnswer out) trace /\
    represents_below 2 (pkg_target c z) out.
Proof.
  intros c z bound Choice Bound Witness.
  destruct pkg_execution_exists as [trace Exec].
  assert (Color : pkg_target c z (0, 0) = Cst c) by reflexivity.
  assert (Z : pkg_target c z (1, 0) = z) by reflexivity.
  assert (Scoped : scoped_instance (pkg_target c z)).
  { apply pkg_target_scoped. exact (proj2 Witness). }
  destruct (pkg_every_execution_represents (pkg_target c z) c z bound trace
    Choice Color Z Scoped Bound Witness Exec) as [out [Member Rep]].
  exists trace, out. auto.
Qed.

Print Assumptions pkg_execution_exists.
Print Assumptions pkg_target_scoped.
Print Assumptions pkg_actual_answer_for_color_and_handle.

(** Одно фактическое исполнение содержит конечные вхождения ответов для
    обоих цветов при одном выбранном допустимом значении [Z]. Не
    утверждается, что это различные состояния или что один ответ покрывает
    все возможные значения [Z]. *)
Theorem pkg_actual_red_and_blue :
  forall z bound, 2 <= bound -> proof_term bound 0 z ->
  exists trace red blue,
    RuleSearch.executes
      (RuleSearch.RRunning
        (RuleSearch.RLeaf pkg_program closed_environment 0
          pkg_root pkg_initial_state)) trace /\
    in_stream (RuleSearch.RAnswer red) trace /\
    represents_below 2 (pkg_target 0 z) red /\
    in_stream (RuleSearch.RAnswer blue) trace /\
    represents_below 2 (pkg_target 1 z) blue.
Proof.
  intros z bound Bound Witness.
  destruct pkg_execution_exists as [trace Exec].
  assert (RedScoped : scoped_instance (pkg_target 0 z)).
  { apply pkg_target_scoped. exact (proj2 Witness). }
  assert (BlueScoped : scoped_instance (pkg_target 1 z)).
  { apply pkg_target_scoped. exact (proj2 Witness). }
  destruct (pkg_every_execution_represents (pkg_target 0 z) 0 z bound trace
    (or_introl eq_refl) eq_refl eq_refl RedScoped Bound Witness Exec)
    as [red [RedIn RedRep]].
  destruct (pkg_every_execution_represents (pkg_target 1 z) 1 z bound trace
    (or_intror eq_refl) eq_refl eq_refl BlueScoped Bound Witness Exec)
    as [blue [BlueIn BlueRep]].
  exists trace, red, blue. auto.
Qed.

Print Assumptions pkg_actual_red_and_blue.

(** У каждого конечного runtime-терма есть конечная граница идентификаторов. *)
Lemma pkg_runtime_has_bound :
  forall z : runtime_term, exists bound, ids_below bound z.
Proof.
  induction z as [x|x|b|c|a [na A] b [nb B]].
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. subst; lia.
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. subst; lia.
  - destruct b.
  - exists 0. unfold ids_below. simpl. intros i [].
  - exists (Nat.max na nb). apply ids_below_pair. split.
    + eapply ids_below_mono; [apply Nat.le_max_l|exact A].
    + eapply ids_below_mono; [apply Nat.le_max_r|exact B].
Qed.

(** Выбор границы не ограничивает значение [Z]: достаточно его обычной
    допустимости на уровне исходного запроса. *)
Corollary pkg_actual_red_and_blue_scoped :
  forall z, scoped_term 0 z ->
  exists trace red blue,
    RuleSearch.executes
      (RuleSearch.RRunning
        (RuleSearch.RLeaf pkg_program closed_environment 0
          pkg_root pkg_initial_state)) trace /\
    in_stream (RuleSearch.RAnswer red) trace /\
    represents_below 2 (pkg_target 0 z) red /\
    in_stream (RuleSearch.RAnswer blue) trace /\
    represents_below 2 (pkg_target 1 z) blue.
Proof.
  intros z Scope. destruct (pkg_runtime_has_bound z) as [n Below].
  eapply pkg_actual_red_and_blue with (bound := Nat.max 2 n).
  - apply Nat.le_max_l.
  - split; [|exact Scope].
    eapply ids_below_mono; [apply Nat.le_max_r|exact Below].
Qed.

Print Assumptions pkg_runtime_has_bound.
Print Assumptions pkg_actual_red_and_blue_scoped.

(** Для обоих цветов существуют конечные пути самой LTS, заканчивающиеся
    отвечающим шагом. Остаток в каждом ответе один на всю старую границу;
    само доказательство не перечисляет конкретные промежуточные деревья. *)
Theorem pkg_actual_red_blue_finite_paths :
  forall z, scoped_term 0 z ->
  exists red blue red_tree blue_tree red_next blue_next,
    RuleSearch.tree_reaches
      (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state)
      red_tree /\
    RuleSearch.step red_tree (RuleSearch.RAnswer red) red_next /\
    represents_below 2 (pkg_target 0 z) red /\
    RuleSearch.tree_reaches
      (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state)
      blue_tree /\
    RuleSearch.step blue_tree (RuleSearch.RAnswer blue) blue_next /\
    represents_below 2 (pkg_target 1 z) blue.
Proof.
  intros z Scope.
  destruct (pkg_actual_red_and_blue_scoped z Scope)
    as [trace [red [blue [Exec [RedIn [RedRep [BlueIn BlueRep]]]]]]].
  apply (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    _ red trace Exec)) in RedIn.
  apply (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    _ blue trace Exec)) in BlueIn.
  destruct RedIn as [red_tree [red_next [RedReach RedStep]]].
  destruct BlueIn as [blue_tree [blue_next [BlueReach BlueStep]]].
  exists red, blue, red_tree, blue_tree, red_next, blue_next.
  repeat split; assumption.
Qed.

Print Assumptions pkg_actual_red_blue_finite_paths.

(** Более сильная форма не выбирает специальное исполнение: в любом
    исполнении начального дерева присутствуют представляющие ответы для
    обоих цветов и каждого фиксированного допустимого [Z]. *)
Theorem pkg_every_execution_red_and_blue :
  forall trace z,
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf pkg_program closed_environment 0 pkg_root pkg_initial_state))
    trace ->
  scoped_term 0 z ->
  exists red blue,
    in_stream (RuleSearch.RAnswer red) trace /\
    represents_below 2 (pkg_target 0 z) red /\
    in_stream (RuleSearch.RAnswer blue) trace /\
    represents_below 2 (pkg_target 1 z) blue.
Proof.
  intros trace z Exec Scope.
  destruct (pkg_runtime_has_bound z) as [n Below].
  set (bound := Nat.max 2 n).
  assert (Bound : 2 <= bound) by (unfold bound; apply Nat.le_max_l).
  assert (Witness : proof_term bound 0 z).
  { split; [|exact Scope]. eapply ids_below_mono;
      [unfold bound; apply Nat.le_max_r|exact Below]. }
  assert (RedScoped : scoped_instance (pkg_target 0 z))
    by (now apply pkg_target_scoped).
  assert (BlueScoped : scoped_instance (pkg_target 1 z))
    by (now apply pkg_target_scoped).
  destruct (pkg_every_execution_represents (pkg_target 0 z) 0 z bound trace
    (or_introl eq_refl) eq_refl eq_refl RedScoped Bound Witness Exec)
    as [red [RedIn RedRep]].
  destruct (pkg_every_execution_represents (pkg_target 1 z) 1 z bound trace
    (or_intror eq_refl) eq_refl eq_refl BlueScoped Bound Witness Exec)
    as [blue [BlueIn BlueRep]].
  exists red, blue. auto.
Qed.

Print Assumptions pkg_every_execution_red_and_blue.
