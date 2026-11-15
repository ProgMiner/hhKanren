From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Substitution.SubstitutionWalk
  Substitution.SubstitutionLower Unification.Unification
  Unification.UnificationSoundness.

(** * Что означает отказ унификации

    Полнота отказа дополняет корректность успеха: при указанных предпосылках
    конечный отказ исключает решение, допустимое по уровням переменных. Разбор
    отказа [lower] уже проведён в [SubstitutionLower]; здесь он сочетается с
    конфликтом жёстких голов и продолжением модели после успешной связи, чтобы
    рассмотреть весь вывод поиска. Утверждение относится именно к конечному
    выводу с результатом [None], а не к отсутствию конечного вывода. *)
(** Для индукции по поиску сформулируем условие сразу для произвольного списка.
    В ветви отказа оно исключает общую модель хранилища и всех уравнений,
    допустимую по уровням; свежесть и границы входа нужны для продолжения
    модели при выделении новых имён. При успехе условие тривиально. *)
Definition work_failure (work : list equation) (s : state)
    (result : option state) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> equations_below (next_id s) work ->
      store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work -> False
  end.

(** При обработке голов сохраняем отдельно и равенство их образов, и модель
    оставшегося списка. Предпосылки устойчивости голов к [walk] важны для
    случаев связывания: они позволяют отличить настоящий occurs-check от
    рефлексивного уравнения. Как и выше, содержательное условие относится
    только к отказу. *)
Definition heads_failure (a b : runtime_term) (todo : list equation)
    (s : state) (result : option state) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> ids_below (next_id s) a ->
      ids_below (next_id s) b -> equations_below (next_id s) todo ->
      store_model rho (store s) -> scoped_instance rho ->
      instance rho a = instance rho b -> equations_model rho todo ->
      walk (store s) a a -> walk (store s) b b -> False
  end.

(** Отказ каждого вывода списка или голов исключает соответствующую модель
    при условиях соответствующего инварианта. Взаимная индукция использует
    полноту отказа [lower], продолжение модели после успешной связи и
    инъективность синтаксического конструктора пары. Это не предположение об
    инъективности операции пары в произвольной модели Крипке. *)
Lemma unify_failure_complete :
    (forall work s result, unify_work work s result ->
       work_failure work s result) /\
    (forall a b todo s result, unify_heads a b todo s result ->
       heads_failure a b todo s result).
Proof.
  apply unify_mutind; unfold work_failure, heads_failure; simpl.
  - auto.
  - intros a b todo s a' b' result WA WB H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS B M SC EM.
    inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    inversion EM as [|ab rest E MT]; subst; simpl in *.
    eapply IH; eauto using walk_ids_below, walk_head_stable.
    rewrite <- (walk_instance _ _ _ _ WA M),
      <- (walk_instance _ _ _ _ WB M); exact E.
  - intros t todo s result H IH; destruct result; simpl in *; auto.
    intros rho FS A B BT M SC E EM WA WB; eapply IH; eauto.
  - intros x t todo s NE L rho FS BX BT B M SC E EM WX WT.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    eapply (lower_failure_no_solution x t s rho L FS X BT M SC); [|exact E].
    intro W; apply NE; symmetry; eapply walk_deterministic; eauto.
  - intros x t todo s u mid result NE L H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS BX BT B M SC E EM WX WT.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_solution_extension x t s u mid rho L FS X BT M SC E)
      as [q [FQ [NQ [A [MQ SQ]]]]].
    destruct (equations_transport _ _ _ _ _ NQ A B EM) as [BQ EQ].
    eapply IH; eauto.
  - intros t x todo s NV L rho FS BT BX B M SC E EM WT WX.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    eapply (lower_failure_no_solution x t s rho L FS X BT M SC); [|symmetry; exact E].
    intro W; pose proof (walk_deterministic _ _ _ _ WT W) as D.
    subst t; exact NV.
  - intros t x todo s u mid result NV L H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS BT BX B M SC E EM WT WX.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_solution_extension x t s u mid rho L FS X BT M SC
      (eq_sym E)) as [q [FQ [NQ [A [MQ SQ]]]]].
    destruct (equations_transport _ _ _ _ _ NQ A B EM) as [BQ EQ].
    eapply IH; eauto.
  - intros a b c d todo s result NE H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS AB CD B M SC E EM WA WB.
    apply ids_below_pair in AB as [A B'];
      apply ids_below_pair in CD as [C D].
    simpl in E; injection E as E1 E2.
    eapply IH; eauto.
    + constructor; [split; assumption|constructor; [split; assumption|exact B]].
    + constructor; [exact E1|constructor; assumption].
  - intros a b todo s C rho FS A B BT M SC E EM WA WB.
    exact (clash_instance_neq a b rho C E).
Qed.

(** Отказ поиска исключает решение, согласованное с хранилищем и уровнями,
    при свежести и ограниченности входа; берём компоненту списка инварианта. *)
Corollary unify_work_none_excludes_scoped_solution : forall work s rho,
    unify_work work s None -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> ~ equations_model rho work.
Proof.
  intros work s rho U FS B M SC EM.
  pose proof (proj1 unify_failure_complete work s None U) as F.
  exact (F rho FS B M SC EM).
Qed.

(** Отказ внешней спецификации исключает допустимое решение при тех же
    предпосылках: извлекаем вывод поиска и применяем полноту отказа. *)
Theorem unify_none_excludes_scoped_solution : forall work s rho,
    unify work s None -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> ~ equations_model rho work.
Proof.
  intros work s rho U FS B M SC EM.
  inversion U; subst.
  pose proof (proj1 unify_failure_complete work s None H0) as F.
  exact (F rho FS B M SC EM).
Qed.
