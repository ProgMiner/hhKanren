Require Import tests.PureUniformAllBoundCut.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformCut.

Require Import Pure.Uniform.PureUniformLemmaReuse tests.PureUniformStructuralExamples.

(** ** Сечение контекста: схема

    Здесь фиксируется, что требуется от программной формулы для её удаления
    из контекста. Гипотеза [atom_redundant] говорит: в любом
    контексте, при любом окружении и любой границе каждое атомарное следствие
    контекста с добавленной программной формулой выводимо и без неё. Это не общая
    корректность системы и не семантическая полнота — это свойство
    избыточности одной конкретной программной формулы.

    Обратите внимание: программная формула может стоять в произвольной
    позиции [d1 ++ c :: d2]. Это не косметическое обобщение, а существенная
    часть формулировки. При индукции по выводу правило [U_implies] добавляет
    новое замыкание в голову контекста; если бы гипотеза говорила только о
    головной позиции, индукция не прошла бы. Иначе говоря, для сечения нужна
    наследственная по расширениям контекста сверху избыточность формулы —
    именно тот промежуточный шаг, который в статье о конструкции [rule]
    соответствует переносу доказательства тела правила в расширенный
    контекст. Здесь эта наследственность входит в гипотезу, а не выдаётся за
    доказанную.

    Почему достаточно одного правила [U_atom]? Потому что контекст
    используется только в атомарном правиле: остальные правила либо не
    обращаются к контексту, либо добавляют замыкание в голову, либо
    сохраняют его целиком. Поэтому индукция по прямому выводу проходит, а
    обратная цепочка не требует отдельного индуктивного утверждения:
    атомарный случай уже покрыт гипотезой.

    Гипотеза не пуста: без неё утверждение ложно (контрпример
    [unit_fact_absent] из [tests.PureUniformStructuralExamples] показывает это для
    удаления факта из пустого контекста). *)

(** Атомарная избыточность требует удаления указанного вхождения [c]
    при любых границах и любом разложении контекста на префикс и суффикс. *)
Definition atom_redundant (c : closure) : Prop :=
  forall m k (d1 d2 : context) B (e : environment B) p (t : term B),
    uniform m k (d1 ++ c :: d2) B e (GAtom p t) ->
    uniform m k (d1 ++ d2) B e (GAtom p t).

(** Ограниченный вариант схемы сечения. Замыкание может стоять в произвольной
    позиции [d1 ++ c :: d2]; индукция ведётся по аннотации высоты
    [bounded_uniform], поэтому не требует зависимой индукции по производному
    объекту. Ограничена высота исходного вывода: заключение имеет тип
    [uniform] и не обещает той же границы высоты результата. Вторая часть
    взаимной формулировки утверждает только [True]. *)
Lemma uniform_context_cut_bounded : forall (c : closure),
    atom_redundant c ->
    (forall h n l (d : context) B (e : environment B) g,
       bounded_uniform h n l d B e g ->
       forall d1 d2, d = d1 ++ c :: d2 -> uniform n l (d1 ++ d2) B e g) /\
    (forall h n l (d : context) B (e : environment B)
       (cl : clause B) p t,
       bounded_uniform_back h n l d B e cl p t -> True).
Proof.
  intros c Hat.
  apply bounded_uniform_mutind; intros.
  - apply U_true.
  - apply U_eq; assumption.
  - apply U_and; [eapply H; eauto|eapply H0; eauto].
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists with (t := t).
    + exact p.
    + eapply H; eauto.
  - apply U_forall.
    + apply context_wf_of_keep with (d1 := d1) (c := c) (d2 := d2).
      match goal with H : d = d1 ++ c :: d2 |- _ => rewrite <- H end.
      assumption.
    + assumption.
    + assumption.
    + eapply H; eauto.
  - apply U_implies.
    eapply H with (d1 := {| closure_binders := B; closure_clause := c0;
                            closure_env := e |} :: d1) (d2 := d2).
    match goal with H : d = d1 ++ c :: d2 |- _ => rewrite H end.
    reflexivity.
  - eapply Hat. eapply U_atom with (c := c0).
    + match goal with H : d = d1 ++ c :: d2 |- _ => rewrite <- H end.
      assumption.
    + eapply (proj2 bounded_uniform_forget).
      match goal with H : d = d1 ++ c :: d2 |- _ => rewrite <- H end.
      match goal with
      | H : bounded_uniform_back _ _ _ d _ _ _ _ _ |- _ => exact H
      end.
  - exact I.
  - exact I.
  - exact I.
  - exact I.
  - exact I.
Qed.

(** Схема сечения в неограниченной форме: избыточное по атомам замыкание
    удаляется из головы контекста. *)
Theorem uniform_context_cut : forall (c : closure),
    atom_redundant c ->
    forall n l (d : context) B (e : environment B) g,
      uniform n l (c :: d) B e g -> uniform n l d B e g.
Proof.
  intros c Hat n l d B e g U.
  destruct (proj1 uniform_has_bounded_height n l (c :: d) B e g U) as [h H].
  exact (proj1 (uniform_context_cut_bounded c Hat) h n l (c :: d) B e g H
           [] d eq_refl).
Qed.

(** ** Что даёт старая схема и почему её нужно локализовать

    [atom_redundant] требует удаления [c] для атомов
    при **всех** суффиксах [d2]. Формально это в точности «все суффиксы»
    версии атомарного утверждения ниже. *)

Lemma atom_redundant_all_suffixes : forall (c : closure),
    atom_redundant c <->
    (forall (d0 : context) n l (d1 : context) B (e : environment B)
        p (t : term B),
        uniform n l (d1 ++ c :: d0) B e (GAtom p t) ->
        uniform n l (d1 ++ d0) B e (GAtom p t)).
Proof.
  intros c. split.
  - intros H d0 n l d1 B e p t U. exact (H n l d1 d0 B e p t U).
  - intros H n l d1 d2 B e p t U. exact (H d2 n l d1 B e p t U).
Qed.

(** ** Сравнение со старой схемой на конкретном примере

    Старая схема [atom_redundant] ложна уже для факта, который *уже*
    присутствует в программе: она требует избыточности и при пустом
    суффиксе. Новая предпосылка в этом же случае выполняется, и разрез
    работает ([uniform_context_cut_member]). Это конкретная иллюстрация
    того, что локализация по суффиксу [d0] — не косметика. *)

Lemma unit_fact_not_atom_redundant : ~ atom_redundant unit_fact.
Proof.
  intros H.
  apply unit_fact_absent.
  exact (H 0 0 [] [] Empty_set closed_environment 0 (Cst 0)
           unit_fact_uniform).
Qed.

(** А новая предпосылка для того же факта выполнена, если он есть в [d0]. *)
Lemma unit_fact_realizable :
    clause_realizable_below unit_fact [unit_fact].
Proof.
  apply realizable_below_of_member. left; reflexivity.
Qed.

(** И разрез работает: дубликат в голове контекста устраним. *)
Corollary unit_fact_cut :
  forall n l B (e : environment B) g,
    uniform n l (unit_fact :: [unit_fact]) B e g ->
    uniform n l [unit_fact] B e g.
Proof.
  intros n l B e g U.
  exact (uniform_context_cut_head unit_fact [unit_fact]
           unit_fact_realizable n l B e g U).
Qed.

(** ** Отрицательный результат: голова, которой нет в программе

    Содержательная доказуемость тела программной формулы не даёт разреза. В первом
    порядке атомарный вывод требует замыкания контекста с подходящей
    головой; формула с новой головой порождает атомы, которых в базовом
    контексте нет. Поэтому предпосылка [clause_realizable_below] для такой
    формулы ложна, и разрез неприменим — это точная граница метода.

    Ниже: правило с тривиально доказуемым телом [GTrue] и новой головой с
    предикатом [0] и аргументом [Cst 0]; его обратная цепочка существует
    даже в пустом контексте, но голова в нём не выводима. *)

(** Замыкание правила с истинным телом и атомарной головой [0 (Cst 0)]. *)
Definition fresh_rule : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DImplies GTrue 0 (Cst 0);
     closure_env := closed_environment |}.

(** Тело тривиально доказуемо в любом контексте. *)
Lemma fresh_rule_body : forall n l (d : context),
    uniform n l d Empty_set closed_environment GTrue.
Proof. intros; apply U_true. Qed.

(** Обратная цепочка программной формулы существует в любом контексте: раскрытая голова
    совпадает с целью, а тело выводится правилом [U_true]. *)
Lemma fresh_rule_backchain : forall n l (d : context),
    uniform_back n l d Empty_set closed_environment
      (DImplies GTrue 0 (Cst 0)) 0 (apply_bound_env closed_environment (Cst 0)).
Proof.
  intros n l d. eapply UB_rule.
  - reflexivity.
  - apply U_true.
Qed.

(** В контексте с этой программной формулой голова выводима. *)
Lemma fresh_head_uniform :
    uniform 1 0 [fresh_rule] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  eapply U_atom.
  - left; reflexivity.
  - apply fresh_rule_backchain.
Qed.

(** В пустом контексте — нет. *)
Lemma fresh_head_absent : forall n l,
    ~ uniform n l [] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  intros n l U. exact (uniform_atom_empty_context n l Empty_set
                         closed_environment 0 (Cst 0) U).
Qed.

(** Предпосылка разреза для этой программной формулы ложна: обратная цепочка в пустом
    контексте есть, а вывода головы в пустом контексте нет. *)
Lemma fresh_rule_not_realizable :
    ~ clause_realizable_below fresh_rule [].
Proof.
  intros Real.
  exact (fresh_head_absent 1 0
           (Real 1 0 [] Empty_set closed_environment 0 (Cst 0)
              (fresh_rule_backchain 1 0 []))).
Qed.

(** Покрывающая форма ложна по эквивалентности. *)
Corollary fresh_rule_not_covered :
    ~ clause_covered_below fresh_rule [].
Proof.
  intros Cov. apply fresh_rule_not_realizable.
  apply realizable_of_covered; exact Cov.
Qed.

(** Старая схема [atom_redundant] для этой программной формулы тоже ложна — именно
    потому, что требует избыточности и при пустом суффиксе. *)
Lemma fresh_rule_not_atom_redundant : ~ atom_redundant fresh_rule.
Proof.
  intros H.
  apply (fresh_head_absent 1 0).
  exact (H 1 0 [] [] Empty_set closed_environment 0 (Cst 0)
           fresh_head_uniform).
Qed.

(** Итоговая формулировка блокера: тело доказуемо, атом с формулой выводим,
    без формулы — нет. Значит, никакая предпосылка, говорящая только о
    доказуемости тела (или о выводимости атомов «при наличии [c]»), разрез
    не обосновывает. *)
Theorem fresh_rule_cut_fails :
  (forall n l (d : context), uniform n l d Empty_set closed_environment GTrue) /\
  uniform 1 0 [fresh_rule] Empty_set closed_environment (GAtom 0 (Cst 0)) /\
  ~ uniform 1 0 [] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  split; [exact fresh_rule_body|split].
  - exact fresh_head_uniform.
  - apply fresh_head_absent.
Qed.


(** Всеобщая реализуемость даже при непустом контексте ложна: закон с
    предикатом [1] не выводит голову производной формулы с предикатом [0].
    Следовательно, для настоящего rule-шага необходима связь конкретной
    производной формулы с законом, а не произвольный выбор двух замыканий. *)
Theorem arbitrary_derived_realizable_false :
  ~ (forall (law derived : closure) (C : context),
       clause_realizable_below derived (law :: C)).
Proof.
  assert (Pred : forall n l d B (e : environment B) (g : clause B) p t,
      uniform_back n l d B e g p t ->
      match g with
      | DImplies _ q _ => p = q
      | _ => True
      end).
  { intros n l d B e g p t U. destruct U; simpl; auto. }
  intros H.
  set (law := {| closure_binders := Empty_set;
                 closure_clause := DImplies GTrue 1 (Cst 0);
                 closure_env := closed_environment |}).
  pose proof (H law fresh_rule []) as Real.
  pose proof (Real 1 0 [] Empty_set closed_environment 0 (Cst 0)
    (fresh_rule_backchain 1 0 [law])) as U.
  apply uniform_atom_inv in U.
  destruct U as [c [I Bk]].
  simpl in I. destruct I as [E|[]]. subst c.
  unfold law in Bk. cbn in Bk.
  pose proof (Pred 1 0 [law] Empty_set closed_environment
    (DImplies GTrue 1 (Cst 0)) 0
    (apply_bound_env closed_environment (Cst 0)) Bk) as Contra.
  discriminate Contra.
Qed.
