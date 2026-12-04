From Stdlib Require Import List.
Import ListNotations.
Require Import Pure.Uniform.PureUniformLemmaReuse.

(** ** Предпосылка: переводимость программной формулы в голову

    [clause_realizable_below c d0] — «содержательная» форма: любая
    обратная цепочка [c] в сокращённом контексте переводится в вывод
    атомарной цели с тем же раскрытым аргументом в том же контексте. *)

Definition clause_realizable_below (c : closure) (d0 : context) : Prop :=
  forall n l (d1 : context) B (e : environment B) p (t : term B),
    uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
      (closure_clause c) p (apply_bound_env e t) ->
    uniform n l (d1 ++ d0) B e (GAtom p t).

(** Эквивалентная «покрывающая» форма: тот же backchain-вывод можно
    приписать уже существующему замыканию контекста. Она удобна для
    обоснования предпосылки по частям: достаточно предъявить замыкание
    [d1 ++ d0], которое даёт ту же голову; в частных случаях его можно
    предъявить уже в [d0]. *)
Definition clause_covered_below (c : closure) (d0 : context) : Prop :=
  forall n l (d1 : context) p (u : runtime_term),
    uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
      (closure_clause c) p u ->
    exists c', In c' (d1 ++ d0) /\
      uniform_back n l (d1 ++ d0) (closure_binders c') (closure_env c')
        (closure_clause c') p u.

(** Покрытие даёт переводимость: обратная цепочка контекстного замыкания
    непосредственно обслуживает атомарное правило. *)
Lemma realizable_of_covered : forall (c : closure) (d0 : context),
    clause_covered_below c d0 -> clause_realizable_below c d0.
Proof.
  intros c d0 Cov n l d1 B e p t Bk.
  destruct (Cov n l d1 p (apply_bound_env e t) Bk) as [c' [I Bk']].
  eapply U_atom with (c := c').
  - exact I.
  - exact Bk'.
Qed.

(** Обратно, переводимость даёт покрытие: вывод головы — это всегда
    атомарный вывод, а он указывает конкретное замыкание контекста.
    Любой целевой терм [u] представляется как раскрытие вложенного терма
    [lift_runtime u], поэтому к переводимости применима любая цель. *)
Lemma covered_of_realizable : forall (c : closure) (d0 : context),
    clause_realizable_below c d0 -> clause_covered_below c d0.
Proof.
  intros c d0 Real n l d1 p u Bk.
  assert (Atom : uniform n l (d1 ++ d0) (closure_binders c)
                   (closure_env c)
                   (GAtom p (@lift_runtime (closure_binders c) u))).
  { apply (Real n l d1 (closure_binders c) (closure_env c) p
             (@lift_runtime (closure_binders c) u)).
    rewrite apply_bound_env_lift_runtime. exact Bk. }
  apply uniform_atom_inv in Atom.
  destruct Atom as [c' [I Bk']].
  exists c'; split; [exact I|].
  rewrite apply_bound_env_lift_runtime in Bk'. exact Bk'.
Qed.

(** Эквивалентность двух форм предпосылки. *)
Theorem clause_realizable_iff_covered : forall (c : closure) (d0 : context),
    clause_realizable_below c d0 <-> clause_covered_below c d0.
Proof.
  intros. split.
  - apply covered_of_realizable.
  - apply realizable_of_covered.
Qed.

(** ** Двойная индукция по высоте: разрез прямого вывода и перенос
    обратной цепочки

    Формулировка повторяет форму схемы индукции [bounded_uniform_mutind]:
    посылка — ограниченный вывод той же секвенции, затем параметры
    разложения [d1] и уравнение [d = d1 ++ c :: d0]. *)

Lemma uniform_context_cut_below_bounded :
  forall (c : closure) (d0 : context),
    clause_realizable_below c d0 ->
    (forall h n l (d : context) B (e : environment B) g,
       bounded_uniform h n l d B e g ->
       forall d1, d = d1 ++ c :: d0 -> uniform n l (d1 ++ d0) B e g) /\
    (forall h n l (d : context) B (e : environment B) (cl : clause B) p t,
       bounded_uniform_back h n l d B e cl p t ->
       forall d1, d = d1 ++ c :: d0 -> uniform_back n l (d1 ++ d0) B e cl p t).
Proof.
  intros c d0 Real.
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
    + apply context_wf_of_keep with (d1 := d1) (c := c) (d2 := d0).
      match goal with E : d = d1 ++ c :: d0 |- _ => rewrite <- E end.
      assumption.
    + assumption.
    + assumption.
    + eapply H; eauto.
  - apply U_implies.
    eapply H with (d1 := {| closure_binders := B; closure_clause := c0;
                            closure_env := e |} :: d1).
    match goal with E : d = d1 ++ c :: d0 |- _ => rewrite E end.
    reflexivity.
  - match goal with
    | I : In c0 d, E : d = d1 ++ c :: d0 |- _ =>
        rewrite E in I; apply in_append_cons_remove in I
    end.
    match goal with
    | I : c0 = c \/ In c0 (d1 ++ d0) |- _ => destruct I as [Ec|InB]
    end.
    + (* выбранное замыкание — сам [c]: переводим backchain в базовый
         контекст и применяем предпосылку *)
      subst c0.
      apply (Real n l d1 B e p t).
      eapply H.
      match goal with E : d = d1 ++ c :: d0 |- _ => exact E end.
    + (* выбранное замыкание — элемент базового контекста: переносим
         backchain и повторяем атомарное правило *)
      eapply U_atom with (c := c0).
      * exact InB.
      * eapply H.
        match goal with E : d = d1 ++ c :: d0 |- _ => exact E end.
  - apply UB_fact. assumption.
  - apply UB_rule.
    + assumption.
    + eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall. + exact p0. + eapply H; eauto.
Qed.

(** ** Неограниченная форма разреза

    Ограниченный вариант переносится на произвольные выводы через уже
    доказанное существование числовой верхней границы высоты. *)

Theorem uniform_context_cut_below :
  forall (c : closure) (d0 : context),
    clause_realizable_below c d0 ->
    forall n l (d1 : context) B (e : environment B) g,
      uniform n l (d1 ++ c :: d0) B e g -> uniform n l (d1 ++ d0) B e g.
Proof.
  intros c d0 Real n l d1 B e g U.
  destruct (proj1 uniform_has_bounded_height n l (d1 ++ c :: d0) B e g U)
    as [h H].
  exact (proj1 (uniform_context_cut_below_bounded c d0 Real) h n l
           (d1 ++ c :: d0) B e g H d1 eq_refl).
Qed.

(** Обратная цепочка переносится в укороченный контекст без дополнительных
    условий на её собственную программную формулу. Предпосылка
    [clause_realizable_below c d0] при этом по-прежнему необходима в типе:
    она используется совместной индукцией для выводов тел правил. *)
Corollary uniform_back_cut_below :
  forall (c : closure) (d0 : context),
    clause_realizable_below c d0 ->
    forall n l (d1 : context) B (e : environment B) (cl : clause B) p t,
      uniform_back n l (d1 ++ c :: d0) B e cl p t ->
      uniform_back n l (d1 ++ d0) B e cl p t.
Proof.
  intros c d0 Real n l d1 B e cl p t U.
  destruct (proj2 uniform_has_bounded_height n l (d1 ++ c :: d0) B e cl p t U)
    as [h H].
  exact (proj2 (uniform_context_cut_below_bounded c d0 Real) h n l
           (d1 ++ c :: d0) B e cl p t H d1 eq_refl).
Qed.

(** Атомарный уровень: сечение для атомов в локализованной форме (суффикс
    [d0] фиксирован). Именно эта форма и была бы нужна, если бы разрез
    формулировался «по-старому». *)
Corollary uniform_atom_cut_below :
  forall (c : closure) (d0 : context),
    clause_realizable_below c d0 ->
    forall n l (d1 : context) B (e : environment B) p (t : term B),
      uniform n l (d1 ++ c :: d0) B e (GAtom p t) ->
      uniform n l (d1 ++ d0) B e (GAtom p t).
Proof.
  intros c d0 Real n l d1 B e p t U.
  exact (uniform_context_cut_below c d0 Real n l d1 B e (GAtom p t) U).
Qed.

(** ** Положительный пример: замыкание, уже присутствующее в программе

    Самая простая содержательная реализация предпосылки. Если [c] входит в
    базовый контекст [d0], то в любом расширении [d1 ++ d0] его обратная
    цепочка обслуживается этой же копией. Никаких дополнительных условий не
    нужно. *)

Lemma realizable_below_of_member : forall (c : closure) (d0 : context),
    In c d0 -> clause_realizable_below c d0.
Proof.
  intros c d0 InC n l d1 B e p t Bk.
  eapply U_atom with (c := c).
  - apply in_or_app. right; exact InC.
  - exact Bk.
Qed.

(** Следствие: обобщённая контракция. Дубликат замыкания можно удалить из
    любой позиции [d1 ++ c :: d0], если то же замыкание есть в [d0].
    [uniform_context_contract] формулирует удаление головного дубликата и
    допускает оставшуюся копию в произвольном месте хвоста. *)
Corollary uniform_context_cut_member :
  forall (c : closure) (d0 : context) n l (d1 : context) B
    (e : environment B) g,
    In c d0 ->
    uniform n l (d1 ++ c :: d0) B e g -> uniform n l (d1 ++ d0) B e g.
Proof.
  intros c d0 n l d1 B e g InC U.
  exact (uniform_context_cut_below c d0
           (realizable_below_of_member c d0 InC) n l d1 B e g U).
Qed.

(** ** Проверка устойчивости и состава предположений

    Ниже — формальная проверка двух вещей, важных для практического
    применения: (1) предпосылка устойчива по префиксу, то есть при
    добавлении локальных гипотез сверху она сохраняется автоматически;
    (2) в доказательстве разреза не появляется никаких дополнительных
    предположений о корректности, уровнях или областях видимости.

    (1) Устойчивость по префиксу. Если [c] реализуема ниже [d0], то она
    реализуема и ниже любого расширения [d1 ++ d0]: контексты, появляющиеся
    в определении, суть [d2 ++ (d1 ++ d0)] = [(d2 ++ d1) ++ d0], то есть
    снова контексты вида «префикс ++ d0». *)

Lemma realizable_below_prefix : forall (c : closure) (d0 d1 : context),
    clause_realizable_below c d0 -> clause_realizable_below c (d1 ++ d0).
Proof.
  intros c d0 d1 Real n l d2 B e p t Bk.
  rewrite app_assoc.
  apply (Real n l (d2 ++ d1) B e p t).
  rewrite <- app_assoc. exact Bk.
Qed.

(** (2) Состав предположений. Единственная содержательная предпосылка
    теоремы разреза — [clause_realizable_below c d0]. В частности:

    - не предполагается [atom_redundant] и вообще никакое утверждение о
      выводах в контексте с [c];
    - не предполагается корректность [closure_wf]/[context_wf] ни для [c],
      ни для [d0] (атомарный вывод таких проверок не содержит);
    - не предполагается ничего о свежести, границах и уровнях сверх уже
      входящих в сами секвенции: посылка и заключение предпосылки имеют
      одни и те же [n] и [l];
    - не предполагается инстанцирование eigen-переменных и модель Крипке.

    Сама теорема [uniform_context_cut_below] даёт сечение при *тех же*
    границах, без обращения к корректности. Замыкание [c] может содержать
    переменные вне границ: разрез — свойство выводимости, а не корректности
    формул. *)

(** Подстановка факта: равенства раскрытых голов достаточно. Формулы
    задаются синтаксически своими полями, поэтому никаких уравнений формы
    формулы не нужно, а достаточно совпадения раскрытых голов. *)
Lemma realizable_below_of_fact_subsumption :
  forall (C C' : Type) (q : nat) (h : term C) (h' : term C')
    (env : environment C) (env' : environment C') (d0 : context),
    In {| closure_binders := C'; closure_clause := DAtom q h';
         closure_env := env' |} d0 ->
    apply_bound_env env' h' = apply_bound_env env h ->
    clause_realizable_below
      {| closure_binders := C; closure_clause := DAtom q h;
         closure_env := env |} d0.
Proof.
  intros C C' q h h' env env' d0 InC' HeadEq n l d1 B e p t Bk.
  pose proof (uniform_back_fact_pred n l (d1 ++ d0) C env q h p
                (apply_bound_env e t) Bk) as Peq.
  subst p.
  pose proof (uniform_back_fact_head n l (d1 ++ d0) C env q h q
                (apply_bound_env e t) Bk) as Eq.
  eapply U_atom with
    (c := {| closure_binders := C'; closure_clause := DAtom q h';
             closure_env := env' |}).
  - apply in_or_app; right; exact InC'.
  - apply UB_fact.
    change (apply_bound_env env' h' = apply_bound_env e t).
    rewrite HeadEq. exact Eq.
Qed.

(** Следствие: формулу-факт можно удалить, если её голову обслуживает другой
    факт программы. *)
Corollary uniform_context_cut_fact :
  forall (C C' : Type) (q : nat) (h : term C) (h' : term C')
    (env : environment C) (env' : environment C') (d0 : context)
    n l (d1 : context) B (e : environment B) g,
    In {| closure_binders := C'; closure_clause := DAtom q h';
         closure_env := env' |} d0 ->
    apply_bound_env env' h' = apply_bound_env env h ->
    uniform n l
      (d1 ++ {| closure_binders := C; closure_clause := DAtom q h;
               closure_env := env |} :: d0) B e g ->
    uniform n l (d1 ++ d0) B e g.
Proof.
  intros C C' q h h' env env' d0 n l d1 B e g InC' HeadEq U.
  exact (uniform_context_cut_below
           {| closure_binders := C; closure_clause := DAtom q h;
              closure_env := env |} d0
           (realizable_below_of_fact_subsumption C C' q h h' env env' d0
              InC' HeadEq)
           n l d1 B e g U).
Qed.

(** Практическая форма: замыкание стоит в голове контекста. *)
Corollary uniform_context_cut_head :
  forall (c : closure) (d0 : context),
    clause_realizable_below c d0 ->
    forall n l B (e : environment B) g,
      uniform n l (c :: d0) B e g -> uniform n l d0 B e g.
Proof.
  intros c d0 Real n l B e g U.
  exact (uniform_context_cut_below c d0 Real n l [] B e g U).
Qed.

(** Перенос продолжения на закон: сначала корректный закон добавляется
    ослаблением под производное замыкание, затем это замыкание устраняется
    разрезом. Реализуемость требуется именно для конкретной пары замыканий;
    её доказательство из подготовки правила и ответа запроса сюда не входит. *)
Lemma uniform_context_replace_realizable :
  forall n l (derived law : closure) (C : context) B
    (e : environment B) g,
    closure_wf n l law ->
    clause_realizable_below derived (law :: C) ->
    uniform n l (derived :: C) B e g ->
    uniform n l (law :: C) B e g.
Proof.
  intros n l derived law C B e g W Real U.
  apply (uniform_context_cut_head derived (law :: C) Real n l B e g).
  eapply (proj1 uniform_context_weaken_mutual); [exact U|].
  apply context_weaken_cons, context_weaken_head; exact W.
Qed.
