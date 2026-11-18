From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformCut.

(** * Возобновляемый разрез контекста из содержательной предпосылки

    В [Pure.Uniform.PureUniformCut] сечение контекста доказано из схемы
    [atom_redundant], которая непосредственно постулирует удаление замыкания
    [c] для атомарных целей во всех расширениях контекста. Это схема, а не
    содержательный принцип переиспользования: предпосылка уже содержит
    искомый результат для атомов, и вдобавок она кванторно всеобща по
    суффиксу контекста.

    Здесь строится более слабая и содержательная предпосылка и из неё
    выводится сечение как теорема.

    **Постановка.** Пусть [d0] — исходная программа (базовый контекст),
    [c] — добавляемое замыкание программной формулы. Локальные гипотезы, вводимые правилом
    [U_implies], стоят в контексте выше [d0], поэтому любой контекст, в
    котором реально встречается [c], имеет вид [d1 ++ c :: d0] с
    произвольным префиксом [d1]. Именно такую форму и нужно рассматривать:
    фиксированный суффикс [d0] и произвольный префикс [d1].

    **Предпосылка [clause_realizable_below c d0].** Для любого префикса
    [d1] и любых границ/уровня/окружения: если формула замыкания [c] обратно
    выводится (backchain) в контексте [d1 ++ d0], то атомарная цель с тем же
    раскрытым аргументом выводима в том же самом контексте [d1 ++ d0],
    из которого удалено указанное вхождение [c]. Другие копии [c] могут
    оставаться в префиксе или в базовом контексте.

    Три ключевых свойства этой предпосылки:

    - в посылке стоит [uniform_back] в сокращённом контексте [d1 ++ d0];
      вывод атома в контексте с удаляемым вхождением не предполагается;
    - устойчивость к расширению: она кванторно всеобща по префиксу [d1],
      поэтому автоматически верна во всех расширениях сверху, которые и
      порождает [U_implies];
    - уважение границ и уровней: посылка и заключение имеют одни и те же
      [n] и [l]; никакого повышения или понижения уровня не требуется, и
      проверки корректности не нужны, поскольку атомарный вывод их не
      содержит.

    **Инвариант индукции.** Доказывается двойное утверждение по высоте
    ограниченного вывода:

    - (F) прямой вывод в [d1 ++ c :: d0] режется до вывода в [d1 ++ d0];
    - (B) backchain-вывод в [d1 ++ c :: d0] переносится в [d1 ++ d0] с
      сохранением программной формулы, окружения и целевого терма.

    В случае обратной цепочки дополнительные условия на её собственную
    программную формулу не нужны: обращения к контексту через тела правил
    обрабатываются пунктом (F). Но совместная индукция и следствие (B)
    по-прежнему используют [clause_realizable_below c d0] в атомарном
    случае (F), когда выбранным замыканием оказывается сам [c].

    **Граница применимости.** Предпосылка не выводится из одной только
    доказуемости тела программной формулы: в первом порядке атомарный вывод
    требует замыкания контекста с подходящей головой, поэтому формула с *новой*
    головой не устраняется никаким разрезом (см. [tests.PureUniformReuseExamples.fresh_rule_cut_fails] и
    [tests.PureUniformReuseExamples.fresh_rule_not_realizable]). Содержательный вывод: обоснование
    переиспользования производной формулы конструкции [rule] обязано
    опираться на механизм самой конструкции, а не на общий разрез чистого
    фрагмента. Для фактического шага используется более точный интерфейс
    [PureUniformBoundedCut.uniform_replace_wf] и доказательство
    [RuleDerivedUniform.concrete_forward_uniform_complete].

    **Уточнение о понижении границы и уровня.** Контрпример
    [uniform_level_lowering_fails] из [tests.PureUniformStructuralExamples] показывает
    невозможность общего прямого забывания обоих индексов: вывод при
    [S n, S l] не всегда переносится к [n, l]. Он **не** опровергает
    допустимость
    правильно сформулированного инстанцирования eigen-переменной, при
    котором замена производится одновременно в формуле и в окружении при
    сохранении уровня [S l]. Это отдельное утверждение здесь не
    доказывается и не предполагается. *)

(** ** Предпосылка: переводимость программной формулы в голову

    [clause_realizable_below c d0] — «содержательная» форма: любая
    обратная цепочка [c] в сокращённом контексте переводится в вывод
    атомарной цели с тем же раскрытым аргументом в том же контексте. *)

Definition clause_realizable_below (c : closure) (d0 : context) : Prop :=
  forall n l (d1 : context) B (e : environment B) p (t : term B),
    uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
      (closure_clause c) p (instantiate e t) ->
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
  destruct (Cov n l d1 p (instantiate e t) Bk) as [c' [I Bk']].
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
    rewrite instantiate_lift_runtime. exact Bk. }
  apply uniform_atom_inv in Atom.
  destruct Atom as [c' [I Bk']].
  exists c'; split; [exact I|].
  rewrite instantiate_lift_runtime in Bk'. exact Bk'.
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

(** ** Что даёт старая схема и почему её нужно локализовать

    [atom_redundant] из [Pure.Uniform.PureUniformCut] требует удаления [c] для атомов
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

(** Почему локализация существенна: атомарный вывод всегда указывает
    замыкание контекста. Поэтому в пустом контексте атомов не бывает, и
    старая схема, требующая избыточности и при пустом суффиксе, применима
    только к программным формулам, не порождающим атомов в пустом контексте. *)

Lemma uniform_atom_requires_member :
  forall n l (d : context) B (e : environment B) p (t : term B),
    uniform n l d B e (GAtom p t) -> exists c, In c d.
Proof.
  intros n l d B e p t U.
  apply uniform_atom_inv in U.
  destruct U as [c [I _]]. eauto.
Qed.

(** Следствие: в пустом контексте атомарная цель не выводима ни при каких
    границах, уровне и окружении. *)
Corollary uniform_atom_empty_context :
  forall n l B (e : environment B) p (t : term B),
    ~ uniform n l [] B e (GAtom p t).
Proof.
  intros n l B e p t U.
  destruct (uniform_atom_requires_member n l [] B e p t U) as [c I].
  destruct I.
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

(** ** Положительный пример: подстановка факта с той же головой

    Более содержательный, чем чистое членство, случай: в базовом контексте
    есть другой факт, чья раскрытая голова совпадает с раскрытой головой
    удаляемой программной формулы. Тогда любой её backchain-вывод
    обслуживается этим фактом.

    Наблюдение о форме обратной цепочки факта: единственное правило для
    [DAtom] — [UB_fact], поэтому обратная цепочка сводится к равенству
    раскрытой головы и целевого терма. Формулировка через зависимое
    сопоставление, чтобы не порождать равенств типов. *)

Lemma uniform_back_fact_observation : forall n l d B (e : environment B)
    (g : clause B) p t,
    uniform_back n l d B e g p t ->
    match g in clause C return environment C -> Prop with
    | DAtom q h => fun e0 => instantiate e0 h = t
    | _ => fun _ => True
    end e.
Proof. intros n l d B e g p t U. destruct U; simpl; auto. Qed.

(** Наблюдение о форме обратной цепочки факта: единственное правило для
    [DAtom] — [UB_fact], поэтому обратная цепочка сводится к равенству
    раскрытой головы и целевого терма. *)
Lemma uniform_back_fact_head : forall n l d B (e : environment B)
    q (h : term B) p t,
    uniform_back n l d B e (DAtom q h) p t -> instantiate e h = t.
Proof.
  intros n l d B e q h p t U.
  exact (uniform_back_fact_observation n l d B e (DAtom q h) p t U).
Qed.

(** Предикат атома в обратной цепочке факта совпадает с предикатом головы:
    единственное правило для [DAtom] — [UB_fact]. Формула запоминается
    переменной, чтобы обойтись без зависимой инверсии по индексам. *)
Lemma uniform_back_fact_pred : forall n l d B (e : environment B)
    q (h : term B) p t,
    uniform_back n l d B e (DAtom q h) p t -> p = q.
Proof.
  intros n l d B e q h p t U.
  remember (DAtom q h) as cl eqn:E.
  destruct U; simpl in *; try discriminate.
  (* остаётся [UB_fact]: из равенства формул следует равенство предикатов *)
  injection E as Ep _.
  exact Ep.
Qed.

(** Подстановка факта: равенства раскрытых голов достаточно. Формулы
    задаются синтаксически своими полями, поэтому никаких уравнений формы
    формулы не нужно, а достаточно совпадения раскрытых голов. *)
Lemma realizable_below_of_fact_subsumption :
  forall (C C' : Type) (q : nat) (h : term C) (h' : term C')
    (env : environment C) (env' : environment C') (d0 : context),
    In {| closure_binders := C'; closure_clause := DAtom q h';
         closure_env := env' |} d0 ->
    instantiate env' h' = instantiate env h ->
    clause_realizable_below
      {| closure_binders := C; closure_clause := DAtom q h;
         closure_env := env |} d0.
Proof.
  intros C C' q h h' env env' d0 InC' HeadEq n l d1 B e p t Bk.
  pose proof (uniform_back_fact_pred n l (d1 ++ d0) C env q h p
                (instantiate e t) Bk) as Peq.
  subst p.
  pose proof (uniform_back_fact_head n l (d1 ++ d0) C env q h q
                (instantiate e t) Bk) as Eq.
  eapply U_atom with
    (c := {| closure_binders := C'; closure_clause := DAtom q h';
             closure_env := env' |}).
  - apply in_or_app; right; exact InC'.
  - apply UB_fact.
    change (instantiate env' h' = instantiate e t).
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
    instantiate env' h' = instantiate env h ->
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
