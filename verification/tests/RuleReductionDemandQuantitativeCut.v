From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformBoundedCut.

(** * Количественный разрез по одной программной формуле *)

(** ** Вводное наблюдение о всеобщей цели *)

(** Зависимое наблюдение последнего правила всеобщей цели извлекает
    корректность контекста без инъективности зависимых пар. *)
Lemma quant_forall_requires_context_wf :
  forall n l ctx B (env : environment B) (g : PureFormulas.goal B),
  uniform n l ctx B env g ->
  match g in PureFormulas.goal C return environment C -> Prop with
  | PureFormulas.GForall _ => fun _ => PureFormulas.context_wf n l ctx
  | _ => fun _ => True
  end env.
Proof. intros n l ctx B env g U. destruct U; simpl; auto. Qed.

(** ** Разрез при атомарном обслуживании

    Разрез удаляет выбранное вхождение замыкания из чистого контекста.
    Для этого предполагается атомарное обслуживание: обратную цепочку по
    удаляемой программной формуле в сокращённом контексте можно заменить
    выводом атома с ограниченной добавкой к высоте.

    Обслуживание требуется для любых бо́льших границ идентификаторов и
    уровней и любого лексического префикса. Эта общность необходима при
    переходах под квантор и локальную импликацию. Условие само по себе не
    является ни Rule-сертификатом, ни утверждением о продуктивности поиска. *)

(** Атомарное обслуживание конкретного замыкания в контексте без него.
    Если обратная цепочка имеет высоту [h], заменяющий атомарный вывод
    имеет высоту не более [h + cost]. Эта предпосылка ничего не утверждает
    об ответах поиска и не вытекает автоматически из неограниченного
    атомарного переноса. *)
Definition quantitative_atomic_realizer (derived : closure) (base : context)
    (old level cost : nat) : Prop :=
  forall h n l, old <= n -> level <= l ->
  forall prefix B (env : environment B) p (t : term B),
  bounded_uniform_back h n l (prefix ++ base)
    (closure_binders derived) (closure_env derived) (closure_clause derived)
    p (apply_bound_env env t) ->
  bounded_uniform (h + cost) n l (prefix ++ base) B env (GAtom p t).

(** Удаление выбранного вхождения при количественном атомарном обслуживании.
    На каждом атомарном переходе стоимость увеличивается не более чем на
    [cost], а длина любого пути исходного вывода ограничена [h]. Поэтому
    общая высота ограничена [h * S cost], независимо от количества ветвей
    и повторных выборов в разных ветвях. Для взаимного обратного вывода
    сохраняется та же оценка.

    Доказательство не выбирает программные формулы по равенству, не требует
    экстенсиональности окружений и не предполагает, что обслуживание всегда
    использует меньший вывод. *)
Theorem quantitative_cut_above_mutual :
  forall derived base old level cost,
  quantitative_atomic_realizer derived base old level cost ->
  (forall h n l ctx B (env : environment B) g,
    bounded_uniform h n l ctx B env g ->
    old <= n -> level <= l ->
    forall prefix, ctx = prefix ++ derived :: base ->
    bounded_uniform (h * S cost) n l (prefix ++ base) B env g) /\
  (forall h n l ctx B (env : environment B) d p t,
    bounded_uniform_back h n l ctx B env d p t ->
    old <= n -> level <= l ->
    forall prefix, ctx = prefix ++ derived :: base ->
    bounded_uniform_back (h * S cost) n l (prefix ++ base) B env d p t).
Proof.
  intros derived base old level cost Real.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_and; [eapply H|eapply H0]; eauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_or_l. eapply H; eauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_or_r. eapply H; eauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + eapply BU_exists; [exact p|]. eapply H; eauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_forall.
      * apply context_wf_of_keep with (d1 := prefix) (c := derived) (d2 := base).
        match goal with E : d = prefix ++ derived :: base |- _ =>
          rewrite <- E
        end. assumption.
      * assumption.
      * assumption.
      * eapply H; eauto; lia.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_implies.
      eapply H with
        (prefix := {| closure_binders := B; closure_clause := c;
                      closure_env := e |} :: prefix); eauto.
      match goal with E : d = prefix ++ derived :: base |- _ =>
        now rewrite E
      end.
    + nia.
  - match goal with
    | I : In c d, E : d = prefix ++ derived :: base |- _ =>
        rewrite E in I; apply in_append_cons_remove in I
    end.
    destruct i as [Eq|Member].
    + subst c.
      eapply (proj1 bounded_uniform_height_mono)
        with (h := h * S cost + cost).
      * eapply Real; eauto.
      * nia.
    + eapply (proj1 bounded_uniform_height_mono)
        with (h := S (h * S cost)).
      * eapply BU_atom with (c := c); [exact Member|].
        eapply H; eauto.
      * nia.
  - now constructor.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_rule; [assumption|]. eapply H; eauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_and_l. eapply H; eauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_and_r. eapply H; eauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + eapply BUB_forall; [exact p0|]. eapply H; eauto.
    + nia.
Qed.

(** Замена производной конкретным законом. Закон уже добавлен в исходный
    чистый контекст внутри той же лексической области: при корректном законе
    это можно сделать сохраняющим высоту ослаблением. Атомарный перенос
    проверяется только в
    контекстах, где закон уже находится под исходным префиксом.

    Полученная оценка не гарантирует уменьшения относительно исходного
    предка [GRule] и не предоставляет фактический ответ запроса. Для
    произвольной [derive_ctx] ещё необходимо построить количественный
    атомарный перенос с учётом полного matcher, свежести и одной совместимой
    подстановки, а не использовать неограниченную теорему soundness как
    неявное доказательство такой оценки. *)
Theorem quantitative_reverse_replace :
  forall h n l derived law base B (env : environment B) g cost,
  quantitative_atomic_realizer derived (law :: base) n l cost ->
  bounded_uniform h n l (derived :: law :: base) B env g ->
  bounded_uniform (h * S cost) n l (law :: base) B env g.
Proof.
  intros h n l derived law base B env g cost Real Expanded.
  exact ((proj1 (quantitative_cut_above_mutual derived (law :: base)
    n l cost Real)) h n l (derived :: law :: base) B env g Expanded
      (le_n n) (le_n l) [] eq_refl).
Qed.

(** ** Количественный разрез для корректных секвенций

    Неограниченный по корректности интерфейс выше слишком силён для
    всеобщих запросов: некорректный префикс может заблокировать [U_forall].
    Следующий интерфейс проверяет корректность именно полного сокращённого
    контекста и при этом остаётся ограниченным по высоте и универсальным по
    большим границам, уровням и лексическим префиксам. *)

(** Количественное атомарное обслуживание в корректном контексте.
    Входная обратная цепочка уже использует тот же сокращённый контекст;
    требование не подразумевает конечного ответа Rule-поиска. *)
Definition quantitative_atomic_realizer_wf (derived : closure)
    (base : context) (old level cost : nat) : Prop :=
  forall h n l, old <= n -> level <= l ->
  forall prefix B (env : environment B) p (t : term B),
  context_wf n l (prefix ++ base) ->
  bounded_uniform_back h n l (prefix ++ base)
    (closure_binders derived) (closure_env derived)
    (closure_clause derived) p (apply_bound_env env t) ->
  bounded_uniform (h + cost) n l (prefix ++ base) B env (GAtom p t).

(** Взаимный количественный разрез даёт границу [h * S cost] для прямого
    и обратного вывода. Помимо обслуживания он требует корректности исходной
    секвенции: контекста, окружения и соответственно цели или программной
    формулы. Корректность переносится по узлам индукции.

    Локальная гипотеза [GImplies] добавляется в начало префикса;
    [GForall] повышает обе границы и расширяет окружение допустимой
    eigen-переменной; [DForall] использует допустимость свидетеля.
    В атомарном случае сокращённый контекст корректен после удаления
    выбранного вхождения производной. *)
Theorem quantitative_cut_wf_mutual :
  forall derived base old level cost,
  quantitative_atomic_realizer_wf derived base old level cost ->
  (forall h n l ctx B (env : environment B) g,
    bounded_uniform h n l ctx B env g ->
    old <= n -> level <= l ->
    context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
    forall prefix, ctx = prefix ++ derived :: base ->
    bounded_uniform (h * S cost) n l (prefix ++ base) B env g) /\
  (forall h n l ctx B (env : environment B) d p t,
    bounded_uniform_back h n l ctx B env d p t ->
    old <= n -> level <= l ->
    context_wf n l ctx -> environment_wf n l env -> clause_wf n l d ->
    forall prefix, ctx = prefix ++ derived :: base ->
    bounded_uniform_back (h * S cost) n l (prefix ++ base) B env d p t).
Proof.
  intros derived base old level cost Real.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_or_l. eapply H; eauto; simpl in *; tauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_or_r. eapply H; eauto; simpl in *; tauto.
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + eapply BU_exists; [exact p|]. eapply H; eauto.
      intros [x|]; simpl; [apply H3|exact p].
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_forall.
      * apply context_wf_of_keep with (d1 := prefix) (c := derived) (d2 := base).
        rewrite <- H5. assumption.
      * assumption.
      * assumption.
      * eapply H; eauto; try lia.
        -- eapply (context_wf_mono d n (S n) l (S l)); eauto; lia.
        -- intros [x|]; simpl.
           ++ exact (runtime_wf_mono (e x) n (S n) l (S l)
                (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H3 x)).
           ++ unfold runtime_term_wf, ids_below. simpl.
              split; [intros i [<-|[]]; lia|lia].
        -- simpl in *.
           exact ((proj1 formulas_wf_mono) _ g n (S n) l (S l)
             (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) H4).
    + nia.
  - eapply (proj1 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BU_implies.
      eapply H with (prefix :=
        {| closure_binders := B; closure_clause := c; closure_env := e |} ::
          prefix); eauto.
      * constructor; [split; [exact H3|simpl in H4; tauto]|exact H2].
      * simpl in H4. tauto.
      * now rewrite H5.
    + nia.
  - match goal with
    | I : In c d, E : d = prefix ++ derived :: base |- _ =>
        rewrite E in I; apply in_append_cons_remove in I
    end.
    assert (CW : context_wf n l (prefix ++ base)).
    { apply context_wf_of_keep with (c := derived). rewrite <- H5. exact H2. }
    assert (WC : closure_wf n l c).
    { apply Forall_forall with (x := c) in H2; [exact H2|].
      rewrite H5. apply in_or_app.
      destruct i as [->|InRest]; [right; left; reflexivity|].
      apply in_app_or in InRest as [InPrefix|InBase].
      - now left.
      - right. now right. }
    destruct i as [Eq|Member].
    + subst c.
      eapply (proj1 bounded_uniform_height_mono)
        with (h := h * S cost + cost).
      * eapply Real; eauto. eapply H; eauto; apply WC.
      * nia.
    + eapply (proj1 bounded_uniform_height_mono)
        with (h := S (h * S cost)).
      * eapply BU_atom with (c := c); [exact Member|].
        eapply H; eauto; apply WC.
      * nia.
  - now constructor.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_rule; [assumption|]. eapply H; eauto. simpl in H4. tauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_and_l. eapply H; eauto. simpl in H4. tauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + apply BUB_and_r. eapply H; eauto. simpl in H4. tauto.
    + nia.
  - eapply (proj2 bounded_uniform_height_mono)
      with (h := S (h * S cost)).
    + eapply BUB_forall; [exact p0|]. eapply H; eauto.
      intros [x|]; simpl; [apply H3|exact p0].
    + nia.
Qed.

(** Частный интерфейс обратного переноса под уже добавленный закон. Вывод
    содержит полную корректную секвенцию; закон не постулируется частью
    операционного контекста. Обобщение ещё требует доказать атомарное
    обслуживание для фактической производной и выбранного ответа. *)
Corollary quantitative_reverse_replace_wf :
  forall h n l derived law base B (env : environment B) g cost,
  quantitative_atomic_realizer_wf derived (law :: base) n l cost ->
  bounded_uniform h n l (derived :: law :: base) B env g ->
  context_wf n l (derived :: law :: base) ->
  environment_wf n l env -> goal_wf n l g ->
  bounded_uniform (h * S cost) n l (law :: base) B env g.
Proof.
  intros h n l derived law base B env g cost Real U CW EW GW.
  exact ((proj1 (quantitative_cut_wf_mutual derived (law :: base)
    n l cost Real)) h n l (derived :: law :: base) B env g U
      (le_n n) (le_n l) CW EW GW [] eq_refl).
Qed.
