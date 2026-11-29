From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformStructural.

(** * Подстановка, специализация и контракция

    После ослабления контекста рассмотрим ещё два способа изменить
    секвенцию, сохранив выводимость. Допустимая подстановка заменяет свободные
    логические переменные во всей секвенции; специализация всеобщей
    программной формулы, напротив, подставляет свидетель в позицию одного
    связанного имени. Контракция удаляет вхождение замыкания, если в
    контексте остаётся его копия. Это частный случай удаления замыкания,
    не требующий отдельного обоснования атомарных шагов. Условное сечение
    без требования дубликата будет рассмотрено в [PureUniformBoundedCut]. *)

(** ** Допустимые подстановки

    Подстановка хранится как функция [variable -> runtime_term].
    [substitution_wf n l rho] проверяет каждый образ на общих границах
    секвенции: идентификаторы строго ниже [n], уровни не выше [l].
    Это не усиление [scoped_instance] из [Terms]: там уровень проверяется
    по самому ключу ([snd x] для [rho x]), а границы идентификаторов нет.
    Здесь общие границы нужны, чтобы сохранять допустимость свидетелей
    кванторов. При переходе под [U_forall] обе границы увеличиваются
    и допустимость сохраняется по монотонности; eigen-переменные
    подстановка не изменяет. *)

(** Все образы логических переменных имеют идентификаторы строго ниже [n]
    и уровни не выше [l]; это условие накладывается на каждый образ. *)
Definition substitution_wf (n l : nat) (rho : variable -> runtime_term)
    : Prop :=
  forall x, ids_below n (rho x) /\ scoped_term l (rho x).

(** Подстановка сохраняет ограниченность идентификаторов: переменные
    заменяются образами с идентификаторами ниже границы, собственные
    идентификаторы остальных конструкторов не меняются. *)
Lemma instance_ids_below : forall n l rho (t : runtime_term),
    ids_below n t -> substitution_wf n l rho -> ids_below n (instance rho t).
Proof.
  intros n l rho t. induction t as [x|x|x|c|a IHa b IHb];
    intros I W; simpl in *.
  - exact (proj1 (W x)).
  - exact I.
  - destruct x.
  - exact I.
  - apply ids_below_pair in I as [IA IB]. apply ids_below_pair.
    split; [apply IHa|apply IHb]; auto.
Qed.

(** Подстановка сохраняет ограниченность уровней. *)
Lemma instance_scoped_bounded : forall n l rho (t : runtime_term),
    scoped_term l t -> substitution_wf n l rho ->
    scoped_term l (instance rho t).
Proof.
  intros n l rho t. induction t as [x|x|x|c|a IHa b IHb];
    intros S W; simpl in *.
  - exact (proj2 (W x)).
  - exact S.
  - destruct x.
  - exact I.
  - destruct S as [SA SB]. split; [apply IHa|apply IHb]; auto.
Qed.

(** Допустимый runtime-терм остаётся допустимым после подстановки. *)
Lemma instance_proof_term : forall n l rho (t : runtime_term),
    proof_term n l t -> substitution_wf n l rho ->
    proof_term n l (instance rho t).
Proof.
  intros n l rho t [I S] W. split.
  - apply (instance_ids_below n l rho t); assumption.
  - apply (instance_scoped_bounded n l rho t); assumption.
Qed.

(** Терм формулы остаётся корректным после подстановки: логическая
    переменная заменяется вложенным образом, остальные конструкторы не
    меняются. *)
Lemma solution_term_formula_wf : forall n l rho B (t : term B),
    formula_term_wf n l t -> substitution_wf n l rho ->
    formula_term_wf n l (solution_term rho t).
Proof.
  intros n l rho B t. induction t as [x|[i j]|x|c|a IHa b IHb];
    intros W S; simpl in *.
  - apply (@lift_runtime_formula_wf n l B (rho x)).
    + exact (proj1 (S x)).
    + exact (proj2 (S x)).
  - exact W.
  - trivial.
  - trivial.
  - destruct W as [WA WB]. split; [apply IHa|apply IHb]; auto.
Qed.

(** Корректность целей и программных формул сохраняется подстановкой. *)
Lemma solution_formulas_wf :
  (forall B (g : goal B) n l rho,
      goal_wf n l g -> substitution_wf n l rho ->
      goal_wf n l (solution_goal rho g)) /\
  (forall B (cl : clause B) n l rho,
      clause_wf n l cl -> substitution_wf n l rho ->
      clause_wf n l (solution_clause rho cl)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using solution_term_formula_wf.
Qed.

(** Корректность окружения сохраняется подстановкой. *)
Lemma solution_environment_wf : forall n l rho B (e : environment B),
    environment_wf n l e -> substitution_wf n l rho ->
    environment_wf n l (solution_environment rho e).
Proof.
  intros n l rho B e E S x.
  unfold solution_environment.
  apply instance_proof_term; [apply E|exact S].
Qed.

(** Корректность замыкания сохраняется подстановкой: преобразуются и
    программная формула, и окружение. *)
Lemma solution_closure_wf : forall n l rho (c : closure),
    closure_wf n l c -> substitution_wf n l rho ->
    closure_wf n l (solution_closure rho c).
Proof.
  intros n l rho [B q e] [E C] S. simpl in *.
  split.
  - apply solution_environment_wf; assumption.
  - apply (proj2 solution_formulas_wf); assumption.
Qed.

(** Корректность контекста сохраняется подстановкой. *)
Lemma solution_context_wf : forall n l rho d,
    context_wf n l d -> substitution_wf n l rho ->
    context_wf n l (solution_context rho d).
Proof.
  intros n l rho d W S.
  unfold context_wf, solution_context.
  apply Forall_map. eapply Forall_impl; [|exact W].
  intros c C. apply solution_closure_wf; assumption.
Qed.

(** Подстановка и расширение окружения коммутируют поточечно: новое имя
    получает образ свидетеля, прежние значения подставляются независимо. *)
Lemma solution_environment_extend_pointwise : forall rho B
    (e : environment B) t x,
    solution_environment rho (extend_environment t e) x =
    extend_environment (instance rho t) (solution_environment rho e) x.
Proof.
  intros rho B e t [y|]; reflexivity.
Qed.

(** Допустимость подстановки монотонна по обеим границам. *)
Lemma substitution_wf_mono : forall n m l k rho,
    n <= m -> l <= k -> substitution_wf n l rho -> substitution_wf m k rho.
Proof.
  intros n m l k rho N L S x. destruct (S x) as [I J]. split.
  - eapply ids_below_mono; eauto.
  - eapply scoped_term_mono; eauto.
Qed.

(** ** Подстановка сохраняет равномерный вывод

    Главный результат раздела: если подстановка допустима в границах
    секвенции, то замена логических переменных переводит вывод в вывод
    преобразованной секвенции. Это и есть «открытое» всеобщее
    инстанцирование: свободные переменные вывода можно населять конкретными
    термами, и полученный вывод обслуживает соответствующую программную формулу.

    Взаимная формулировка нужна потому, что обратная цепочка хранит свой
    тип имён и окружение отдельно от секвенции, а тело правила возвращается
    к прямому выводу. *)

Theorem uniform_substitute_mutual :
  (forall n l d B (e : environment B) g,
     uniform n l d B e g ->
     forall rho, substitution_wf n l rho ->
       uniform n l (solution_context rho d) B (solution_environment rho e)
         (solution_goal rho g)) /\
  (forall n l d B (e : environment B) cl p t,
     uniform_back n l d B e cl p t ->
     forall rho, substitution_wf n l rho ->
       uniform_back n l (solution_context rho d) B
         (solution_environment rho e) (solution_clause rho cl) p
         (instance rho t)).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite instantiate_solution_term.
    rewrite instantiate_solution_term.
    rewrite e0. reflexivity.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists with (t := instance rho t).
    + apply instance_proof_term; assumption.
    + eapply uniform_env_pointwise.
      * eapply H; eauto.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply U_forall.
    + apply solution_context_wf; assumption.
    + apply solution_environment_wf; assumption.
    + apply (proj1 solution_formulas_wf); assumption.
    + eapply uniform_env_pointwise.
      * eapply H.
        apply (substitution_wf_mono n (S n) l (S l) rho);
          [lia|lia|assumption].
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply U_implies. eapply H; eauto.
  - eapply U_atom with (c := solution_closure rho c).
    + apply in_map; assumption.
    + rewrite instantiate_solution_term. eapply H; eauto.
  - apply UB_fact. rewrite instantiate_solution_term. rewrite e0.
    reflexivity.
  - apply UB_rule.
    + rewrite instantiate_solution_term. rewrite e0. reflexivity.
    + eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall with (witness := instance rho witness).
    + apply instance_proof_term; assumption.
    + eapply uniform_back_env_pointwise.
      * eapply H; eauto.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.

(** Прямое следствие: подстановка сохраняет прямой вывод. *)
Corollary uniform_substitute : forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    forall rho, substitution_wf n l rho ->
      uniform n l (solution_context rho d) B (solution_environment rho e)
        (solution_goal rho g).
Proof. exact (proj1 uniform_substitute_mutual). Qed.

(** Прямое следствие: подстановка сохраняет обратную цепочку; целевой
    runtime-терм заменяется своим образом. *)
Corollary uniform_back_substitute : forall n l d B (e : environment B)
    cl p t,
    uniform_back n l d B e cl p t ->
    forall rho, substitution_wf n l rho ->
      uniform_back n l (solution_context rho d) B
        (solution_environment rho e) (solution_clause rho cl) p
        (instance rho t).
Proof. exact (proj2 uniform_substitute_mutual). Qed.

(** Удаление замыкания из середины списка: элемент либо совпадает с удаляемым
    замыканием, либо остаётся в укороченном списке. *)
Lemma in_append_cons_remove : forall (d1 : context) (c : closure)
    (d2 : context) x,
    In x (d1 ++ c :: d2) -> x = c \/ In x (d1 ++ d2).
Proof.
  intros d1 c d2 x I. apply in_app_or in I. destruct I as [I|I].
  - right. apply in_or_app. left; exact I.
  - apply in_inv in I. destruct I as [E|I].
    + left; symmetry; exact E.
    + right. apply in_or_app. right; exact I.
Qed.

(** Укороченный список вкладывается в исходный: удаление замыкания не удаляет
    другие элементы. *)
Lemma in_append_cons_keep : forall (d1 : context) (c : closure)
    (d2 : context) x,
    In x (d1 ++ d2) -> In x (d1 ++ c :: d2).
Proof.
  intros d1 c d2 x I. apply in_app_or in I.
  apply in_or_app.
  destruct I as [I|I]; [left; exact I|right; apply in_cons; exact I].
Qed.

(** Корректность контекста переносится на укороченный список. *)
Lemma context_wf_of_keep : forall n l (d1 : context) (c : closure)
    (d2 : context),
    context_wf n l (d1 ++ c :: d2) -> context_wf n l (d1 ++ d2).
Proof.
  intros n l d1 c d2 W. apply Forall_forall. intros x I.
  apply Forall_forall with (x := x) in W;
    [|exact (in_append_cons_keep d1 c d2 x I)].
  exact W.
Qed.

(** ** Всеобщее инстанцирование программной формулы

    «Замкнутое» инстанцирование программной формулы в этом представлении —
    это правило [UB_forall]: всеобщая программная формула используется при конкретном
    допустимом свидетеле [w], а целевой атом не меняется. Отдельная лемма
    нужна, чтобы явно отделить это применение (замкнутый свидетель) от
    подстановки логических переменных (открытое применение,
    [uniform_substitute] выше).

    Важно: лемма не утверждает применимость всеобщей формулы при *любом*
    свидетеле. Тело обязано быть выводимо именно при выбранном свидетеле;
    повторное применение с другим свидетелем требует отдельного вывода тела.
    Именно так универсальность программной формулы реализуется в
    равномерном выводе — без подстановки в уже построенный вывод. *)

Lemma uniform_back_forall_intro : forall n l d B (e : environment B)
    (cl : clause (option B)) p t witness,
    proof_term n l witness ->
    uniform_back n l d (option B) (extend_environment witness e) cl p t ->
    uniform_back n l d B e (DForall cl) p t.
Proof. intros; eapply UB_forall; eauto. Qed.

(** Обращение: обратная цепочка по всеобщей формуле содержит допустимый
    свидетель и вывод тела при этом свидетеле. Формулировка через зависимое
    сопоставление по форме программной формулы, как в
    [Pure.Uniform.PureUniformObservations], поэтому равенства типов имён не
    возникают. *)
Lemma uniform_back_forall_observation : forall n l d B (e : environment B)
    (g : clause B) p t,
    uniform_back n l d B e g p t ->
    match g in clause C return environment C -> Prop with
    | DForall a => fun e0 => exists witness, proof_term n l witness /\
        uniform_back n l d _ (extend_environment witness e0) a p t
    | _ => fun _ => True
    end e.
Proof. intros n l d B e g p t U. destruct U; simpl; eauto. Qed.

(** Следствие: свидетель и его вывод извлекаются явно. *)
Lemma uniform_back_forall_elim : forall n l d B (e : environment B)
    (cl : clause (option B)) p t,
    uniform_back n l d B e (DForall cl) p t ->
    exists witness, proof_term n l witness /\
      uniform_back n l d (option B) (extend_environment witness e) cl p t.
Proof.
  intros n l d B e cl p t U.
  exact (uniform_back_forall_observation n l d B e (DForall cl) p t U).
Qed.

(** ** Контракция: удаление дубликата замыкания

    Если [c] встречается также в [d1 ++ d2], удаление указанного вхождения
    из [d1 ++ c :: d2] не меняет множества доступных замыканий. Это даёт
    поточечное соответствие контекстов в обе стороны. Перенос по этому
    соответствию сохраняет прямой и обратный выводы с той же числовой
    границей высоты. *)

Lemma uniform_context_contract_bounded : forall (c : closure),
    (forall h n l (d : context) B (e : environment B) g,
       bounded_uniform h n l d B e g ->
       forall d1 d2, d = d1 ++ c :: d2 -> In c (d1 ++ d2) ->
       bounded_uniform h n l (d1 ++ d2) B e g) /\
    (forall h n l (d : context) B (e : environment B) (cl : clause B) p t,
       bounded_uniform_back h n l d B e cl p t ->
       forall d1 d2, d = d1 ++ c :: d2 -> In c (d1 ++ d2) ->
       bounded_uniform_back h n l (d1 ++ d2) B e cl p t).
Proof.
  intros c.
  assert (Rel : forall d1 d2, In c (d1 ++ d2) ->
      lifting_context_rel (d1 ++ c :: d2) (d1 ++ d2)).
  { intros d1 d2 Keep. split; intros x Member; exists x; split.
    - destruct (in_append_cons_remove d1 c d2 x Member) as [->|H];
        assumption.
    - destruct x; constructor; reflexivity.
    - apply in_append_cons_keep; assumption.
    - destruct x; constructor; reflexivity. }
  split.
  - intros h n l d B e g U d1 d2 -> Keep.
    exact (proj1 bounded_uniform_pointwise_mutual
      h n l _ B e g U _ e (Rel d1 d2 Keep) (fun _ => eq_refl)).
  - intros h n l d B e cl p t U d1 d2 -> Keep.
    exact (proj2 bounded_uniform_pointwise_mutual
      h n l _ B e cl p t U _ e (Rel d1 d2 Keep) (fun _ => eq_refl)).
Qed.

(** Контракция в неограниченной форме: если замыкание уже есть в контексте,
    его дубликат в голове можно удалить. *)
Theorem uniform_context_contract : forall (c : closure) n l (d : context)
    B (e : environment B) g,
    In c d -> uniform n l (c :: d) B e g -> uniform n l d B e g.
Proof.
  intros c n l d B e g InC U.
  destruct (proj1 uniform_has_bounded_height n l (c :: d) B e g U) as [h H].
  eapply bounded_uniform_forget.
  apply (proj1 (uniform_context_contract_bounded c) h n l (c :: d) B e g H
           [] d eq_refl).
  simpl. exact InC.
Qed.
