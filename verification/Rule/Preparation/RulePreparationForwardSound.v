From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemantics
  Matching.Matching Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard
  Rule.RuleInstantiation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.RuleSearchSoundness.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSnd := RuleSearchSoundness.

(** * Локальная корректность forward-шага [derive]: разбор и контрпример

    Файл посвящён одному вопросу: верно ли узкое обязательство
    [RuleSearchSoundness.derive_forward_sound], сформулированное как
    «локальная семантическая корректность [derive]», и если нет — какая
    формулировка является корректной.

    Ответ: обязательство ЛОЖНО в том виде, в каком оно записано в
    [RuleSearchSoundness.v]. В [tests.RuleForwardSoundExamples] предъявлен явный
    первопорядковый контрпример: модель Крипке, состояние, успешная
    подготовка [prepare], выполненные гипотезы обязательства (закон и
    открытая посылка истинны во всех моделях хранилища ответа) и ложное
    заключение. Контрпример не использует аксиом, функциональной
    экстенсиональности или равенства доказательств: все вычисления
    [prepare], [derive_ctx] и истинность формул в конкретной модели
    проводятся вычислительно и по определению.

    Причина ложности вскрыта в разделе «Разбор»: обязательство связывает
    посылку [a'] с моделью хранилища ответа [s'] через [∀ρ], но НЕ
    связывает [a'] с запросом [q] через [σX] и НЕ требует свежести
    выделенных переменных [vs] относительно [store s']. Поэтому [σX]
    может подставить в заключение значение, которое не обязано быть
    истинным: закон даёт заключение только для тех значений связанных имён,
    которые удовлетворяют посылке, а обязательство требует заключения для
    σX-образа, полученного из совсем другого (сопоставленного с [q])
    значения. В контрпримере σX подставляет [Cst 7] (значение из запроса
    [q]), тогда как гипотеза о посылке при хранилище ответа говорит лишь о
    значении [Cst 0], которым это хранилище связывает выделенную
    переменную.

    Раздел «Исправленная узкая формулировка» содержит кандидат инварианта
    [derive_forward_sound_query], в котором гипотеза о посылке заменена
    денотацией ЗАПРОСА и добавлены явные условия свежести и согласования
    [σX] с запросом. Для этой формулировки доказаны некоторые
    семантические части: семантика телескопического открытия, семантика
    подстановки [σX] и сохранение истинности нормализацией. Для замыкания
    [∀] здесь введена отдельная гипотеза [close_many_bridge], которая ложна
    в этой формулировке: контрпример дан в [tests.RuleMatchingSemanticsClosure],
    а достаточный мост — в [RulePreparationCloseSemantics]. Никакой общей корректности
    Rule-поиска здесь не утверждается.

    Все определения и леммы оформлены по-русски в стиле coqdoc, как требует
    постановка задачи. *)

(** ** Расбор: что именно нарушено

    Контрпример выявляет недостаточность исходных предпосылок
    [derive_forward_sound]. Следующие различия объясняют, какие связи
    необходимы в рассматриваемом подходе; независимость каждого условия
    отдельным контрпримером здесь не устанавливается.

    1. Гипотеза о посылке [a'] говорит о открытой посылке при САМОМ
       хранилище ответа, но не говорит ничего о запросе [q]. Между тем
       производная программная формула получается подстановкой [σX], найденной
       сопоставлением [σX(θ a') = θ q] с ЗАПРОСОМ. В контрпримере [σX]
       подставляет [Cst 7] (значение [q]), тогда как [a'] при хранилище
       ответа истинна лишь при значении [Cst 0]. Закон
       [∀X. a ⇒ d] даёт заключение только при том значении [X], при
       котором истинна посылка; поэтому перенос на [σX]-образ невозможен.
       Правильная гипотеза должна связывать посылку с [q] и говорить о
       [σX]-образе посылки (или прямо о [q]), а не о [a'] при произвольных
       значениях выделенных переменных.

    2. Нет требования СВЕЖЕСТИ [vs] относительно [store s']. Если хранилище
       ответа связывает выделенную переменную (как в контрпримере),
       нормализация [σX θ d'] и денотация [q] относятся к разным значениям,
       и связь «ответ решает запрос» перестаёт переноситься на производную
       программную формулу.

    3. Нет требования, чтобы лексическое окружение [env] не упоминало [vs]
       и чтобы [store s'] расширяло [store s] (хранилище, на котором
       работало сопоставление). Без них значения связанных имён закона и
       значения [B]-имён окружения берутся из разных оценок, и семантика
       подстановки [σX] не соединяется с семантикой закона.

    Иными словами, исходная формулировка доказывает не «forward-шаг
    корректен», а более сильное и неверное утверждение: «если посылка
    тождественно истинна, то любое сопоставление с запросом даёт истинное
    заключение». Достаточно точная локальная формулировка forward-шага
    обязана использовать ОДНУ И ТУ ЖЕ инстанциацию связанных имён для
    посылки и заключения. Именно это и доказывается ниже
    ([law_forward_telescope]), а связь этой инстанциации с ответом запроса
    — отдельная обязанность.

    ** Семантический каркас исправленной формулировки

    Ниже собраны полностью доказанные части локальной семантики, на которых
    должна стоять исправленная формулировка: (а) сохранение истинности
    нормализацией, (б) семантика подстановки [σX], (в) семантика
    телескопического открытия и (г) сам forward-шаг закона при одной
    инстанциации. Никаких аксиом, кроме стандартных, не используется. *)

Section Semantics.
  Context (M : kripke_model).

  (** Оценка, изменённая подстановкой [σX]: свободные логические значения
      заменяются значениями образов, eigen- и связанные значения
      сохраняются. Это семантический двойник [sigma_subst_goal]. *)
  Definition sigma_valuation {B} (rho : valuation M B)
      (sigma : variable -> runtime_term) : valuation M B :=
    {| logical_value := fun x => eval_runtime M rho (sigma x);
       eigen_value := eigen_value M rho;
       bound_value := bound_value M rho |}.

  (** Согласие оценок на свободных компонентах переносит реализацию
      хранилища: [realizes] зависит только от логических значений и
      [eval_runtime]. *)
  Lemma realizes_agree : forall B C (rho : valuation M B)
      (sigma : valuation M C) s,
    (forall x, logical_value M sigma x = logical_value M rho x) ->
    (forall x, eigen_value M sigma x = eigen_value M rho x) ->
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M sigma s.
  Proof.
    intros B C rho sigma s L E R y t Lu.
    rewrite (eval_runtime_logical_agrees M C B sigma rho t L E).
    rewrite (L y).
    exact (R y t Lu).
  Qed.

  (** Расширение оценки новым связанным значением не меняет реализацию
      хранилища. *)
  Lemma realizes_extend : forall B (rho : valuation M B) s x,
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M (extend M x rho) s.
  Proof.
    intros B rho s x R.
    apply (realizes_agree B (option B) rho (extend M x rho) s).
    - intros y; reflexivity.
    - intros y; reflexivity.
    - exact R.
  Qed.

  (** Свободные компоненты [binders_valuation] не меняются. *)
  Lemma binders_valuation_logical : forall B n (f : nat -> individual M)
      (rho : valuation M B) x,
    logical_value M (RT.binders_valuation M n f rho) x = logical_value M rho x.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho x;
      cbn [RT.binders_valuation]; [reflexivity|].
    simpl. apply IHn.
  Qed.

  (** Eigen-компонента [binders_valuation] не меняется. *)
  Lemma binders_valuation_eigen : forall B n (f : nat -> individual M)
      (rho : valuation M B) x,
    eigen_value M (RT.binders_valuation M n f rho) x = eigen_value M rho x.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho x;
      cbn [RT.binders_valuation]; [reflexivity|].
    simpl. apply IHn.
  Qed.

  (** Реализация хранилища сохраняется при переходе к [binders_valuation]. *)
  Lemma realizes_binders : forall B n (f : nat -> individual M)
      (rho : valuation M B) s,
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M (RT.binders_valuation M n f rho) s.
  Proof.
    intros B n f rho s R.
    apply (realizes_agree B (RT.RF.binders n B)
      rho (RT.binders_valuation M n f rho) s).
    - apply binders_valuation_logical.
    - apply binders_valuation_eigen.
    - exact R.
  Qed.

  (** Нормализация терма сохраняет его значение в любой модели хранилища:
      числитель — [normal_realizes], знаменатель — индукция по терму. *)
  Lemma norm_term_eval : forall s (S : store_normalizes s) B (t : term B)
      (rho : valuation M B),
    SubstitutionSemantics.realizes M rho s ->
    eval M rho (RP.norm_term s S t) = eval M rho t.
  Proof.
    intros s S B t. induction t as [x|x|b|c|a IHa b IHb];
      intros rho R; cbn [RP.norm_term]; try reflexivity.
    - rewrite RI.eval_lift_runtime. unfold RP.norm_var.
      exact (eq_sym (normal_realizes M B rho s (LVar x)
        (normal_form s S (LVar x)) (normal_form_correct s S (LVar x)) R)).
    - cbn [eval]. rewrite (IHa rho R), (IHb rho R). reflexivity.
  Qed.

  (** Нормализация целей и программных формул сохраняет истинность при
      любой реализации хранилища. Доказательство — взаимная индукция;
      кванторы и телескоп [GRule] используют сохранение реализации
      расширениями оценок и [binders_valuation]. *)
  Theorem norm_rule_forces :
    (forall B (g : RF.goal B) s (S : store_normalizes s) w
        (rho : valuation M B),
      SubstitutionSemantics.realizes M rho s ->
      (RT.rule_forces_goal M w rho (RP.norm_goal s S g) <->
       RT.rule_forces_goal M w rho g)) /\
    (forall B (d : RF.clause B) s (S : store_normalizes s) w
        (rho : valuation M B),
      SubstitutionSemantics.realizes M rho s ->
      (RT.rule_forces_clause M w rho (RP.norm_clause s S d) <->
       RT.rule_forces_clause M w rho d)).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal].
      now rewrite (norm_term_eval s S B u rho R).
    - intros B a b s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal].
      now rewrite !(norm_term_eval s S B _ rho R).
    - intros B s S w rho R. cbn [RP.norm_goal RT.rule_forces_goal]. tauto.
    - intros B s S w rho R. cbn [RP.norm_goal RT.rule_forces_goal]. tauto.
    - intros B a IHa b IHb s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [H1 H2]. split.
        * exact (proj1 (IHa s S w rho R) H1).
        * exact (proj1 (IHb s S w rho R) H2).
      + intros [H1 H2]. split.
        * exact (proj2 (IHa s S w rho R) H1).
        * exact (proj2 (IHb s S w rho R) H2).
    - intros B a IHa b IHb s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [H1|H2].
        * left. exact (proj1 (IHa s S w rho R) H1).
        * right. exact (proj1 (IHb s S w rho R) H2).
      + intros [H1|H2].
        * left. exact (proj2 (IHa s S w rho R) H1).
        * right. exact (proj2 (IHb s S w rho R) H2).
    - intros B a IHa s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj1 (IHa s S w (extend M x rho) (realizes_extend B rho s x R)) G).
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj2 (IHa s S w (extend M x rho) (realizes_extend B rho s x R)) G).
    - intros B a IHa s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split;
        intros H v x F D.
      + exact (proj1 (IHa s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
      + exact (proj2 (IHa s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
    - intros B d IHd a IHa s S w rho R.
      cbn [RP.norm_goal RP.norm_clause RT.rule_forces_goal
        RT.rule_forces_clause]. split; intros H v F D.
      + exact (proj1 (IHa s S v rho R)
          (H v F (proj2 (IHd s S v rho R) D))).
      + exact (proj2 (IHa s S v rho R)
          (H v F (proj1 (IHd s S v rho R) D))).
    - intros B q IHq n a IHa d IHd k IHk s S w rho R.
      cbn [RP.norm_goal RP.norm_clause RT.rule_forces_goal
        RT.rule_forces_clause]. split.
      + intros [Q H]. split.
        * exact (proj1 (IHq s S w rho R) Q).
        * intros v F L. apply (proj1 (IHk s S v rho R)). apply H;
            [exact F|].
          intros u f Fu Du A.
          exact (proj2 (IHd s S u (RT.binders_valuation M n f rho)
            (realizes_binders B n f rho s R))
            (L u f Fu Du (proj1 (IHa s S u
              (RT.binders_valuation M n f rho)
              (realizes_binders B n f rho s R)) A))).
      + intros [Q H]. split.
        * exact (proj2 (IHq s S w rho R) Q).
        * intros v F L. apply (proj2 (IHk s S v rho R)). apply H;
            [exact F|].
          intros u f Fu Du A.
          exact (proj1 (IHd s S u (RT.binders_valuation M n f rho)
            (realizes_binders B n f rho s R))
            (L u f Fu Du (proj2 (IHa s S u
              (RT.binders_valuation M n f rho)
              (realizes_binders B n f rho s R)) A))).
    - intros B p u s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause].
      now rewrite (norm_term_eval s S B u rho R).
    - intros B g IHg p u s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause].
      rewrite (norm_term_eval s S B u rho R). split; intros H v F G.
      + exact (H v F (proj2 (IHg s S v rho R) G)).
      + exact (H v F (proj1 (IHg s S v rho R) G)).
    - intros B d IHd s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause]. split;
        intros H v x F D.
      + exact (proj1 (IHd s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
      + exact (proj2 (IHd s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
    - intros B d IHd e IHe s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause]. split;
        intros [H1 H2]; split.
      + exact (proj1 (IHd s S w rho R) H1).
      + exact (proj1 (IHe s S w rho R) H2).
      + exact (proj2 (IHd s S w rho R) H1).
      + exact (proj2 (IHe s S w rho R) H2).
  Qed.

  (** ** Семантика подстановки [σX]

      Подстановка [sigma_subst_goal] заменяет логические листья их образами
      и не трогает связанные имена; её семантический двойник —
      [sigma_valuation]. *)

  (** Значение подставленного терма равно значению исходного терма при
      оценке, изменённой подстановкой. *)
  Lemma solution_term_eval : forall B (t : term B)
      (sigma : variable -> runtime_term) (rho : valuation M B),
    eval M rho (solution_term sigma t) =
    eval M (sigma_valuation rho sigma) t.
  Proof.
    intros B t; induction t as [x|x|b|c|a IHa b IHb];
      intros sigma rho; cbn [solution_term eval sigma_valuation].
    - apply eval_lift_runtime.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite IHa, IHb. reflexivity.
  Qed.

  (** Расширение оценки новым связанным значением коммутирует с
      [sigma_valuation] (подстановка не меняет связанных имён). *)
  Lemma sigma_valuation_extend : forall B (rho : valuation M B)
      (sigma : variable -> runtime_term) x,
    sigma_valuation (extend M x rho) sigma =
    extend M x (sigma_valuation rho sigma).
  Proof. reflexivity. Qed.

  (** [binders_valuation] коммутирует с [sigma_valuation]. *)
  Lemma sigma_valuation_binders : forall B n (f : nat -> individual M)
      (rho : valuation M B) (sigma : variable -> runtime_term),
    RT.binders_valuation M n f (sigma_valuation rho sigma) =
    sigma_valuation (RT.binders_valuation M n f rho) sigma.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho sigma.
    - reflexivity.
    - cbn [RT.binders_valuation]. rewrite IHn.
      symmetry. apply sigma_valuation_extend.
  Qed.

  (** Подстановка [σX] сохраняет истинность цели с точностью до перехода к
      [sigma_valuation]. Доказательство — взаимная индукция; кванторы
      используют коммутацию [sigma_valuation] с расширением оценки, а
      телескоп [GRule] — коммутацию с [binders_valuation]. *)
  Theorem sigma_subst_rule_forces :
    (forall B (g : RF.goal B) (sigma : variable -> runtime_term) w
        (rho : valuation M B),
      (RT.rule_forces_goal M w rho (RD.sigma_subst_goal sigma g) <->
       RT.rule_forces_goal M w (sigma_valuation rho sigma) g)) /\
    (forall B (d : RF.clause B) (sigma : variable -> runtime_term) w
        (rho : valuation M B),
      (RT.rule_forces_clause M w rho (RD.sigma_subst_clause sigma d) <->
       RT.rule_forces_clause M w (sigma_valuation rho sigma) d)).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal].
      now rewrite (solution_term_eval B u sigma rho).
    - intros B a b sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal].
      now rewrite !(solution_term_eval B _ sigma rho).
    - intros B sigma w rho. cbn [RD.sigma_subst_goal RT.rule_forces_goal]. tauto.
    - intros B sigma w rho. cbn [RD.sigma_subst_goal RT.rule_forces_goal]. tauto.
    - intros B a IHa b IHb sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [H1 H2]. split.
        * exact (proj1 (IHa sigma w rho) H1).
        * exact (proj1 (IHb sigma w rho) H2).
      + intros [H1 H2]. split.
        * exact (proj2 (IHa sigma w rho) H1).
        * exact (proj2 (IHb sigma w rho) H2).
    - intros B a IHa b IHb sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [H1|H2].
        * left. exact (proj1 (IHa sigma w rho) H1).
        * right. exact (proj1 (IHb sigma w rho) H2).
      + intros [H1|H2].
        * left. exact (proj2 (IHa sigma w rho) H1).
        * right. exact (proj2 (IHb sigma w rho) H2).
    - intros B a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj1 (IHa sigma w (extend M x rho)) G).
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj2 (IHa sigma w (extend M x rho)) G).
    - intros B a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split;
        intros H v x F D.
      + exact (proj1 (IHa sigma v (extend M x rho)) (H v x F D)).
      + exact (proj2 (IHa sigma v (extend M x rho)) (H v x F D)).
    - intros B c IHc a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RD.sigma_subst_clause
        RT.rule_forces_goal RT.rule_forces_clause]. split;
        intros H v F D.
      + exact (proj1 (IHa sigma v rho)
          (H v F (proj2 (IHc sigma v rho) D))).
      + exact (proj2 (IHa sigma v rho)
          (H v F (proj1 (IHc sigma v rho) D))).
    - intros B q IHq n a IHa d IHd k IHk sigma w rho.
      cbn [RD.sigma_subst_goal RD.sigma_subst_clause
        RT.rule_forces_goal RT.rule_forces_clause]. split.
      + intros [Q H]. split.
        * exact (proj1 (IHq sigma w rho) Q).
        * intros v F L. apply (proj1 (IHk sigma v rho)). apply H;
            [exact F|].
          intros u f Fu Du A.
          apply (proj2 (IHd sigma u (RT.binders_valuation M n f rho))).
          rewrite <- sigma_valuation_binders.
          apply (L u f Fu Du).
          rewrite sigma_valuation_binders.
          exact (proj1 (IHa sigma u (RT.binders_valuation M n f rho)) A).
      + intros [Q H]. split.
        * exact (proj2 (IHq sigma w rho) Q).
        * intros v F L. apply (proj2 (IHk sigma v rho)). apply H;
            [exact F|].
          intros u f Fu Du A.
          rewrite sigma_valuation_binders in A.
          rewrite sigma_valuation_binders.
          exact (proj1 (IHd sigma u (RT.binders_valuation M n f rho))
            (L u f Fu Du
              (proj2 (IHa sigma u (RT.binders_valuation M n f rho)) A))).
    - intros B p u sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause].
      now rewrite (solution_term_eval B u sigma rho).
    - intros B g IHg n t sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause].
      rewrite (solution_term_eval B t sigma rho). split; intros H v F G.
      + exact (H v F (proj2 (IHg sigma v rho) G)).
      + exact (H v F (proj1 (IHg sigma v rho) G)).
    - intros B c IHc sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause]. split;
        intros H v x F D.
      + exact (proj1 (IHc sigma v (extend M x rho)) (H v x F D)).
      + exact (proj2 (IHc sigma v (extend M x rho)) (H v x F D)).
    - intros B c IHc c0 IHc0 sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause]. split;
        intros [H1 H2]; split.
      + exact (proj1 (IHc sigma w rho) H1).
      + exact (proj1 (IHc0 sigma w rho) H2).
      + exact (proj2 (IHc sigma w rho) H1).
      + exact (proj2 (IHc0 sigma w rho) H2).
  Qed.

  (** ** Телескоп и forward-шаг закона

      [telescope_valuation] обозначает ровно те значения связанных имён,
      которые дают вставленные телескопом термы. Это позволяет применить
      закон к ТОЙ ЖЕ инстанциации, в которой истинна посылка. *)

  (** Семантическая оценка телескопа равна [binders_valuation] от значений
      элементов списка: [i]-й слой получает [nth i ts dflt]. *)
  (** Равенство расширений оценок по значению и по старой оценке. *)
  Lemma extend_eq : forall B (a b : individual M) (X Y : valuation M B),
    a = b -> X = Y -> extend M a X = extend M b Y.
  Proof. intros B a b X Y E F. subst. reflexivity. Qed.

  (** [nth] на пустом списке всегда даёт значение по умолчанию. *)
  Lemma nth_nil_runtime : forall n (d : runtime_term), nth n [] d = d.
  Proof. intros n d. destruct n; reflexivity. Qed.

  (** [binders_valuation] не различает поточечно равные потоки значений. *)
  Lemma binders_valuation_ext : forall B n
      (f g : nat -> individual M) (rho : valuation M B),
    (forall i, f i = g i) ->
    RT.binders_valuation M n f rho = RT.binders_valuation M n g rho.
  Proof.
    intros B n; induction n as [|n IHn]; intros f g rho E;
      cbn [RT.binders_valuation].
    - reflexivity.
    - rewrite (E 0). f_equal. apply IHn. intros i. apply E.
  Qed.

  Lemma telescope_valuation_binders : forall B n (ts : list runtime_term)
      (dflt : runtime_term) (rho : valuation M B),
    RI.telescope_valuation M dflt ts n rho =
    RT.binders_valuation M n (fun i => eval_runtime M rho (nth i ts dflt)) rho.
  Proof.
    intros B n; induction n as [|n IHn]; intros ts dflt rho.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [RI.telescope_valuation RT.binders_valuation hd tl].
        rewrite (IHn [] dflt rho). apply extend_eq.
        * reflexivity.
        * apply (binders_valuation_ext B n
            (fun i => eval_runtime M rho (nth i [] dflt))
            (fun i => eval_runtime M rho (nth (S i) [] dflt)) rho).
          intros i. destruct i; reflexivity.
      + cbn [RI.telescope_valuation RT.binders_valuation hd tl].
        rewrite (IHn ts' dflt rho). apply extend_eq.
        * reflexivity.
        * apply (binders_valuation_ext B n
            (fun i => eval_runtime M rho (nth i ts' dflt))
            (fun i => eval_runtime M rho (nth (S i) (t0 :: ts') dflt)) rho).
          intros i. reflexivity.
  Qed.

  (** Телескопическое открытие переведённой цели: истинность открытой цели
      равносильна истинности исходной при оценке телескопа. *)
  Corollary open_telescope_translate_goal : forall B n
      (a : RF.goal (RF.binders n B)) (dflt : runtime_term)
      (ts : list runtime_term) w (rho : valuation M B),
    (forces_goal M w rho
       (RT.translate_goal (RI.open_telescope_goal dflt ts n a)) <->
     forces_goal M w (RI.telescope_valuation M dflt ts n rho)
       (RT.translate_goal a)).
  Proof.
    intros B n a dflt ts w rho. split; intro H.
    - apply (proj2 (proj1 (RT.translate_semantics M)
        (RF.binders n B) a w (RI.telescope_valuation M dflt ts n rho))).
      apply (proj1 (RI.open_telescope_goal_semantics M B dflt ts n a rho w)).
      apply (proj1 (proj1 (RT.translate_semantics M) B
        (RI.open_telescope_goal dflt ts n a) w rho)).
      exact H.
    - apply (proj2 (proj1 (RT.translate_semantics M) B
        (RI.open_telescope_goal dflt ts n a) w rho)).
      apply (proj2 (RI.open_telescope_goal_semantics M B dflt ts n a rho w)).
      apply (proj1 (proj1 (RT.translate_semantics M)
        (RF.binders n B) a w (RI.telescope_valuation M dflt ts n rho))).
      exact H.
  Qed.

  (** Аналогичное утверждение для программных формул. *)
  Corollary open_telescope_translate_clause : forall B n
      (d : RF.clause (RF.binders n B)) (dflt : runtime_term)
      (ts : list runtime_term) w (rho : valuation M B),
    (forces_clause M w rho
       (RT.translate_clause (RI.open_telescope_clause dflt ts n d)) <->
     forces_clause M w (RI.telescope_valuation M dflt ts n rho)
       (RT.translate_clause d)).
  Proof.
    intros B n d dflt ts w rho. split; intro H.
    - apply (proj2 (proj2 (RT.translate_semantics M)
        (RF.binders n B) d w (RI.telescope_valuation M dflt ts n rho))).
      apply (proj1 (RI.open_telescope_clause_semantics M B dflt ts n d rho w)).
      apply (proj1 (proj2 (RT.translate_semantics M) B
        (RI.open_telescope_clause dflt ts n d) w rho)).
      exact H.
    - apply (proj2 (proj2 (RT.translate_semantics M) B
        (RI.open_telescope_clause dflt ts n d) w rho)).
      apply (proj2 (RI.open_telescope_clause_semantics M B dflt ts n d rho w)).
      apply (proj1 (proj2 (RT.translate_semantics M)
        (RF.binders n B) d w (RI.telescope_valuation M dflt ts n rho))).
      exact H.
  Qed.

  (** ** Сам forward-шаг закона

      Если закон [∀X. GX ⇒ DX] истинен при оценке [rho], а открытая
      посылка [open_telescope a] истинна при той же оценке, то открытое
      заключение [open_telescope d] истинно при той же оценке. Это точная
      локальная семантика forward-chaining: посылка и заключение берутся
      в ОДНОЙ И ТОЙ ЖЕ телескопной инстанциации [ts]. Именно этой
      формулировки требует правило [rule]; исходное обязательство
      подменяет её инстанциацией [σX], полученной из запроса, и потому
      ложно (см. контрпример в [tests.RuleForwardSoundExamples]). *)
  Theorem law_forward_telescope : forall B n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (dflt : runtime_term) (ts : list runtime_term) w
      (rho : valuation M B),
    valuation_in M w rho ->
    forces_clause M w rho
      (RT.law n (RT.translate_goal a) (RT.translate_clause d)) ->
    forces_goal M w rho
      (RT.translate_goal (RI.open_telescope_goal dflt ts n a)) ->
    forces_clause M w rho
      (RT.translate_clause (RI.open_telescope_clause dflt ts n d)).
  Proof.
    intros B n a d dflt ts w rho V Law Prem.
    rewrite (RT.law_semantics M B n (RT.translate_goal a)
      (RT.translate_clause d) w rho) in Law.
    assert (Ha : forces_goal M w
      (RI.telescope_valuation M dflt ts n rho) (RT.translate_goal a)).
    { apply (proj1 (open_telescope_translate_goal B n a dflt ts w rho)).
      exact Prem. }
    assert (Hdom : forall i, i < n ->
      domain M w (eval_runtime M rho (nth i ts dflt))).
    { intros i Hi. apply (eval_runtime_in_domain M B w rho
        (nth i ts dflt) V). }
    rewrite (telescope_valuation_binders B n ts dflt rho) in Ha.
    assert (Hd := Law w (fun i => eval_runtime M rho (nth i ts dflt))
      (future_refl M w) Hdom Ha).
    apply (proj2 (open_telescope_translate_clause B n d dflt ts w rho)).
    rewrite (telescope_valuation_binders B n ts dflt rho).
    exact Hd.
  Qed.

End Semantics.

(** ** Исправленная узкая формулировка и её открытые части

    Доказанный выше [law_forward_telescope] — это точный локальный
    forward-шаг: закон и посылка берутся в ОДНОЙ телескопной инстанциации
    [ts]. Исправленный инвариант добавляет к нему две связи с исполнением
    поиска, которых в исходном обязательстве не было (и из-за отсутствия
    которых оно ложно).

    Ниже инвариант и обе связи сформулированы как определения. Это НЕ
    аксиомы и НЕ доказанные утверждения: они фиксируют ровно те
    обязанности, которые остаются открытыми, чтобы их нельзя было
    замаскировать. Доказанная часть — [law_forward_telescope] и
    семантические леммы о нормализации, подстановке и телескопе. *)

(** Хранилище [σX], читаемое [derive]: связь выделенной переменной её
    образом, свободные имена — собой. *)
Definition derive_sigma (sigma : StoreImpl.t) : variable -> runtime_term :=
  fun x => match StoreImpl.lookup x sigma with
           | Some t => t
           | None => LVar x
           end.

(** Связь «ответ запроса даёт посылку в σX-инстанциации». Если запрос [q]
    истинен во всех моделях хранилища ответа, то σX-образ открытой посылки
    [a'] истинен в σ-составной оценке. Такая связь мотивирована уравнением
    сопоставления [σX(θ a') = θ q], но определение ниже не предполагает
    этого уравнения. Оно только СФОРМУЛИРОВАНО и в таком общем
    виде ложно: [tests.RuleMatchingSemanticsExamples.sigma_premise_link_false] даёт
    контрпример. Там же доказана связь при явных предпосылках сопоставления
    и свежести. *)
Definition sigma_premise_link (M : kripke_model) : Prop :=
  forall B (env : environment B) (q a' : RF.goal B)
    (sigma : StoreImpl.t) (s' : state),
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w
       (environment_valuation M
         (sigma_valuation M rho (derive_sigma sigma)) env)
       (RT.translate_goal a')).

(** Семантика замыкания производной программной формулы: если нормализованный
    σX-образ заключения истинен при всех значениях обобщённых переменных,
    то замыкание [close_many] истинно. Такая формулировка ложна для
    растущих областей: [tests.RuleMatchingSemanticsClosure.close_many_bridge_false]
    использует значение будущего мира, отсутствующее в текущем. Достаточный
    мост с другими предпосылками доказан в [RulePreparationCloseSemantics]. *)
Definition close_many_bridge (M : kripke_model) : Prop :=
  forall B (qs : list variable) (d : RF.clause B) w
    (rho : valuation M B),
  NoDup qs ->
  (forall assign : variable -> individual M,
     (forall v, In v qs -> domain M w (assign v)) ->
     forall rho',
       (forall x, In x qs -> logical_value M rho' x = assign x) ->
       (forall x, ~ In x qs ->
          logical_value M rho' x = logical_value M rho x) ->
       forces_clause M w rho' (RT.translate_clause d)) ->
  forces_clause M w rho (RT.translate_clause (RD.close_many qs d)).

(** Исправленный инвариант: локальная корректность forward-шага при
    правильной связи запроса, ответа, [σX], обобщения и контекста.
    В отличие от [RuleSearchSoundness.derive_forward_sound]:

    - денотация берётся у ЗАПРОСА [q], а не у открытой посылки [a'];
    - требуется свежесть [vs] относительно хранилища ответа и отсутствие
      [vs] в лексическом окружении;
    - заключение относится к телу [norm(σX d')] до замыкания, а замыкание
      вынесено в отдельную обязанность [close_many_bridge].

    Формулировка приведена как кандидат; в этом файле она не доказана.
    Нельзя обосновать её простым обращением к [sigma_premise_link] или
    [close_many_bridge]: оба широко сформулированных свойства опровергнуты
    в последующих файлах. *)
Definition derive_forward_sound_fixed (M : kripke_model) : Prop :=
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  store_normalizes (store s') ->
  (forall v, In v vs -> StoreImpl.lookup v (store s') = None) ->
  (forall v, In v vs -> forall x t,
     StoreImpl.lookup x (store s') = Some t -> ~ occurs v t) ->
  (forall b v, In v vs -> ~ occurs v (env b)) ->
  (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_clause M w (environment_valuation M rho env)
       (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  forall w (rho : valuation M Empty_set),
    valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RP.norm_clause (store s') S'
           (RD.sigma_subst_clause (derive_sigma sigma) d'))).

(** Замечание о свежести формул. Помимо явно перечисленных условий
    инвариант опирается на стандартную корректность исполнения: [q], [a],
    [d], [k], замыкания контекста и значения [env] не содержат
    идентификаторов из [vs] (в реальном прогоне это следует из
    [RuleSearch.prepare_wf]/[leaf_wf] и [next_id s]-границы, поскольку
    [vs] выделяются после формул). Условие [dom σ ⊆ vs] включено в
    инвариант явно. Свежесть формул относительно [vs] — часть той же
    обязанности [sigma_premise_link], а не отдельная аксиома. *)

(** ** Что доказано, а что нет

    Доказано (без аксиом, FE и равенства доказательств):

    - [tests.RuleForwardSoundExamples.derive_forward_sound_counterexample]: исходное обязательство
      [derive_forward_sound] ЛОЖНО;
    - [norm_rule_forces]: нормализация хранилищем сохраняет истинность
      целей и программных формул;
    - [sigma_subst_rule_forces]: семантика подстановки [σX] через
      [sigma_valuation];
    - [open_telescope_translate_goal]/[open_telescope_translate_clause]:
      семантика телескопического открытия переведённых формул;
    - [telescope_valuation_binders]: телескопная оценка совпадает с
      [binders_valuation];
    - [law_forward_telescope]: forward-шаг закона при одной инстанциации.

    Не доказано и явно вынесено в определения:

    - [sigma_premise_link] и [close_many_bridge] заданы как свойства и
      опровергнуты в файлах семантики сопоставления и замыкания;
    - [derive_forward_sound_fixed] здесь только сформулировано. Его
      название не является доказательством; последующие результаты о
      фактических ответах необходимо рассматривать с их предпосылками.

    Поэтому общая корректность Rule-поиска здесь не утверждается. *)

(** Отчёт об аксиомах: у доказанных утверждений нет нестандартных аксиом. *)
