From Stdlib Require Import List Lia Setoid.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsCore
  Rule.RuleGuardSemantics.
Require Rule.RuleFormulas Rule.RuleGuard Rule.RuleTranslationSyntax.

Module RF := RuleFormulas.
Module RG := RuleGuard.

(** * Семантика перевода Rule

    Синтаксический перевод заменяет локальное правило конъюнкцией запроса
    и импликации с охраняемым законом. Теперь даём формуле Rule прямое
    прочтение в модели Крипке и доказываем, что перевод сохраняет и
    отражает истинность. Для последующего сравнения поисков это позволяет
    вернуться от чистой секвенции к исходной, не отождествляя их шаги. *)

(** Обозначения синтаксического перевода и его свойств корректности. *)
Notation guard_close :=
  RuleTranslationSyntax.guard_close (only parsing).
Notation law :=
  RuleTranslationSyntax.law (only parsing).
Notation translate_goal :=
  RuleTranslationSyntax.translate_goal (only parsing).
Notation translate_clause :=
  RuleTranslationSyntax.translate_clause (only parsing).
Notation guard_close_wf :=
  RuleTranslationSyntax.guard_close_wf (only parsing).
Notation pure_guard_wf_iff :=
  RuleTranslationSyntax.pure_guard_wf_iff (only parsing).
Notation law_wf :=
  RuleTranslationSyntax.law_wf (only parsing).
Notation translate_wf :=
  RuleTranslationSyntax.translate_wf (only parsing).
Notation translate_embed :=
  RuleTranslationSyntax.translate_embed (only parsing).

(** ** Семантика закона и всего перевода

    Фиксируем модель Крипке и покажем, что компиляция сохраняет истинность
    относительно прямой семантики расширенного синтаксиса. Это сравнение
    двух интерпретаций формул, а не звуковость или полнота поиска. *)

Section Semantics.
  Context (M : kripke_model).

(** Значение [f 0] присваивается [None] внешнего слоя типа
    [binders n B]; следующие значения оценивают остальные слои.
    [guard_close] связывает этот первый слой внутренним из добавленных
    кванторов. Телескопическое открытие начинает с того же слоя типа,
    а не с внешнего квантора закона. *)
Fixpoint binders_valuation {B} (n : nat) (f : nat -> individual M)
    (rho : valuation M B) : valuation M (RF.binders n B) :=
  match n with
  | O => rho
  | S n' => extend M (f 0) (binders_valuation n' (fun i => f (S i)) rho)
  end.

(** [n] добавленных кванторов общности означают универсальное
    квантифицирование по [n] элементам области любого будущего мира:
    значения индексируются по слоям типа имён, начиная с внешнего слоя
    типа. Для пустого набора используется персистентность
    программных формул и непустота области. *)
Lemma guard_close_semantics : forall B n
    (c : PureFormulas.clause (RF.binders n B)) (w : world M)
    (rho : valuation M B),
  forces_clause M w rho (guard_close n c) <->
  (forall v (f : nat -> individual M), future M w v ->
    (forall i, i < n -> domain M v (f i)) ->
    forces_clause M v (binders_valuation n f rho) c).
Proof.
  intros B n. induction n as [|n IHn]; intros c w rho;
    cbn [guard_close binders_valuation].
  - split.
    + intros H v f F _. exact (proj2 (forcing_persistence M) _ _ _ _ _ F H).
    + intros H. destruct (domain_nonempty M w) as [x Dx].
      exact (H w (fun _ => x) (future_refl M w)
        (fun i Lt => match Lt with end)).
  - rewrite (IHn (PureFormulas.DForall c) w rho). split.
    + intros H v f F D.
      exact (H v (fun i => f (S i)) F (fun i Lt => D (S i) ltac:(lia))
        v (f 0) (future_refl M v) (D 0 ltac:(lia))).
    + intros H v f F D. intros u x S Dx.
      apply (H u (fun i => match i with O => x | S i' => f i' end)
        (future_trans M w v u F S)).
      intros i Lt. destruct i as [|i'].
      * exact Dx.
      * exact (domain_future M v u (f i') S (D i' ltac:(lia))).
Qed.

(** Закон rule-конструкции означает в точности охраняемую импликацию:
    в любом будущем мире и для любых [n] элементов области посылка влечёт
    заключение при оценке связанных имён этими элементами. *)
Theorem law_semantics : forall B n (a : PureFormulas.goal (RF.binders n B))
    (d : PureFormulas.clause (RF.binders n B)) (w : world M)
    (rho : valuation M B),
  forces_clause M w rho (law n a d) <->
  (forall v (f : nat -> individual M), future M w v ->
    (forall i, i < n -> domain M v (f i)) ->
    forces_goal M v (binders_valuation n f rho) a ->
    forces_clause M v (binders_valuation n f rho) d).
Proof.
  intros B n a d w rho. unfold law.
  rewrite (guard_close_semantics B n (RG.pure_guard a d) w rho). split.
  - intros H v f F D A.
    exact (proj1 (pure_guard_semantics M _ d a v (binders_valuation n f rho))
      (H v f F D) v (future_refl M v) A).
  - intros H v f F D.
    apply (proj2 (pure_guard_semantics M _ d a v (binders_valuation n f rho))).
    intros u S A. apply (H u f (future_trans M w v u F S)
      (fun i Lt => domain_future M v u (f i) S (D i Lt)) A).
Qed.

(** ** Прямая семантика расширенного синтаксиса

    Истинность формул с rule читается напрямую, по образцу семантики
    чистого фрагмента: единственное отличие — конструкция [GRule], чья
    посылка и заключение оцениваются при подстановке [n] элементов области
    вместо связанных имён, а запрос и продолжение остаются при исходной
    оценке. *)
Fixpoint rule_forces_goal {B} (w : world M) (rho : valuation M B)
    (g : RF.goal B) {struct g} : Prop :=
  (match g in RF.goal B return world M -> valuation M B -> Prop with
  | RF.GAtom p t => fun w rho => predicate M p (eval M rho t) w
  | RF.GEq a b => fun _ rho => eval M rho a = eval M rho b
  | RF.GTrue => fun _ _ => True
  | RF.GFalse => fun _ _ => False
  | RF.GAnd a b => fun w rho => rule_forces_goal w rho a /\
      rule_forces_goal w rho b
  | RF.GOr a b => fun w rho => rule_forces_goal w rho a \/
      rule_forces_goal w rho b
  | RF.GExists a => fun w rho =>
      exists x, domain M w x /\ rule_forces_goal w (extend M x rho) a
  | RF.GForall a => fun w rho =>
      forall v x, future M w v -> domain M v x ->
        rule_forces_goal v (extend M x rho) a
  | RF.GImplies d a => fun w rho =>
      forall v, future M w v ->
        rule_forces_clause v rho d -> rule_forces_goal v rho a
  | RF.GRule q n a d k => fun w rho => rule_forces_goal w rho q /\
      (forall v, future M w v ->
        (forall u (f : nat -> individual M), future M v u ->
          (forall i, i < n -> domain M u (f i)) ->
          rule_forces_goal u (binders_valuation n f rho) a ->
          rule_forces_clause u (binders_valuation n f rho) d) ->
        rule_forces_goal v rho k)
  end) w rho
(** Программные формулы расширенного синтаксиса оцениваются вместе с
    целями по той же схеме, что и в чистом фрагменте. *)
with rule_forces_clause {B} (w : world M) (rho : valuation M B)
    (d : RF.clause B) {struct d} : Prop :=
  (match d in RF.clause B return world M -> valuation M B -> Prop with
  | RF.DAtom p t => fun w rho => predicate M p (eval M rho t) w
  | RF.DImplies g p t => fun w rho =>
      forall v, future M w v ->
        rule_forces_goal v rho g -> predicate M p (eval M rho t) v
  | RF.DForall d => fun w rho =>
      forall v x, future M w v -> domain M v x ->
        rule_forces_clause v (extend M x rho) d
  | RF.DAnd d e => fun w rho =>
      rule_forces_clause w rho d /\ rule_forces_clause w rho e
  end) w rho.

(** Компиляция семантически верна: чистый образ формулы истинен в мире при
    оценке ровно тогда, когда истинна исходная расширенная формула. Для
    [GRule] сводка к [law_semantics] показывает, что запрос конъюнктивен, а
    закон действует как импликация с [n] типизированными связанными именами
    только в посылке и заключении; вложенные rule разбираются гипотезами
    индукции на соответствующих типах имён. *)
Theorem translate_semantics :
  (forall B (g : RF.goal B) (w : world M) (rho : valuation M B),
    forces_goal M w rho (translate_goal g) <-> rule_forces_goal w rho g) /\
  (forall B (d : RF.clause B) (w : world M) (rho : valuation M B),
    forces_clause M w rho (translate_clause d) <-> rule_forces_clause w rho d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p t w rho. reflexivity.
  - intros B a b w rho. reflexivity.
  - intros B w rho. reflexivity.
  - intros B w rho. reflexivity.
  - intros B a IHa b IHb w rho.
    cbn [translate_goal rule_forces_goal forces_goal].
    rewrite (IHa w rho), (IHb w rho). reflexivity.
  - intros B a IHa b IHb w rho.
    cbn [translate_goal rule_forces_goal forces_goal].
    rewrite (IHa w rho), (IHb w rho). reflexivity.
  - intros B a IHa w rho.
    cbn [translate_goal rule_forces_goal forces_goal]. split.
    + intros [x [Dx G]]. exists x; split; [exact Dx|].
      exact (proj1 (IHa w (extend M x rho)) G).
    + intros [x [Dx G]]. exists x; split; [exact Dx|].
      exact (proj2 (IHa w (extend M x rho)) G).
  - intros B a IHa w rho.
    cbn [translate_goal rule_forces_goal forces_goal]. split;
      intros H v x F Dx.
    + exact (proj1 (IHa v (extend M x rho)) (H v x F Dx)).
    + exact (proj2 (IHa v (extend M x rho)) (H v x F Dx)).
  - intros B d IHd a IHa w rho.
    cbn [translate_goal translate_clause rule_forces_goal rule_forces_clause
      forces_goal forces_clause]. split; intros H v F D.
    + exact (proj1 (IHa v rho) (H v F (proj2 (IHd v rho) D))).
    + exact (proj2 (IHa v rho) (H v F (proj1 (IHd v rho) D))).
  - intros B q IHq n a IHa d IHd k IHk w rho.
    cbn [translate_goal rule_forces_goal forces_goal].
    pose (HL := law_semantics B n (translate_goal a) (translate_clause d)).
    split.
    + intros [Q H]. split.
      * exact (proj1 (IHq w rho) Q).
      * intros v F L. apply (proj1 (IHk v rho)).
        apply H; [exact F|].
        apply (proj2 (HL v rho)).
        intros u f S Ds A0.
        exact (proj2 (IHd u (binders_valuation n f rho))
          (L u f S Ds (proj1 (IHa u (binders_valuation n f rho)) A0))).
    + intros [Q H]. split.
      * exact (proj2 (IHq w rho) Q).
      * intros v F L. apply (proj2 (IHk v rho)).
        apply H; [exact F|].
        intros u f S Ds RA.
        exact (proj1 (IHd u (binders_valuation n f rho))
          (proj1 (HL v rho) L u f S Ds
            (proj2 (IHa u (binders_valuation n f rho)) RA))).
  - intros B p t w rho. reflexivity.
  - intros B g IHg p t w rho.
    cbn [translate_goal translate_clause rule_forces_goal rule_forces_clause
      forces_clause]. split; intros H v F G.
    + exact (H v F (proj2 (IHg v rho) G)).
    + exact (H v F (proj1 (IHg v rho) G)).
  - intros B d IHd w rho.
    cbn [translate_clause rule_forces_clause forces_clause].
    split; intros H v x F Dx.
    + exact (proj1 (IHd v (extend M x rho)) (H v x F Dx)).
    + exact (proj2 (IHd v (extend M x rho)) (H v x F Dx)).
  - intros B d IHd e IHe w rho.
    cbn [translate_clause rule_forces_clause forces_clause].
    split; intros [D1 D2].
    + split; [exact (proj1 (IHd w rho) D1)|exact (proj1 (IHe w rho) D2)].
    + split; [exact (proj2 (IHd w rho) D1)|exact (proj2 (IHe w rho) D2)].
Qed.

End Semantics.
