From Stdlib Require Import List Arith Lia.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.PureSemantics Pure.Herbrand.PureHerbrandOpenCompleteness
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Rule.Search.RuleSearch Rule.Search.RuleSearchBridge Rule.RuleTranslation
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.Completeness.HMDeclarativeCompleteness
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  HM.Declarative.HMDeclarativeSubstitution HM.Declarative.Open.HMDeclarativeOpen.

(** * Открытый мост с жёсткими параметрами типа

    Имена декларативного монотипа кодируют тег, идентификатор и уровень.
    Тег различает логический и жёсткий лист даже при совпадении пары
    «идентификатор, уровень». Это интерпретация типов, а не дополнительный
    шаг унификации FOHH. Здесь лексический префикс пуст; различение
    двух сортов листьев затем используется и для предоставленных
    схем в [HMDeclarativeOpenContextKripke]. *)

(** Чётный идентификатор имени обозначает логический лист, нечётный —
    жёсткий. Уровень обоих листьев берётся из второй компоненты без изменений. *)
Definition hm_open_eigen_leaf (x : variable) : runtime_term :=
  let p := (Nat.div2 (fst x), snd x) in
  if Nat.odd (fst x) then Terms.EVar p else LVar p.

(** Код типа использует обычную грамматику HM и два сорта листьев. *)
Definition hm_open_eigen_encode_type (T : hm_type) : runtime_term :=
  Terms.instance hm_open_eigen_leaf (encode_type Cantor.of_nat T).

(** Восстановление логического листа из его чётного имени. *)
Lemma hm_open_eigen_leaf_logical : forall i l,
  hm_open_eigen_leaf (2 * i, l) = LVar (i, l).
Proof.
  intros i l. unfold hm_open_eigen_leaf. cbn [fst snd].
  rewrite Nat.odd_mul, Nat.div2_double. reflexivity.
Qed.

(** Восстановление жёсткого листа из его нечётного имени. *)
Lemma hm_open_eigen_leaf_rigid : forall i l,
  hm_open_eigen_leaf (S (2 * i), l) = Terms.EVar (i, l).
Proof.
  intros i l. unfold hm_open_eigen_leaf. cbn [fst snd].
  rewrite Nat.odd_succ, Nat.even_mul, Nat.div2_succ_double. reflexivity.
Qed.

(** Декларативное истолкование имени сохраняет область видимости. *)
Lemma hm_open_eigen_leaf_scoped : scoped_instance hm_open_eigen_leaf.
Proof.
  intros [i l]. unfold hm_open_eigen_leaf. simpl.
  destruct (Nat.odd i); apply Nat.le_refl.
Qed.

(** Эта интерпретация декларативного типа всегда даёт сортированный код. *)
Lemma hm_open_eigen_encode_sorted : forall T,
  hm_type_code (fun _ => True) (hm_open_eigen_encode_type T).
Proof.
  intros T. apply hm_type_code_instance.
  - apply encode_type_sorted.
  - intros [i l] _. unfold hm_open_eigen_leaf. simpl.
    destruct (Nat.odd i); constructor; exact I.
Qed.

(** Преобразование только для доказательств: старые логические и eigen-имена
    получают чётные и нечётные идентификаторы ниже удвоенной границы.
    Новые имена остаются в своём сорте и сдвигаются на старую границу. *)
Local Fixpoint hm_open_eigen_abstract {B} (base : nat) (t : term B) : term B :=
  match t with
  | LVar (i, l) =>
      LVar ((if i <? base then 2 * i else base + i), l)
  | Terms.EVar (i, l) =>
      if i <? base then LVar (S (2 * i), l) else Terms.EVar (base + i, l)
  | BVar b => BVar b
  | Cst c => Cst c
  | Con a b => Con (hm_open_eigen_abstract base a)
                   (hm_open_eigen_abstract base b)
  end.

(** Лексическое раскрытие коммутирует с абстрагированием. *)
Local Lemma hm_open_eigen_abstract_instantiate : forall B base
    (e : environment B) (t : term B),
  Terms.instantiate (fun b => hm_open_eigen_abstract base (e b))
    (hm_open_eigen_abstract base t) =
  hm_open_eigen_abstract base (Terms.instantiate e t).
Proof.
  intros B base e t. induction t;
    try (destruct v as [i l]; cbn [hm_open_eigen_abstract Terms.instantiate];
         destruct (i <? base); reflexivity).
  - reflexivity.
  - reflexivity.
  - simpl. now rewrite IHt1, IHt2.
Qed.

(** Абстракция согласована со свежим свидетелем всеобщей цели. *)
Local Lemma hm_open_eigen_abstract_fresh : forall base n l,
  base <= n ->
  hm_open_eigen_abstract (B := Empty_set) base (Terms.EVar (n, S l)) =
    Terms.EVar (base + n, S l).
Proof.
  intros base n l H. simpl.
  destruct (n <? base) eqn:C; [apply Nat.ltb_lt in C; lia|reflexivity].
Qed.

(** Подъём границы сохраняет корректность термов в формулах. *)
Local Lemma hm_open_eigen_abstract_formula_term_wf : forall B (t : term B)
    base n l,
  base <= n -> formula_term_wf n l t ->
  formula_term_wf (base + n) l (hm_open_eigen_abstract base t).
Proof.
  intros B t. induction t as [ [i j]|[i j]|x|c|a IHa b IHb];
    intros base n l Base W; simpl in *; try exact I.
  all: try (destruct (i <? base) eqn:C; simpl;
    [apply Nat.ltb_lt in C|apply Nat.ltb_ge in C]; lia).
  destruct W. auto.
Qed.

(** То же для термов, выбранных как свидетели. *)
Local Lemma hm_open_eigen_abstract_proof_term : forall base n l t,
  base <= n -> proof_term n l t ->
  proof_term (base + n) l (hm_open_eigen_abstract base t).
Proof.
  intros base n l t Base W. apply open_runtime_formula_wf_reverse.
  apply hm_open_eigen_abstract_formula_term_wf; [exact Base|].
  rewrite <- (lift_runtime_id t). now apply open_lift_runtime_wf.
Qed.

(** Перенос формул не изменяет связанных имён, логических связок и меток. *)
Local Fixpoint hm_open_eigen_abstract_goal {B} base (g : marked_goal B)
    : marked_goal B :=
  match g with
  | MGAtom p t => MGAtom p (hm_open_eigen_abstract base t)
  | MGEq a b => MGEq (hm_open_eigen_abstract base a)
                     (hm_open_eigen_abstract base b)
  | MGTrue => MGTrue
  | MGFalse => MGFalse
  | MGAnd tag a b => MGAnd tag (hm_open_eigen_abstract_goal base a)
                               (hm_open_eigen_abstract_goal base b)
  | MGOr a b => MGOr (hm_open_eigen_abstract_goal base a)
                     (hm_open_eigen_abstract_goal base b)
  | MGExists g => MGExists (hm_open_eigen_abstract_goal base g)
  | MGForall g => MGForall (hm_open_eigen_abstract_goal base g)
  | MGImplies d g => MGImplies (hm_open_eigen_abstract_clause base d)
                               (hm_open_eigen_abstract_goal base g)
  end
with hm_open_eigen_abstract_clause {B} base (d : marked_clause B)
    : marked_clause B :=
  match d with
  | MDAtom p t => MDAtom p (hm_open_eigen_abstract base t)
  | MDImplies g p t => MDImplies (hm_open_eigen_abstract_goal base g) p
                                 (hm_open_eigen_abstract base t)
  | MDForall d => MDForall (hm_open_eigen_abstract_clause base d)
  | MDAnd a b => MDAnd (hm_open_eigen_abstract_clause base a)
                       (hm_open_eigen_abstract_clause base b)
  end.

(** Замыкание переносится вместе со своими лексическими значениями. *)
Local Definition hm_open_eigen_abstract_closure base (d : marked_closure)
    : marked_closure :=
  {| marked_binders := marked_binders d;
     marked_body := hm_open_eigen_abstract_clause base (marked_body d);
     marked_env := fun b => hm_open_eigen_abstract base (marked_env d b) |}.

(** Взаимная корректность перенесённых целей и клауз. *)
Local Lemma hm_open_eigen_abstract_formulas_wf :
  (forall B (g : marked_goal B) base n l,
    base <= n -> goal_wf n l (erase_goal g) ->
    goal_wf (base + n) l (erase_goal (hm_open_eigen_abstract_goal base g))) /\
  (forall B (d : marked_clause B) base n l,
    base <= n -> clause_wf n l (erase_clause d) ->
    clause_wf (base + n) l
      (erase_clause (hm_open_eigen_abstract_clause base d))).
Proof.
  apply marked_formula_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using hm_open_eigen_abstract_formula_term_wf.
Qed.

(** Корректность сохранённых окружений переносится поточечно. *)
Local Lemma hm_open_eigen_abstract_environment_wf : forall B
    (e : environment B) base n l,
  base <= n -> environment_wf n l e ->
  environment_wf (base + n) l (fun b => hm_open_eigen_abstract base (e b)).
Proof.
  intros B e base n l Base W b.
  apply hm_open_eigen_abstract_proof_term; [exact Base|apply W].
Qed.

(** Корректность всего помеченного контекста переносится по замыканиям. *)
Local Lemma hm_open_eigen_abstract_context_wf : forall d base n l,
  base <= n -> context_wf n l (erase_context d) ->
  context_wf (base + n) l
    (erase_context (map (hm_open_eigen_abstract_closure base) d)).
Proof.
  intros d base n l Base W. unfold context_wf, erase_context in *.
  rewrite map_map. apply Forall_forall. intros c I.
  apply in_map_iff in I as [[B body env] [<- I]].
  apply Forall_forall with
    (x := erase_closure
      {| marked_binders := B; marked_body := body; marked_env := env |}) in W;
    [|now apply in_map].
  unfold closure_wf in *. simpl in *. destruct W as [Env Body]. split.
  - now apply hm_open_eigen_abstract_environment_wf.
  - now apply (proj2 hm_open_eigen_abstract_formulas_wf).
Qed.

(** Перенос рангового вывода. Свежий eigen-свидетель [GForall] остаётся
    eigen-именем при переходе к дочернему выводу, поскольку его идентификатор
    не принадлежит начальному диапазону. Высота и ранг не меняются. *)
Local Theorem hm_open_eigen_abstract_ranked :
  (forall h r n l d B (e : environment B) g,
    ranked_uniform h r n l d B e g ->
    forall base, base <= n ->
    ranked_uniform h r (base + n) l
      (map (hm_open_eigen_abstract_closure base) d) B
      (fun b => hm_open_eigen_abstract base (e b))
      (hm_open_eigen_abstract_goal base g)) /\
  (forall h r n l d B (e : environment B) c p t,
    ranked_uniform_back h r n l d B e c p t ->
    forall base, base <= n ->
    ranked_uniform_back h r (base + n) l
      (map (hm_open_eigen_abstract_closure base) d) B
      (fun b => hm_open_eigen_abstract base (e b))
      (hm_open_eigen_abstract_clause base c) p (hm_open_eigen_abstract base t)).
Proof.
  apply ranked_uniform_mutind; intros; simpl.
  - constructor.
  - apply RU_eq. now rewrite !hm_open_eigen_abstract_instantiate, e0.
  - apply RU_and; eauto.
  - apply RU_or_l; eauto.
  - apply RU_or_r; eauto.
  - eapply RU_exists with (t := hm_open_eigen_abstract base t).
    + now apply hm_open_eigen_abstract_proof_term.
    + eapply (proj1 ranked_uniform_pointwise_mutual).
      * exact (H base H0).
      * apply marked_context_pointwise_refl.
      * intros [b|]; reflexivity.
  - apply RU_forall.
    + now apply hm_open_eigen_abstract_context_wf.
    + now apply hm_open_eigen_abstract_environment_wf.
    + exact (proj1 hm_open_eigen_abstract_formulas_wf _ (MGForall g)
        base n l H0 g0).
    + rewrite <- Nat.add_succ_r.
      eapply (proj1 ranked_uniform_pointwise_mutual).
      * exact (H base ltac:(lia)).
      * apply marked_context_pointwise_refl.
      * intros [b|]; [reflexivity|]. cbn [extend_environment].
        now apply hm_open_eigen_abstract_fresh.
  - apply RU_implies. exact (H base H0).
  - eapply RU_atom with (c := hm_open_eigen_abstract_closure base c).
    + now apply in_map.
    + rewrite hm_open_eigen_abstract_instantiate. exact (H base H0).
  - apply RUB_fact. now rewrite hm_open_eigen_abstract_instantiate, e0.
  - apply RUB_rule.
    + now rewrite hm_open_eigen_abstract_instantiate, e0.
    + eauto.
  - apply RUB_and_l; eauto.
  - apply RUB_and_r; eauto.
  - eapply RUB_forall with (witness := hm_open_eigen_abstract base witness).
    + now apply hm_open_eigen_abstract_proof_term.
    + eapply (proj2 ranked_uniform_pointwise_mutual).
      * exact (H base H0).
      * apply marked_context_pointwise_refl.
      * intros [b|]; reflexivity.
Qed.

(** В коде программы встречаются только связанные имена, теги и пары.
    Абстрагирование не меняет ни одной клаузы, включая локальный закон
    в правиле [let]. Пустые окружения сравниваются поточечно. *)
Local Lemma hm_open_eigen_abstract_static_context : forall base,
  marked_context_pointwise
    (map (hm_open_eigen_abstract_closure base)
      (marked_translate_context hm_context))
    (marked_translate_context hm_context).
Proof.
  intros base.
  assert (Each : forall c, In c (marked_translate_context hm_context) ->
    marked_closure_pointwise (hm_open_eigen_abstract_closure base c) c).
  { intros c IC. cbn [hm_context hm_program marked_translate_context map] in IC.
    repeat destruct IC as [<-|IC]; try contradiction;
      constructor; intros []. }
  split.
  - intros c IC. apply in_map_iff in IC as [d [<- ID]].
    exists d; split; [exact ID|now apply Each].
  - intros c IC. exists (hm_open_eigen_abstract_closure base c).
    split; [now apply in_map|now apply Each].
Qed.

(** Абстрагирование не затрагивает код выражения: от него не требуется
    интерпретация ни логических, ни eigen-листьев. Синтаксическая переменная
    HM кодируется индексом де Брейна, а не свободным именем FOHH. *)
Local Lemma hm_open_eigen_abstract_expr : forall base E,
  hm_open_eigen_abstract base (encode_expr E) = encode_expr E.
Proof.
  intros base.
  assert (Index : forall i, hm_open_eigen_abstract base (hm_index i) =
    hm_index i).
  { induction i; simpl; [reflexivity|now rewrite IHi]. }
  induction E; simpl; now rewrite ?Index, ?IHE, ?IHE1, ?IHE2.
Qed.

(** Если все листья старые, абстракция отменяет интерпретацию тега.
    Равенство идентификатора и уровня без равенства тега недостаточно. *)
Local Lemma hm_open_eigen_abstract_leaf : forall base x,
  ids_below base (hm_open_eigen_leaf x) ->
  hm_open_eigen_abstract base (hm_open_eigen_leaf x) = LVar x.
Proof.
  intros base [i l]. unfold hm_open_eigen_leaf. cbn [fst snd].
  pose proof (Nat.div2_odd i) as ICode.
  destruct (Nat.odd i) eqn:Odd; intros Bound; simpl in *;
    specialize (Bound (Nat.div2 i) (or_introl eq_refl)).
  all: assert (C : (Nat.div2 i <? base) = true) by now apply Nat.ltb_lt.
  all: rewrite C; do 2 f_equal; lia.
Qed.

(** Отмена интерпретации распространяется на всю грамматику монотипов. *)
Local Lemma hm_open_eigen_abstract_encode : forall base T,
  ids_below base (hm_open_eigen_encode_type T) ->
  hm_open_eigen_abstract base (hm_open_eigen_encode_type T) =
    encode_type Cantor.of_nat T.
Proof.
  intros base T. unfold hm_open_eigen_encode_type.
  induction T; cbn [encode_type Terms.instance tarrow tpair
    hm_open_eigen_abstract]; intros Bound; try reflexivity.
  - now apply hm_open_eigen_abstract_leaf.
  - apply ids_below_pair in Bound as [_ Bound].
    apply ids_below_pair in Bound as [Left Right].
    now rewrite (IHT1 Left), (IHT2 Right).
  - apply ids_below_pair in Bound as [_ Bound].
    apply ids_below_pair in Bound as [Left Right].
    now rewrite (IHT1 Left), (IHT2 Right).
Qed.

(** Однозначность декларативного представления. Одинаковый лист всегда
    получает то же имя, а разные листья не могут быть отождествлены. *)
Lemma hm_open_eigen_encode_injective : forall T U,
  hm_open_eigen_encode_type T = hm_open_eigen_encode_type U -> T = U.
Proof.
  intros T U Code.
  set (base := open_ids_bound (term_ids (hm_open_eigen_encode_type T))).
  assert (Bound : ids_below base (hm_open_eigen_encode_type T)).
  { intros i I. now apply open_ids_bound_member. }
  apply (encode_type_injective Cantor.of_nat hm_open_names_injective).
  rewrite <- (hm_open_eigen_abstract_encode base T Bound).
  rewrite Code. rewrite hm_open_eigen_abstract_encode; [reflexivity|].
  now rewrite <- Code.
Qed.

(** Декодируются ровно типовые конструкторы и листья двух сортов.
    Повторяющиеся листья используют одно и то же каноническое имя. *)
Lemma hm_open_eigen_decode_type : forall t,
  hm_type_code (fun _ => True) t ->
  exists T, t = hm_open_eigen_encode_type T.
Proof.
  intros t Sort. induction Sort.
  - destruct x as [i l]. exists (TVar (Cantor.to_nat (2 * i, l))).
    cbn [hm_open_eigen_encode_type encode_type Terms.instance].
    rewrite Cantor.cancel_of_to. symmetry. apply hm_open_eigen_leaf_logical.
  - destruct x as [i l]. exists (TVar (Cantor.to_nat (S (2 * i), l))).
    cbn [hm_open_eigen_encode_type encode_type Terms.instance].
    rewrite Cantor.cancel_of_to. symmetry. apply hm_open_eigen_leaf_rigid.
  - exists TInt. reflexivity.
  - exists TBool. reflexivity.
  - destruct IHSort1 as [A ->], IHSort2 as [B ->].
    exists (TArrow A B). reflexivity.
  - destruct IHSort1 as [A ->], IHSort2 as [B ->].
    exists (TPair A B). reflexivity.
Qed.

(** Полнота декларативного отражения для обоих сортов параметров. Перенос
    применяется к доказательству уже подставленного запроса; он не меняет
    [rho], исходный запрос или контекст выполняемой программы. *)
Theorem hm_open_valid_declarative_eigen :
  forall e t E T level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.instance rho e = encode_expr E ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  open_solution_valid (RuleSearchBridge.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho ->
  hm_has_type [] E T.
Proof.
  intros e t E T level s rho Root Scoped Expr TypeEq Valid.
  destruct (hm_open_valid_ranked_instance e t level s rho Root Scoped Valid)
    as [bound [height [rank [_ D]]]].
  rewrite Expr, TypeEq in D.
  set (base := Nat.max bound
    (open_ids_bound (term_ids (hm_open_eigen_encode_type T)))).
  assert (Bound : ids_below base (hm_open_eigen_encode_type T)).
  { intros i I. apply Nat.lt_le_trans with
      (m := open_ids_bound (term_ids (hm_open_eigen_encode_type T))).
    - now apply open_ids_bound_member.
    - apply Nat.le_max_r. }
  pose proof (proj1 ranked_bound_mutual _ _ _ _ _ _ _ _ D base
    (Nat.le_max_l _ _)) as Raised.
  pose proof (proj1 hm_open_eigen_abstract_ranked _ _ _ _ _ _ _ _ Raised
    base (Nat.le_refl _)) as Abstract.
  cbn [hm_open_eigen_abstract_goal args3 hm_open_eigen_abstract hm_names hnil]
    in Abstract.
  rewrite hm_open_eigen_abstract_expr,
    (hm_open_eigen_abstract_encode base T Bound) in Abstract.
  apply (hm_declarative_uniform_complete [] E T Cantor.of_nat [] []
    (base + base) level height rank hm_open_names_injective
    (hm_decl_context_representation_nil Cantor.of_nat)).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Abstract| |intros []].
  apply hm_open_eigen_abstract_static_context.
Qed.

(** Корректность использует декларативную интерпретацию имён только после
    применения [rho]. В частности, [rho] не подставляет значения вместо
    eigen-параметров. Общезначимость квантифицирует их значения независимо
    от логических листьев, по всем допустимым оценкам всех миров и моделей. *)
Theorem hm_declarative_open_eigen_valid :
  forall e t E T level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.instance rho e = encode_expr E ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  hm_has_type [] E T ->
  open_solution_valid (RuleSearchBridge.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho.
Proof.
  intros e t E T level s rho Root Scoped Expr TypeEq Typ.
  eapply (hm_declarative_open_interpreted_valid e t E T Cantor.of_nat
    level s rho hm_open_eigen_leaf);
    eauto using hm_open_names_injective, hm_open_eigen_leaf_scoped.
Qed.

(** Одна scoped-подстановка одновременно заполняет логические дыры
    в выражении и в типе. Полученное выражение обязано иметь обычный
    код HM; eigen-имя в позиции выражения само по себе кода не образует.
    Жёсткие листья типа сохраняются и получают отдельные имена. *)
Definition hm_open_eigen_declarative_instance e t rho : Prop :=
  exists E T, Terms.instance rho e = encode_expr E /\
    Terms.instance rho t = hm_open_eigen_encode_type T /\ hm_has_type [] E T.

(** Для произвольных исходных шаблонов сортированная общезначимость
    и декларативная типизация экземпляра равносильны. Форма выражения
    извлекается из общезначимости, а не постулируется для eigen-листьев.
    В правой части требуется общезначимость секвенции при всех
    допустимых оценках Крипке, а не истинность для одного выбранного
    значения параметра. *)
Theorem hm_open_eigen_declarative_instance_iff_kripke :
  forall e t level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  (hm_open_eigen_declarative_instance e t rho <->
    hm_type_code (fun _ => True) (Terms.instance rho t) /\
    open_solution_valid (RuleSearchBridge.translate_context hm_context)
      closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho).
Proof.
  intros e t level s rho Root Scoped. split.
  - intros [E [T [Expr [TypeEq Typ]]]]. split.
    + rewrite TypeEq. apply hm_open_eigen_encode_sorted.
    + eapply hm_declarative_open_eigen_valid; eassumption.
  - intros [Sort Valid].
    destruct (hm_open_valid_expression e t level s rho Root Scoped Valid)
      as [E Expr].
    destruct (hm_open_eigen_decode_type _ Sort) as [T TypeEq].
    exists E, T. repeat split; try assumption.
    eapply hm_open_valid_declarative_eigen; eassumption.
Qed.

(** Среди моделей начального хранилища тот же экземпляр представлен
    в каждом исполнении неизменённого исходного запроса. Отдельная
    проверка сорта не ослабляет полноту представления ответов FOHH. *)
Theorem hm_open_eigen_declarative_instance_iff_answer :
  forall e t level s (N : store_normalizes (store s)) rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  (hm_open_eigen_declarative_instance e t rho <->
    hm_type_code (fun _ => True) (Terms.instance rho t) /\
    forall tr,
      RuleSearch.executes
        (RuleSearch.RRunning
          (RuleSearch.RLeaf hm_context closed_environment level
            (hm_query e t) s)) tr ->
      exists out, in_stream (RuleSearch.RAnswer out) tr /\
        represents_below (next_id s) rho out).
Proof.
  intros e t level s N rho Root Scoped Model.
  rewrite (hm_open_eigen_declarative_instance_iff_kripke e t level s rho
    Root Scoped).
  now rewrite (hm_open_answer_equivalence e t level s N rho
    Root Scoped Model).
Qed.

(** * Значения жёстких параметров

    Сначала вычисляется экземпляр по [rho]; её область действия — только
    логические дыры. Затем ещё оставшиеся листья типа интерпретируются.
    Выбор значения eigen-параметра на этом втором шаге не является
    логической подстановкой FOHH и не может изменить исходное выражение. *)

(** Две независимые HM-оценки выбирают значение имени по его тегу. *)
Definition hm_open_eigen_name_value
    (logical eigen : variable -> hm_type) (n : nat) : hm_type :=
  let x := Cantor.of_nat n in
  let p := (Nat.div2 (fst x), snd x) in
  if Nat.odd (fst x) then eigen p else logical p.

(** Оценка монотипа, сохраняющая все его конструкторы. Одинаковые листья
    используют одно значение, даже в разных подтермах. *)
Fixpoint hm_open_eigen_eval_type (logical eigen : variable -> hm_type)
    (T : hm_type) : hm_type :=
  match T with
  | TVar n => hm_open_eigen_name_value logical eigen n
  | TInt => TInt
  | TBool => TBool
  | TArrow A B => TArrow (hm_open_eigen_eval_type logical eigen A)
                         (hm_open_eigen_eval_type logical eigen B)
  | TPair A B => TPair (hm_open_eigen_eval_type logical eigen A)
                       (hm_open_eigen_eval_type logical eigen B)
  end.

(** Для реализации произвольной оценки достаточно конечного списка
    свободных имён данного монотипа. *)
Local Lemma hm_open_eigen_eval_finite : forall logical eigen T xs,
  (forall n, In n (type_fv T) -> In n xs) ->
  type_subst (map (fun n => (n, hm_open_eigen_name_value logical eigen n)) xs)
    T = hm_open_eigen_eval_type logical eigen T.
Proof.
  intros logical eigen T. induction T; intros xs Incl; simpl in *;
    try reflexivity.
  - rewrite (hm_decl_lookup_renamed_map xs (fun x => x)
      (hm_open_eigen_name_value logical eigen) n); auto.
  - rewrite IHT1, IHT2; auto using in_or_app.
  - rewrite IHT1, IHT2; auto using in_or_app.
Qed.

(** Существует общая символическая HM-оценка: она возвращает собственное
    каноническое имя каждого листа, не смешивая два сорта. *)
Local Lemma hm_open_eigen_eval_generic : forall T,
  hm_open_eigen_eval_type
    (fun x => TVar (Cantor.to_nat (2 * fst x, snd x)))
    (fun x => TVar (Cantor.to_nat (S (2 * fst x), snd x))) T = T.
Proof.
  induction T; cbn [hm_open_eigen_eval_type]; try reflexivity;
    try (now rewrite IHT1, IHT2).
  unfold hm_open_eigen_name_value.
  destruct (Cantor.of_nat n) as [i l] eqn:Code. cbn [fst snd].
  pose proof (Nat.div2_odd i) as ICode.
  pose proof (Cantor.cancel_to_of n) as N.
  rewrite Code in N. rewrite <- N; clear N.
  destruct (Nat.odd i); simpl in ICode; do 3 f_equal; lia.
Qed.

(** Общая типизация допускает независимо выбранные произвольные HM-типы
    для обоих сортов листьев. Обратно, квантор по всем HM-оценкам включает
    общую символическую оценку. Это обоснование не переносится автоматически
    на ограниченное семейство, например только на закрытые оценки. *)
Theorem hm_open_eigen_typing_iff_all_type_values : forall E T,
  hm_has_type [] E T <->
  forall logical eigen,
    hm_has_type [] E (hm_open_eigen_eval_type logical eigen T).
Proof.
  intros E T. split.
  - intros Typ logical eigen.
    rewrite <- (hm_open_eigen_eval_finite logical eigen T (type_fv T))
      by auto.
    eapply (hm_typing_type_subst [] E T); [intros s []|exact Typ].
  - intros All.
    pose proof (All
      (fun x => TVar (Cantor.to_nat (2 * fst x, snd x)))
      (fun x => TVar (Cantor.to_nat (S (2 * fst x), snd x)))) as Generic.
    now rewrite hm_open_eigen_eval_generic in Generic.
Qed.

(** Две формулировки универсальности для сортированного экземпляра:
    типизация при всех независимых HM-оценках и общезначимость исходного
    запроса при всех допустимых оценках Крипке после применения [rho].
    Значения в моделях Крипке не обязаны быть синтаксическими HM-типами;
    эквивалентность доказывается через общую декларативную типизацию. *)
Theorem hm_open_eigen_kripke_iff_all_type_values :
  forall e t E T level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.instance rho e = encode_expr E ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  (open_solution_valid (RuleSearchBridge.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho <->
   forall logical eigen,
     hm_has_type [] E (hm_open_eigen_eval_type logical eigen T)).
Proof.
  intros e t E T level s rho Root Scoped Expr TypeEq.
  rewrite <- hm_open_eigen_typing_iff_all_type_values.
  split; eauto using hm_open_valid_declarative_eigen,
    hm_declarative_open_eigen_valid.
Qed.
