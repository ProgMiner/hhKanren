From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationTermination
  Streams Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchOpenCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Reduction.RuleReductionAnswerCoverage.

(** * Мост от Rule-поиска к чистому выводу: обычный фрагмент

    Файл состоит из двух слоёв. Первый — синтаксическая симуляция Rule-LTS
    чистым LTS на фрагменте без конструкции [GRule]: перевод данных поиска,
    симуляция одного перехода, перенос достижимости и перенос ответа.
    Второй — семантический мост: перенос денотации ответа, подключение уже
    доказанного покрытия [RuleReductionAnswerCoverage.open_answer_coverage] и явное
    узкое обязательство [derive_forward_sound] для недоказанного случая
    [GRule]/[derive] с доказанной точкой его использования.

    Первый слой отделяет ту часть моста «Rule-поиск → чистый вывод», которая
    не зависит от [GRule] и от свойств производного шага
    [RulePreparationDerive]. Данные поиска (контекст, продолжение, дерево)
    переводятся структурной
    компиляцией [RuleTranslation], и доказывается, что КАЖДЫЙ переход
    Rule-LTS, не входящий в конструкцию [GRule] и не возобновляющий её
    производную программную формулу, является образом некоторого перехода
    чистого LTS.
    Метки согласованы стиранием [erase_label]: [RTick], [RDeadEnd] и
    [RPrepareReject] переходят в [Tick], а [RAnswer s] — в [Answer s].

    Перевод определён только на фрагменте без [GRule]: лист обязан иметь
    контекст и цель без [GRule] (предикаты [grule_free_context] и
    [grule_free_goal]), а произведение — свободные от [GRule] контекст и
    цель своего продолжения. Поэтому узлы [RPrepare] и [RRuleProduct] не
    переводятся вовсе, а вход в [GRule] невозможен: у листа с целью
    [GRule] тест свободы даёт [false]. Это честная граница моста: сложный
    случай [GRule]/[derive] здесь не предполагается доказанным, а явно
    выносится за пределы перевода [translate_tree].

    Перевод — вычислимая функция [translate_tree], а не индуктивное
    отношение: у конструкторов [RS.RLeaf]/[RS.RBackchain] неявный параметр
    [B] входит в типы аргументов, и обращение отношения при конкретном
    индексе порождает гетерогенные равенства [existT], неупотребимые без
    аксиом равенства доказательств. Симуляция одного шага [translate_step] —
    главный технический результат файла; из неё выводятся перенос
    достижимости [translate_reaches] и перенос ответа
    [translate_answer_step]. *)

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module PS := PureSearch.
Module PI := PureSearchInvariants.

(** ** Фрагмент формул без конструкции [GRule]

    Свобода от [GRule] определяется ВЫЧИСЛИМЫМ взаимным тестом по цели и
    программной формуле: [GRule] запрещена, все прочие конструкторы требуют
    свободы подформул. Импликация добавляет требование свободы программной
    формулы, поскольку она может быть выбрана при обратном выводе и породить
    лист с её телом. Вычислимость нужна переводу дерева: он возвращает
    [option], и на несвободной формуле обязан вернуть [None], чтобы
    невозможность симуляции входа в [GRule] была видна вычислением, а не
    обращением отношения при конкретном индексе.

    Пропозициональные сокращения [grule_free_goal] и [grule_free_clause]
    равны «тест вернул [true]»; это те же условия, что нужны теоремам о
    мосте. *)

Fixpoint grule_free_b_goal {B} (g : RF.goal B) : bool :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => true
  | RF.GAnd a b | RF.GOr a b =>
      andb (grule_free_b_goal a) (grule_free_b_goal b)
  | RF.GExists a | RF.GForall a => grule_free_b_goal a
  | RF.GImplies d a =>
      andb (grule_free_b_clause d) (grule_free_b_goal a)
  | RF.GRule _ _ _ _ _ => false
  end
with grule_free_b_clause {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom _ _ => true
  | RF.DImplies g _ _ => grule_free_b_goal g
  | RF.DForall a => grule_free_b_clause a
  | RF.DAnd a b => andb (grule_free_b_clause a) (grule_free_b_clause b)
  end.

(** Свобода цели означает, что тест вернул [true]. *)
Definition grule_free_goal {B} (g : RF.goal B) : Prop :=
  grule_free_b_goal g = true.

(** Свобода программной формулы означает, что тест вернул [true]. *)
Definition grule_free_clause {B} (d : RF.clause B) : Prop :=
  grule_free_b_clause d = true.

(** Контекст свободен от [GRule], когда свободна каждая его программная
    формула. Окружения замыканий не проверяются: они состоят из
    runtime-термов и не содержат формул. *)
Definition grule_free_b_context (d : RF.context) : bool :=
  forallb (fun c => grule_free_b_clause (RF.closure_clause c)) d.

(** Свобода контекста означает, что тест вернул [true]. *)
Definition grule_free_context (d : RF.context) : Prop :=
  grule_free_b_context d = true.

(** Голова непустого свободного контекста свободна. *)
Lemma grule_free_context_head : forall (c : RF.closure) rest,
    grule_free_context (c :: rest) ->
    grule_free_clause (RF.closure_clause c).
Proof.
  intros c rest H. unfold grule_free_context, grule_free_b_context in H.
  simpl in H. apply andb_true_iff in H. exact (proj1 H).
Qed.

(** Хвост свободного контекста свободен. *)
Lemma grule_free_context_tail : forall (c : RF.closure) rest,
    grule_free_context (c :: rest) -> grule_free_context rest.
Proof.
  intros c rest H. unfold grule_free_context, grule_free_b_context in *.
  simpl in H. apply andb_true_iff in H. exact (proj2 H).
Qed.

(** Свободное замыкание и свободный хвост дают свободный контекст. *)
Lemma grule_free_context_cons : forall (c : RF.closure) rest,
    grule_free_clause (RF.closure_clause c) ->
    grule_free_context rest -> grule_free_context (c :: rest).
Proof.
  intros c rest Hc Hr. unfold grule_free_context, grule_free_b_context in *.
  simpl. apply andb_true_iff. split; assumption.
Qed.

(** ** Перевод данных поиска

    Замыкание переводится по своей программной формуле; тип связанных имён
    и лексическое окружение сохраняются буквально. Контекст переводится
    поэлементно, продолжение — по сохранённой цели; все прочие поля
    (контекст, окружение, уровень) общие для обоих синтаксисов. *)

Definition translate_closure (c : RF.closure) : PureFormulas.closure :=
  {| PureFormulas.closure_binders := RF.closure_binders c;
     PureFormulas.closure_clause := RT.translate_clause (RF.closure_clause c);
     PureFormulas.closure_env := RF.closure_env c |}.

(** Контекст переводится поточечно. *)
Definition translate_context (d : RF.context) : PureFormulas.context :=
  map translate_closure d.

(** ** Непустота обычного фрагмента

    Вложенный чистый фрагмент [RuleFormulas.embed_goal]/[embed_clause]
    свободен от [GRule], а его перевод возвращает исходную чистую формулу.
    Поэтому гипотезы обычного фрагмента не пусты: любая чистая программа,
    записанная через вложение, попадает в область действия моста, и на ней
    перевод образа — тождество. *)

(** Вложение чистого замыкания в расширенный синтаксис. *)
Definition embed_closure (c : PureFormulas.closure) : RF.closure :=
  {| RF.closure_binders := PureFormulas.closure_binders c;
     RF.closure_clause := RF.embed_clause (PureFormulas.closure_clause c);
     RF.closure_env := PureFormulas.closure_env c |}.

(** Вложенная чистая формула свободна от [GRule]. *)
Lemma grule_free_embed :
  (forall B (g : PureFormulas.goal B), grule_free_goal (RF.embed_goal g)) /\
  (forall B (d : PureFormulas.clause B),
      grule_free_clause (RF.embed_clause d)).
Proof.
  apply PureFormulas.formula_mutual_ind.
  - intros B p t. reflexivity.
  - intros B a b. reflexivity.
  - intros B. reflexivity.
  - intros B. reflexivity.
  - intros B a H b H0. unfold grule_free_goal in *.
    simpl. apply andb_true_iff. split; assumption.
  - intros B a H b H0. unfold grule_free_goal in *.
    simpl. apply andb_true_iff. split; assumption.
  - intros B a H. unfold grule_free_goal in *. simpl. exact H.
  - intros B a H. unfold grule_free_goal in *. simpl. exact H.
  - intros B d Hd a Ha. unfold grule_free_goal, grule_free_clause in *.
    simpl. apply andb_true_iff. split; assumption.
  - intros B p t. reflexivity.
  - intros B g Hg p t. unfold grule_free_clause, grule_free_goal in *.
    simpl. exact Hg.
  - intros B d Hd. unfold grule_free_clause in *. simpl. exact Hd.
  - intros B d Hd e He. unfold grule_free_clause in *.
    simpl. apply andb_true_iff. split; assumption.
Qed.

(** Перевод вложенного замыкания возвращает исходное чистое замыкание. *)
Lemma translate_embed_closure : forall (c : PureFormulas.closure),
  translate_closure (embed_closure c) = c.
Proof.
  intros [B cl env].
  unfold translate_closure, embed_closure. simpl.
  rewrite (proj2 RT.translate_embed B cl). reflexivity.
Qed.

(** Перевод контекста из вложенных замыканий — тождество. *)
Lemma translate_context_embed : forall (d : PureFormulas.context),
  translate_context (map embed_closure d) = d.
Proof.
  intros d. induction d as [|c rest IH]; simpl.
  - reflexivity.
  - rewrite translate_embed_closure, IH. reflexivity.
Qed.

(** Контекст из вложенных чистых замыканий свободен от [GRule]. *)
Lemma grule_free_context_embed : forall (d : PureFormulas.context),
  grule_free_context (map embed_closure d).
Proof.
  intros d. induction d as [|c rest IH].
  - reflexivity.
  - simpl. apply grule_free_context_cons.
    + exact (proj2 grule_free_embed (PureFormulas.closure_binders c)
        (PureFormulas.closure_clause c)).
    + exact IH.
Qed.

(** Продолжение обычного произведения переводится покомпонентно. *)
Definition translate_continuation (k : RS.continuation) : PS.continuation :=
  {| PS.cont_context := translate_context (RS.rcont_context k);
     PS.cont_binders := RS.rcont_binders k;
     PS.cont_env := RS.rcont_env k;
     PS.cont_level := RS.rcont_level k;
     PS.cont_goal := RT.translate_goal (RS.rcont_goal k) |}.

(** Метка Rule-поиска стирается в метку чистого поиска: конечный тупик и
    отказ подготовки — это внутренние такты чистого поиска. *)
Definition erase_label (l : RS.label) : PS.label :=
  match l with
  | RS.RTick => PS.Tick
  | RS.RDeadEnd => PS.Tick
  | RS.RPrepareReject => PS.Tick
  | RS.RAnswer s => PS.Answer s
  end.

(** Неответная метка стирается ровно в [Tick]. *)
Lemma erase_nonanswer : forall (l : RS.label),
    (match l with RS.RAnswer _ => False | _ => True end) ->
    erase_label l = PS.Tick.
Proof.
  intros [| |s|] H; simpl in *; try reflexivity; destruct H.
Qed.

(** ** Вычислимый образ дерева

    [translate_tree] переводит дерево Rule-поиска в дерево чистого поиска и
    возвращает [None] вне обычного фрагмента: у листа должны быть свободны
    цель и контекст, у выбора — оба контекста, у обратного вывода — контекст
    и выбранная формула, у произведения — контекст и цель продолжения. Узлы
    [RPrepare] и [RRuleProduct] образа не имеют. Функция вычислима, поэтому
    её значения на конкретных деревьях получаются [simpl], а не обращением
    индуктивного отношения при конкретном индексе. Это существенно: у
    [RS.RLeaf]/[RS.RBackchain] неявный параметр [B] входит в типы аргументов,
    и [inversion] по такому отношению порождает гетерогенные равенства
    [existT], неупотребимые без аксиом равенства доказательств. *)

Fixpoint translate_tree (t : RS.search_tree) : option PS.search_tree :=
  match t with
  | RS.RLeaf ctx env level g s =>
      if grule_free_b_context ctx
      then if grule_free_b_goal g
           then Some (PS.Leaf (translate_context ctx) env level
                        (RT.translate_goal g) s)
           else None
      else None
  | RS.RSelect ctx rest level p target s =>
      if grule_free_b_context ctx
      then if grule_free_b_context rest
           then Some (PS.Select (translate_context ctx)
                        (translate_context rest) level p target s)
           else None
      else None
  | RS.RBackchain ctx env level d p target s =>
      if grule_free_b_context ctx
      then if grule_free_b_clause d
           then Some (PS.Backchain (translate_context ctx) env level
                        (RT.translate_clause d) p target s)
           else None
      else None
  | RS.RPrepare _ _ _ _ _ _ _ _ _ => None
  | RS.RSum a b =>
      match translate_tree a with
      | Some a' => match translate_tree b with
                   | Some b' => Some (PS.Sum a' b')
                   | None => None
                   end
      | None => None
      end
  | RS.RProduct a k =>
      if grule_free_b_context (RS.rcont_context k)
      then if grule_free_b_goal (RS.rcont_goal k)
           then match translate_tree a with
                | Some a' => Some (PS.Product a'
                                     (translate_continuation k))
                | None => None
                end
           else None
      else None
  | RS.RRuleProduct _ _ => None
  end.

(** Конфигурации согласованы, если остановки соответствуют друг другу, а
    живая Rule-конфигурация переводится в живую чистую. *)
Definition translate_configuration (c : RS.configuration)
    (d : PS.configuration) : Prop :=
  match c, d with
  | RS.RStop, PS.Stop => True
  | RS.RRunning t, PS.Running p => translate_tree t = Some p
  | _, _ => False
  end.

(** Лист обычного фрагмента переводится в соответствующий чистый лист. *)
Lemma translate_tree_leaf : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s,
  grule_free_context ctx -> grule_free_goal g ->
  translate_tree (RS.RLeaf ctx env level g s) =
    Some (PS.Leaf (translate_context ctx) env level (RT.translate_goal g) s).
Proof.
  intros B ctx env level g s Fc Fg.
  unfold grule_free_context, grule_free_goal in *.
  simpl. rewrite Fc, Fg. reflexivity.
Qed.

(** Обращение перевода листа: успех даёт свободу контекста и цели и
    однозначность образа. *)
Lemma translate_tree_leaf_inv : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s p,
  translate_tree (RS.RLeaf ctx env level g s) = Some p ->
  grule_free_context ctx /\ grule_free_goal g /\
  p = PS.Leaf (translate_context ctx) env level (RT.translate_goal g) s.
Proof.
  intros B ctx env level g s p Htr.
  unfold grule_free_context, grule_free_goal.
  simpl in Htr.
  destruct (grule_free_b_context ctx) eqn:E1; [|simpl in Htr; discriminate].
  destruct (grule_free_b_goal g) eqn:E2; [|simpl in Htr; discriminate].
  simpl in Htr. injection Htr as Ep. subst p. auto.
Qed.

(** Выбор обычного фрагмента переводится в чистый выбор. *)
Lemma translate_tree_select : forall (ctx rest : RF.context) level p target s,
  grule_free_context ctx -> grule_free_context rest ->
  translate_tree (RS.RSelect ctx rest level p target s) =
    Some (PS.Select (translate_context ctx) (translate_context rest)
      level p target s).
Proof.
  intros ctx rest level p target s Fc Fr.
  unfold grule_free_context in *.
  simpl. rewrite Fc, Fr. reflexivity.
Qed.

(** Обращение перевода выбора. *)
Lemma translate_tree_select_inv : forall (ctx rest : RF.context)
    level p target s q,
  translate_tree (RS.RSelect ctx rest level p target s) = Some q ->
  grule_free_context ctx /\ grule_free_context rest /\
  q = PS.Select (translate_context ctx) (translate_context rest)
        level p target s.
Proof.
  intros ctx rest level p target s q Htr.
  unfold grule_free_context.
  simpl in Htr.
  destruct (grule_free_b_context ctx) eqn:E1; [|simpl in Htr; discriminate].
  destruct (grule_free_b_context rest) eqn:E2; [|simpl in Htr; discriminate].
  simpl in Htr. injection Htr as Ep. subst q. auto.
Qed.

(** Обратный вывод обычного фрагмента переводится в чистый. *)
Lemma translate_tree_backchain : forall B (ctx : RF.context)
    (env : environment B) level (d : RF.clause B) p target s,
  grule_free_context ctx -> grule_free_clause d ->
  translate_tree (RS.RBackchain ctx env level d p target s) =
    Some (PS.Backchain (translate_context ctx) env level
      (RT.translate_clause d) p target s).
Proof.
  intros B ctx env level d p target s Fc Fd.
  unfold grule_free_context, grule_free_clause in *.
  simpl. rewrite Fc, Fd. reflexivity.
Qed.

(** Обращение перевода обратного вывода. *)
Lemma translate_tree_backchain_inv : forall B (ctx : RF.context)
    (env : environment B) level (d : RF.clause B) p target s q,
  translate_tree (RS.RBackchain ctx env level d p target s) = Some q ->
  grule_free_context ctx /\ grule_free_clause d /\
  q = PS.Backchain (translate_context ctx) env level
        (RT.translate_clause d) p target s.
Proof.
  intros B ctx env level d p target s q Htr.
  unfold grule_free_context, grule_free_clause.
  simpl in Htr.
  destruct (grule_free_b_context ctx) eqn:E1; [|simpl in Htr; discriminate].
  destruct (grule_free_b_clause d) eqn:E2; [|simpl in Htr; discriminate].
  simpl in Htr. injection Htr as Ep. subst q. auto.
Qed.

(** Возобновление продолжения переводится, если свободны его контекст и
    цель. *)
Lemma translate_tree_resume : forall (k : RS.continuation) s,
  grule_free_context (RS.rcont_context k) ->
  grule_free_goal (RS.rcont_goal k) ->
  translate_tree (RS.resume k s) =
    Some (PS.resume (translate_continuation k) s).
Proof.
  intros k s Fc Fg. unfold RS.resume, PS.resume, translate_continuation.
  simpl. apply translate_tree_leaf; assumption.
Qed.


(** ** Сумма обычного фрагмента переводится в чистую. *)
Lemma translate_tree_sum : forall (a : RS.search_tree) a'
    (b : RS.search_tree) b',
  translate_tree a = Some a' -> translate_tree b = Some b' ->
  translate_tree (RS.RSum a b) = Some (PS.Sum a' b').
Proof.
  intros a a' b b' Ha Hb.
  simpl. rewrite Ha, Hb. reflexivity.
Qed.

(** ** Произведение обычного фрагмента переводится в чистое. *)
Lemma translate_tree_product : forall (a : RS.search_tree) a'
    (k : RS.continuation),
  translate_tree a = Some a' ->
  grule_free_context (RS.rcont_context k) ->
  grule_free_goal (RS.rcont_goal k) ->
  translate_tree (RS.RProduct a k) =
    Some (PS.Product a' (translate_continuation k)).
Proof.
  intros a a' k Ha Fc Fg.
  unfold grule_free_context, grule_free_goal in *.
  simpl. rewrite Fc, Fg, Ha. reflexivity.
Qed.

(** ** Симуляция одного перехода

    Для каждого перехода Rule-LTS, допустимого на дереве обычного
    фрагмента, существует переход чистого LTS из образа. Метка стирается, а
    преемники снова согласованы. Случаи входа в [GRule], подготовки и
    возобновления с производной программной формулой невозможны: их
    деревья не переводятся ([translate_tree] возвращает [None]). *)

Lemma translate_step : forall (t : RS.search_tree) (p : PS.search_tree)
    (l : RS.label) (next : RS.configuration),
  translate_tree t = Some p -> RS.step t l next ->
  exists l', exists next',
    PS.step p l' next' /\ erase_label l = l' /\
    translate_configuration next next'.
Proof.
  intros t p l next H S; revert p H.
  induction S; intros im Htr.
  - (* Step_true *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    exists (PS.Answer s), PS.Stop. split.
    + apply PS.Step_true.
    + split; [reflexivity|simpl; exact I].
  - (* Step_false *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + apply PS.Step_false.
    + split; [reflexivity|simpl; exact I].
  - (* Step_eq_success *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    exists (PS.Answer s'), PS.Stop. split.
    + eapply PS.Step_eq_success; eauto.
    + split; [reflexivity|simpl; exact I].
  - (* Step_eq_failure *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + eapply PS.Step_eq_failure; eauto.
    + split; [reflexivity|simpl; exact I].
  - (* Step_or *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    unfold grule_free_goal in Fg. simpl in Fg.
    apply andb_true_iff in Fg. destruct Fg as [Fa Fb].
    exists PS.Tick, (PS.Running (PS.Sum
      (PS.Leaf (translate_context ctx) env level (RT.translate_goal a) s)
      (PS.Leaf (translate_context ctx) env level (RT.translate_goal b) s))). split.
    + apply PS.Step_or.
    + split; [reflexivity|]. apply translate_tree_sum.
      * apply translate_tree_leaf; assumption.
      * apply translate_tree_leaf; assumption.
  - (* Step_and *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    unfold grule_free_goal in Fg. simpl in Fg.
    apply andb_true_iff in Fg. destruct Fg as [Fa Fb].
    exists PS.Tick, (PS.Running (PS.Product
      (PS.Leaf (translate_context ctx) env level (RT.translate_goal a) s)
      (translate_continuation
        {| RS.rcont_context := ctx; RS.rcont_binders := B;
           RS.rcont_env := env; RS.rcont_level := level;
           RS.rcont_goal := b |}))). split.
    + apply PS.Step_and.
    + split; [reflexivity|]. apply translate_tree_product.
      * apply translate_tree_leaf; assumption.
      * exact Fc.
      * exact Fb.
  - (* Step_exists *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    unfold grule_free_goal in Fg. simpl in Fg.
    exists PS.Tick, (PS.Running (PS.Leaf (translate_context ctx)
      (extend_environment (fst (fresh level s)) env) level
      (RT.translate_goal g) (snd (fresh level s)))). split.
    + apply PS.Step_exists.
    + split; [reflexivity|]. apply translate_tree_leaf; assumption.
  - (* Step_forall *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    unfold grule_free_goal in Fg. simpl in Fg.
    exists PS.Tick, (PS.Running (PS.Leaf (translate_context ctx)
      (extend_environment (EVar (next_id s, S level)) env) (S level)
      (RT.translate_goal g)
      {| store := store s; next_id := S (next_id s) |})). split.
    + apply PS.Step_forall.
    + split; [reflexivity|]. apply translate_tree_leaf; assumption.
  - (* Step_implies *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    unfold grule_free_goal in Fg. simpl in Fg.
    apply andb_true_iff in Fg. destruct Fg as [FCc FGg].
    exists PS.Tick, (PS.Running (PS.Leaf
      (translate_context ({| RF.closure_binders := B; RF.closure_clause := d;
                            RF.closure_env := env |} :: ctx))
      env level (RT.translate_goal g) s)). split.
    + apply PS.Step_implies.
    + split; [reflexivity|]. apply translate_tree_leaf.
      * apply grule_free_context_cons; [exact FCc|exact Fc].
      * exact FGg.
  - (* Step_atom *)
    apply translate_tree_leaf_inv in Htr. destruct Htr as [Fc [Fg Ep]]. subst im.
    exists PS.Tick, (PS.Running (PS.Select (translate_context ctx)
      (translate_context ctx) level p t' s)). split.
    + eapply PS.Step_atom; eauto.
    + split; [reflexivity|]. apply translate_tree_select; assumption.
  - (* Step_rule_enter: цель GRule не переводится *)
    assert (E : translate_tree (RS.RLeaf ctx env level
      (RF.GRule q n a d k) s) = None).
    { simpl. destruct (grule_free_b_context ctx); reflexivity. }
    rewrite E in Htr. discriminate Htr.
  - (* Step_prepare_success: у RPrepare нет перевода *)
    assert (E : translate_tree (RS.RPrepare ctx env level q n a d k s) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
  - (* Step_prepare_reject: у RPrepare нет перевода *)
    assert (E : translate_tree (RS.RPrepare ctx env level q n a d k s) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
  - (* Step_select_nil *)
    apply translate_tree_select_inv in Htr. destruct Htr as [Fc [Fr Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + apply PS.Step_select_nil.
    + split; [reflexivity|simpl; exact I].
  - (* Step_select_cons *)
    apply translate_tree_select_inv in Htr. destruct Htr as [Fc [Fr Ep]]. subst im.
    pose proof (grule_free_context_head _ _ Fr) as Fd.
    pose proof (grule_free_context_tail _ _ Fr) as Fr'.
    exists PS.Tick, (PS.Running (PS.Sum
      (PS.Backchain (translate_context ctx) env level
        (RT.translate_clause d) p t s)
      (PS.Select (translate_context ctx) (translate_context rest)
        level p t s))). split.
    + apply PS.Step_select_cons.
    + split; [reflexivity|]. apply translate_tree_sum.
      * apply translate_tree_backchain; assumption.
      * apply translate_tree_select; assumption.
  - (* Step_back_and *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    unfold grule_free_clause in Fd. simpl in Fd.
    apply andb_true_iff in Fd. destruct Fd as [Fa Fb].
    exists PS.Tick, (PS.Running (PS.Sum
      (PS.Backchain (translate_context ctx) env level
        (RT.translate_clause a) p t s)
      (PS.Backchain (translate_context ctx) env level
        (RT.translate_clause b) p t s))). split.
    + apply PS.Step_back_and.
    + split; [reflexivity|]. apply translate_tree_sum.
      * apply translate_tree_backchain; assumption.
      * apply translate_tree_backchain; assumption.
  - (* Step_back_forall *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    unfold grule_free_clause in Fd. simpl in Fd.
    exists PS.Tick, (PS.Running (PS.Backchain (translate_context ctx)
      (extend_environment (fst (fresh level s)) env) level
      (RT.translate_clause d) p t (snd (fresh level s)))). split.
    + apply PS.Step_back_forall.
    + split; [reflexivity|]. apply translate_tree_backchain; assumption.
  - (* Step_back_atom_other *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + now apply PS.Step_back_atom_other.
    + split; [reflexivity|simpl; exact I].
  - (* Step_back_atom_success *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    exists (PS.Answer s'), PS.Stop. split.
    + eapply PS.Step_back_atom_success; eauto.
    + split; [reflexivity|simpl; exact I].
  - (* Step_back_atom_failure *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + eapply PS.Step_back_atom_failure; eauto.
    + split; [reflexivity|simpl; exact I].
  - (* Step_back_implies_other *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + now apply PS.Step_back_implies_other.
    + split; [reflexivity|simpl; exact I].
  - (* Step_back_implies_success *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    unfold grule_free_clause in Fd. simpl in Fd.
    exists PS.Tick, (PS.Running (PS.Leaf (translate_context ctx)
      env level (RT.translate_goal body) s')). split.
    + eapply PS.Step_back_implies_success; eauto.
    + split; [reflexivity|]. apply translate_tree_leaf; assumption.
  - (* Step_back_implies_failure *)
    apply translate_tree_backchain_inv in Htr. destruct Htr as [Fc [Fd Ep]]. subst im.
    exists PS.Tick, PS.Stop. split.
    + eapply PS.Step_back_implies_failure; eauto.
    + split; [reflexivity|simpl; exact I].
  - (* Step_sum_stop *)
    simpl in Htr.
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    destruct (translate_tree right) as [rp|] eqn:ER;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    destruct next' as [|r].
    + exists l', (PS.Running rp). split.
      * now apply PS.Step_sum_stop.
      * split; [exact Erase|simpl; exact ER].
    + simpl in IC. destruct IC.
  - (* Step_sum_more *)
    simpl in Htr.
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    destruct (translate_tree right) as [rp|] eqn:ER;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    destruct next' as [|lp'].
    + simpl in IC. destruct IC.
    + simpl in IC.
      exists l', (PS.Running (PS.Sum rp lp')). split.
      * now apply PS.Step_sum_more.
      * split; [exact Erase|]. apply translate_tree_sum; assumption.
  - (* Step_product_nonanswer_stop *)
    simpl in Htr.
    destruct (grule_free_b_context (RS.rcont_context k)) eqn:E1;
      [|simpl in Htr; discriminate].
    destruct (grule_free_b_goal (RS.rcont_goal k)) eqn:E2;
      [|simpl in Htr; discriminate].
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    assert (Et : erase_label l = PS.Tick).
    { apply erase_nonanswer.
      destruct l; simpl in *; try exact I; tauto. }
    rewrite <- Erase in PStep. rewrite Et in PStep.
    destruct next' as [|r].
    + exists PS.Tick, PS.Stop. split.
      * apply PS.Step_product_tick_stop. exact PStep.
      * split; [reflexivity|simpl; exact I].
    + simpl in IC. destruct IC.
  - (* Step_product_nonanswer_more *)
    simpl in Htr.
    destruct (grule_free_b_context (RS.rcont_context k)) eqn:E1;
      [|simpl in Htr; discriminate].
    destruct (grule_free_b_goal (RS.rcont_goal k)) eqn:E2;
      [|simpl in Htr; discriminate].
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    assert (Et : erase_label l = PS.Tick).
    { apply erase_nonanswer.
      destruct l; simpl in *; try exact I; tauto. }
    rewrite <- Erase in PStep. rewrite Et in PStep.
    destruct next' as [|lp'].
    + simpl in IC. destruct IC.
    + simpl in IC.
      exists PS.Tick, (PS.Running (PS.Product lp'
        (translate_continuation k))). split.
      * apply PS.Step_product_tick_more. exact PStep.
      * split; [reflexivity|]. apply translate_tree_product; assumption.
  - (* Step_product_answer_stop *)
    simpl in Htr.
    destruct (grule_free_b_context (RS.rcont_context k)) eqn:E1;
      [|simpl in Htr; discriminate].
    destruct (grule_free_b_goal (RS.rcont_goal k)) eqn:E2;
      [|simpl in Htr; discriminate].
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    assert (Et : erase_label (RS.RAnswer s) = PS.Answer s)
      by reflexivity.
    rewrite <- Erase in PStep. rewrite Et in PStep.
    destruct next' as [|r].
    + exists PS.Tick, (PS.Running
        (PS.resume (translate_continuation k) s)). split.
      * apply PS.Step_product_answer_stop. exact PStep.
      * split; [reflexivity|]. apply translate_tree_resume; assumption.
    + simpl in IC. destruct IC.
  - (* Step_product_answer_more *)
    simpl in Htr.
    destruct (grule_free_b_context (RS.rcont_context k)) eqn:E1;
      [|simpl in Htr; discriminate].
    destruct (grule_free_b_goal (RS.rcont_goal k)) eqn:E2;
      [|simpl in Htr; discriminate].
    destruct (translate_tree left) as [lp|] eqn:EL;
      [|simpl in Htr; discriminate].
    simpl in Htr. injection Htr as Ep. subst im.
    destruct (IHS lp eq_refl) as [l' [next' [PStep [Erase IC]]]].
    assert (Et : erase_label (RS.RAnswer s) = PS.Answer s)
      by reflexivity.
    rewrite <- Erase in PStep. rewrite Et in PStep.
    destruct next' as [|lp'].
    + simpl in IC. destruct IC.
    + simpl in IC.
      exists PS.Tick, (PS.Running (PS.Sum
        (PS.resume (translate_continuation k) s)
        (PS.Product lp' (translate_continuation k)))). split.
      * apply PS.Step_product_answer_more. exact PStep.
      * split; [reflexivity|]. apply translate_tree_sum.
        -- apply translate_tree_resume; assumption.
        -- apply translate_tree_product; assumption.
  - (* Step_rule_product_nonanswer_stop *)
    assert (E : translate_tree (RS.RRuleProduct left k) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
  - (* Step_rule_product_nonanswer_more *)
    assert (E : translate_tree (RS.RRuleProduct left k) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
  - (* Step_rule_product_answer_stop *)
    assert (E : translate_tree (RS.RRuleProduct left k) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
  - (* Step_rule_product_answer_more *)
    assert (E : translate_tree (RS.RRuleProduct left k) = None)
      by reflexivity.
    rewrite E in Htr. discriminate Htr.
Qed.

(** ** Перенос достижимости

    Цепочка обычных переходов Rule-поиска переводится в цепочку чистого
    поиска из образа. Доказательство индукцией по конечной достижимости
    использует только [translate_step]; в смешанных случаях остановки и
    продолжения согласованность конфигураций даёт противоречие. *)

Lemma translate_reaches : forall (t u : RS.search_tree)
    (p : PS.search_tree),
  translate_tree t = Some p -> RS.tree_reaches t u ->
  exists q, PI.tree_reaches p q /\ translate_tree u = Some q.
Proof.
  intros t u p Htr R; revert p Htr.
  induction R as [t|t l u v S R IH]; intros p Htr.
  - exists p; split; [apply PI.Reaches_refl|exact Htr].
  - destruct (translate_step t p l (RS.RRunning u) Htr S)
      as [l' [next' [PStep [Erase IC]]]].
    destruct next' as [|q].
    + simpl in IC. destruct IC.
    + simpl in IC.
      destruct (IH q IC) as [r [Rq HU]].
      exists r; split; [|exact HU].
      eapply PI.Reaches_step; [exact PStep|exact Rq].
Qed.

(** ** Перенос ответа

    Ответ [RAnswer out], выданный после достижимого префикса, появляется в
    чистом поиске как ответ [Answer out] на том же состоянии. Преемник
    чистого ответа не обязан быть [Stop] (ответ может быть выдан левой
    ветвью суммы), поэтому переносится и согласованность преемников. *)

Lemma translate_answer_step : forall (t u : RS.search_tree)
    (p : PS.search_tree) (out : state) (next : RS.configuration),
  translate_tree t = Some p -> RS.tree_reaches t u ->
  RS.step u (RS.RAnswer out) next ->
  exists q, exists next',
    PI.tree_reaches p q /\ PS.step q (PS.Answer out) next' /\
    translate_configuration next next'.
Proof.
  intros t u p out next Htr R S.
  destruct (translate_reaches t u p Htr R) as [q [Rq HU]].
  destruct (translate_step u q (RS.RAnswer out) next HU S)
    as [l' [next' [PStep [Erase IC]]]].
  assert (Ea : erase_label (RS.RAnswer out) = PS.Answer out)
    by reflexivity.
  rewrite <- Erase in PStep. rewrite Ea in PStep.
  exists q, next'. split; [exact Rq|]. split; assumption.
Qed.

(** ** Перенос корректности листа

    Корректность состояния и контекста совпадает по определению; перевод
    цели и программных формул сохраняет корректность в обе стороны
    ([RuleTranslation.translate_wf]). *)

(** Корректность состояния задана в обоих файлах одинаково. *)
Lemma rule_state_wf_pure : forall s,
  RS.state_wf s -> PI.state_wf s.
Proof.
  intros s H. unfold RS.state_wf, PI.state_wf in *. exact H.
Qed.

(** Перевод замыкания сохраняет его корректность. *)
Lemma translate_closure_wf : forall bound level (c : RF.closure),
  RF.closure_wf bound level c ->
  PureFormulas.closure_wf bound level (translate_closure c).
Proof.
  intros bound level c [EW CW]. split.
  - exact EW.
  - exact (proj2 ((proj2 RT.translate_wf) (RF.closure_binders c)
      (RF.closure_clause c) bound level) CW).
Qed.

(** Перевод контекста сохраняет его корректность. *)
Lemma translate_context_wf : forall bound level (d : RF.context),
  RF.context_wf bound level d ->
  PureFormulas.context_wf bound level (translate_context d).
Proof.
  intros bound level d. induction d as [|c rest IH]; intros H.
  - constructor.
  - simpl. unfold RF.context_wf in H. simpl in H.
    inversion H as [|? ? Hc Hr]; subst. constructor.
    + exact (translate_closure_wf bound level c Hc).
    + exact (IH Hr).
Qed.

(** Локальная корректность листа переносится на его образ. *)
Lemma rule_leaf_wf_translate : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s,
  RS.leaf_wf ctx env level g s ->
  PI.leaf_wf (translate_context ctx) env level (RT.translate_goal g) s.
Proof.
  intros B ctx env level g s [SW [CW [EW GW]]].
  unfold PI.leaf_wf. split.
  - exact (rule_state_wf_pure s SW).
  - split.
    + exact (translate_context_wf (next_id s) level ctx CW).
    + split; [exact EW|].
      exact (proj2 ((proj1 RT.translate_wf) B g (next_id s) level) GW).
Qed.

(** ** Денотация ответа обычной траектории

    Ответ Rule-поиска на траектории без входа в [GRule] наследует денотацию
    листа переведённой цели: [PureSearchSoundness.leaf_answer_sound]
    применяется к чистому образу. Это и есть перенос «Rule-ответ →
    денотация чистого вывода» на обычном фрагменте. *)

Theorem rule_ordinary_answer_denotation : forall (M : kripke_model) B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B) s
    u out next,
  RS.leaf_wf ctx env level g s ->
  grule_free_context ctx -> grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  PureSearchSoundness.leaf_denotation M (translate_context ctx) env
    (RT.translate_goal g) s out.
Proof.
  intros M B ctx env level g s u out next W FC FG R S.
  pose proof (translate_tree_leaf B ctx env level g s FC FG) as Ht.
  destruct (translate_answer_step (RS.RLeaf ctx env level g s) u
    (PS.Leaf (translate_context ctx) env level (RT.translate_goal g) s)
    out next Ht R S) as [q [next' [Rq [Sq IC]]]].
  exact (proj2 (PureSearchSoundness.leaf_answer_sound M B
    (translate_context ctx) env level (RT.translate_goal g) s q out next'
    (rule_leaf_wf_translate B ctx env level g s W) Rq Sq)).
Qed.

(** Следствие для вложенной чистой программы: перевод образа совпадает с
    исходной чистой целью, поэтому ответ Rule-поиска наследует денотацию
    именно этой чистой цели, без какого-либо перевода. *)
Theorem rule_embedded_answer_denotation : forall (M : kripke_model) B
    (ctx : PureFormulas.context) (env : environment B) level
    (g : PureFormulas.goal B) s u out next,
  RS.leaf_wf (map embed_closure ctx) env level (RF.embed_goal g) s ->
  RS.tree_reaches
    (RS.RLeaf (map embed_closure ctx) env level (RF.embed_goal g) s) u ->
  RS.step u (RS.RAnswer out) next ->
  PureSearchSoundness.leaf_denotation M ctx env g s out.
Proof.
  intros M B ctx env level g s u out next W R S.
  pose proof (rule_ordinary_answer_denotation M B (map embed_closure ctx)
    env level (RF.embed_goal g) s u out next W
    (grule_free_context_embed ctx) (proj1 grule_free_embed B g) R S) as H.
  rewrite translate_context_embed in H.
  rewrite (proj1 RT.translate_embed B g) in H.
  exact H.
Qed.

(** ** Подключение готового покрытия

    [RuleReductionAnswerCoverage.open_answer_coverage] уже доказано для чистой
    секвенции: из общезначимости преобразованной секвенции в каноническом
    решении Rule-ответа и любого исполнения чистого листа оно даёт один
    чистый ответ, покрывающий все scoped-модели хранилища Rule-ответа на
    исходной границе. Здесь эта теорема применяется к переведённому листу:
    от Rule-стороны требуется только [RS.leaf_wf] и корректность хранилища
    Rule-ответа, а семантическая общезначимость преобразованной секвенции
    остаётся ЯВНОЙ гипотезой ([open_solution_valid]), как и в исходной
    теореме. Это не скрытая аксиома, а условие применимости покрытия;
    замыкание его из денотации ответа потребовало бы отдельного моста
    «подстановка решения ↔ допустимая оценка», которого в базе пока нет. *)

Theorem rule_ordinary_answer_coverage : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s rule_out
    (S : store_normalizes (store rule_out)) tr sigma,
  RS.leaf_wf ctx env level g s ->
  scoped_store (store rule_out) ->
  sigma = normal_substitution (store rule_out) S ->
  scoped_instance sigma ->
  store_model sigma (store s) ->
  open_solution_valid (translate_context ctx) env
    (RT.translate_goal g) sigma ->
  PS.executes (PS.Running (PS.Leaf (translate_context ctx) env level
    (RT.translate_goal g) s)) tr ->
  exists pure_out,
    in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho ->
       store_model rho (store rule_out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s rule_out S tr sigma W Scoped Esigma
    SC M Valid Ex.
  subst sigma.
  exact (RuleReductionAnswerCoverage.open_answer_coverage B (translate_context ctx)
    env level (RT.translate_goal g) s rule_out S tr
    (rule_leaf_wf_translate B ctx env level g s W) Scoped SC M Valid Ex).
Qed.

(** Если исполнение чистого листа не предъявлено, оно строится по
    структурной корректности переведённого листа. *)
Corollary rule_ordinary_answer_coverage_exists : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s rule_out
    (S : store_normalizes (store rule_out)) sigma,
  RS.leaf_wf ctx env level g s ->
  scoped_store (store rule_out) ->
  sigma = normal_substitution (store rule_out) S ->
  scoped_instance sigma ->
  store_model sigma (store s) ->
  open_solution_valid (translate_context ctx) env
    (RT.translate_goal g) sigma ->
  exists tr, exists pure_out,
    in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho ->
       store_model rho (store rule_out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s rule_out S sigma W Scoped Esigma SC M Valid.
  destruct (PureSearchFairness.structural_execution_exists
    (PS.Leaf (translate_context ctx) env level (RT.translate_goal g) s)
    (next_id s)
    (PI.leaf_structural_initial (translate_context ctx) env level
      (RT.translate_goal g) s
      (rule_leaf_wf_translate B ctx env level g s W))) as [tr Ex].
  exists tr. eapply rule_ordinary_answer_coverage; eauto.
Qed.

(** Покрытие для вложенной чистой программы: условия формулируются прямо
    для чистой секвенции, а Rule-сторона отвечает только за корректность
    своего листа. *)
Corollary rule_embedded_answer_coverage : forall B
    (ctx : PureFormulas.context) (env : environment B) level
    (g : PureFormulas.goal B) s rule_out
    (S : store_normalizes (store rule_out)) sigma,
  RS.leaf_wf (map embed_closure ctx) env level (RF.embed_goal g) s ->
  scoped_store (store rule_out) ->
  sigma = normal_substitution (store rule_out) S ->
  scoped_instance sigma ->
  store_model sigma (store s) ->
  open_solution_valid ctx env g sigma ->
  exists tr, exists pure_out,
    in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho ->
       store_model rho (store rule_out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s rule_out S sigma W Scoped Esigma SC M Valid.
  eapply rule_ordinary_answer_coverage_exists.
  - exact W.
  - exact Scoped.
  - exact Esigma.
  - exact SC.
  - exact M.
  - rewrite translate_context_embed, (proj1 RT.translate_embed B g).
    exact Valid.
Qed.

(** ** Узкое обязательство для [GRule]/[derive]

    Сложный случай — единственный шаг, у которого нет чистого образа:
    после ответа запроса [q] Rule-поиск добавляет в контекст производную
    программную формулу [derive_ctx ...] и продолжает цель [k]. Декларативное
    чтение [rule] (ilps91 §3.1) требует, чтобы эта формула была следствием закона
    [∀X. GX ⇒ DX] в силу решённого запроса. Ниже сформулирована попытка
    локального семантического утверждения; она не
    предполагает ни корректности всего поиска, ни завершения, ни того, что
    сама производная программная формула устроена каким-либо конкретным образом.

    Гипотезы обязательства:

    - [prepare ... = Some ...] — успешная подготовка Rule-шага;
    - закон [law n a d] истинен в каждом мире при каждой оценке
      [environment_valuation rho env], где модель реализует хранилище
      ответа запроса; это в точности компонент денотации [GRule];
    - открытая посылка [a'] истинна в тех же моделях. Сама по себе эта
      гипотеза не выражает перенос решённого запроса через [σX]: нужны
      дополнительные условия согласования и свежести;
    - [S'] — сертификат нормализуемости хранилища ответа, нужный
      вычислимой [derive_ctx].

    Заключение требует истинности производной программной формулы в каждой
    мире при каждой указанной оценке, реализующей хранилище. Из этого
    требования условно выводится истинность расширенного контекста
    ([derive_context_forcing]). Однако само обязательство ложно для модели
    из [tests.RuleForwardSoundExamples.derive_forward_sound_counterexample]: состояние
    ответа не обязано быть фактическим ответом поиска и сохранять свежесть.
    Контрпример не опровергает более сильную теорему с предпосылками о
    действительном ответе. *)

Definition derive_forward_sound (M : kripke_model) : Prop :=
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_clause M w (environment_valuation M rho env)
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_goal M w (environment_valuation M rho env)
        (RT.translate_goal a')) ->
  forall w (rho : valuation M Empty_set),
    Kripke.valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RD.derive_ctx s' S' env q a' d' vs sigma ctx)).

(** ** Точка использования обязательства

    Если обязательство выполнено, то добавление производной программной
    формулы к переведённому контексту сохраняет истинность контекста в мире:
    голова нового контекста истинна по обязательству, хвост — по
    предположению. Именно этот шаг нужен индукции корректности при
    возобновлении продолжения
    [resume_rule]; никаких других следствий из [derive] здесь не
    используется. *)

Lemma derive_context_forcing : forall (M : kripke_model)
    (Obl : derive_forward_sound M) B (ctx : RF.context)
    (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_clause M w (environment_valuation M rho env)
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_goal M w (environment_valuation M rho env)
        (RT.translate_goal a')) ->
  forall w (rho : valuation M Empty_set),
    Kripke.valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_context M w rho (translate_context ctx) ->
    forces_context M w rho
      (translate_context
        ({| RF.closure_binders := B;
            RF.closure_clause :=
              RD.derive_ctx s' S' env q a' d' vs sigma ctx;
            RF.closure_env := env |} :: ctx)).
Proof.
  intros M Obl B ctx env level q n a d k s S s_mid vs a' d' sigma s' S'
    Prepared Law Premise w rho V Real Ctx.
  simpl. constructor.
  - change (forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RD.derive_ctx s' S' env q a' d' vs sigma ctx))).
    exact (Obl B ctx env level q n a d k s S s_mid vs a' d' sigma s' S'
      Prepared Law Premise w rho V Real).
  - exact Ctx.
Qed.

(** ** Что осталось за границей моста

    Доказанная часть образует полную композицию для обычного фрагмента:
    симуляция одного перехода, перенос достижимости и ответа, денотация
    ответа и подключение условного покрытия. Предположенное здесь
    [derive_forward_sound] опровергнуто в [RulePreparationForwardSound]; условная
    [derive_context_forcing] не превращает его в доказанную корректность.
    Индуктивная денотация узлов [RPrepare]/[RRuleProduct] в этом файле
    также не строится: у этих узлов нет чистого образа.

    Поэтому общая корректность Rule-поиска здесь НЕ объявляется
    доказанной. [rule_ordinary_answer_denotation] касается траектории
    обычного фрагмента; [rule_ordinary_answer_coverage] имеет отдельные
    семантические предпосылки и не требует наличия Rule-траектории. *)
