From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Rule.RuleFormulas Rule.RuleGuard HM.Program.HMProgram.

(** * Синтаксическая часть инварианта лексического окружения HM

    Здесь доказываются свойства кодировки имён и поиска по индексу, а также
    элементарные свойства представления локальных связываний. Индекс
    выражения выбирает имя из списка; отдельный факт или схема [binding]
    связывает это жёсткое eigen-имя с типом. Связанные имена [BVar] и
    логические переменные [LVar] играют другие роли.
    Эти результаты не утверждают полноту поиска, существование главного ответа или
    семантическую независимость типизации от новых локальных предположений. *)

(** Код натурального индекса точно использует конструкторы программы HM. *)
Fixpoint hm_index (i : nat) : runtime_term :=
  match i with
  | 0 => hzero
  | S j => hsucc (hm_index j)
  end.

(** Код списка жёстких имён в том же порядке, что окружение программы. *)
Fixpoint hm_names (xs : list variable) : runtime_term :=
  match xs with
  | [] => hnil
  | x :: rest => hcons (EVar x) (hm_names rest)
  end.

(** Чисто синтаксическое отношение двух клауз поиска HM, без унификации. *)
Inductive hm_lookup_syntax : runtime_term -> runtime_term -> runtime_term ->
    Prop :=
| hm_lookup_here : forall x xs,
    hm_lookup_syntax hzero (hcons x xs) x
| hm_lookup_next : forall i x xs y,
    hm_lookup_syntax i xs y ->
    hm_lookup_syntax (hsucc i) (hcons x xs) y.

(** Поиск по закодированному списку совпадает с обычным [nth_error]. *)
Lemma hm_lookup_encoded_iff : forall xs i y,
    hm_lookup_syntax (hm_index i) (hm_names xs) y <->
    exists x, nth_error xs i = Some x /\ y = EVar x.
Proof.
  induction xs as [|x xs IH]; intros [|i] y; simpl.
  - split; intros H; [inversion H|destruct H as [? [H _]]; discriminate].
  - split; intros H; [inversion H|destruct H as [? [H _]]; discriminate].
  - split.
    + intros H; inversion H; subst. exists x; auto.
    + intros [z [H ->]]. inversion H; subst. constructor.
  - split.
    + intros H; inversion H; subst.
      apply IH in H4 as [z [Hnth ->]]. exists z; auto.
    + intros [z [Hnth ->]]. constructor. apply IH. exists z; auto.
Qed.

(** Найденное имя однозначно даже без предположения о различных ключах. *)
Lemma hm_lookup_encoded_unique : forall xs i y z,
    hm_lookup_syntax (hm_index i) (hm_names xs) y ->
    hm_lookup_syntax (hm_index i) (hm_names xs) z -> y = z.
Proof.
  intros xs i y z H K.
  apply hm_lookup_encoded_iff in H as [a [A ->]].
  apply hm_lookup_encoded_iff in K as [b [B ->]].
  rewrite A in B. inversion B. reflexivity.
Qed.

(** Новая голова не меняет результат поиска старого индекса со сдвигом. *)
Lemma hm_lookup_push : forall xs i x y,
    hm_lookup_syntax (hm_index i) (hm_names xs) y <->
    hm_lookup_syntax (hm_index (S i)) (hm_names (x :: xs)) y.
Proof.
  intros. repeat rewrite hm_lookup_encoded_iff. reflexivity.
Qed.

(** Среда содержит ровно идентификаторы eigen-имён своего стека. *)
Lemma hm_names_ids : forall xs,
    term_ids (hm_names xs) = map fst xs.
Proof.
  induction xs as [|x xs IH]; simpl; auto. rewrite IH. reflexivity.
Qed.

(** Подстановка логических переменных не меняет среду eigen-имён, в том
    числе при произвольных образах и уровнях переменных подстановки. *)
Lemma hm_names_instance : forall rho xs,
    instance rho (hm_names xs) = hm_names xs.
Proof.
  intros rho xs; induction xs as [|x xs IH]; simpl; auto.
  unfold hcons in *. simpl. rewrite IH. reflexivity.
Qed.

(** Старое окружение не содержит идентификатора нового имени, если тот
    свеж относительно идентификаторов всех имён старого окружения. *)
Lemma hm_names_fresh_id : forall xs (k : variable),
    ~ In (fst k) (map fst xs) -> ~ In (fst k) (term_ids (hm_names xs)).
Proof. intros xs k H. rewrite hm_names_ids. exact H. Qed.

(** Ослабление типа связанных имён для закрытого runtime-терма. *)
Definition hm_under_binder (t : runtime_term) : term (option Empty_set) :=
  RuleGuard.guard_rename_term (fun x : Empty_set => match x with end) t.

(** Подъём под связующее сохраняет все свободные логические переменные,
    поэтому переменные значения не становятся связанным параметром типа. *)
Lemma hm_under_binder_support : forall t,
    term_logical_support (hm_under_binder t) = term_logical_support t.
Proof.
  intros t; induction t as [x|x|x|n|a IHa b IHb];
    cbn [hm_under_binder RuleGuard.guard_rename_term term_logical_support];
    try reflexivity.
  unfold hm_under_binder in IHa, IHb. now rewrite IHa, IHb.
Qed.

(** Список eigen-имён не привносит логические переменные в закон. *)
Lemma hm_names_logical_support : forall xs,
    term_logical_support (hm_under_binder (hm_names xs)) = [].
Proof.
  intros xs. rewrite hm_under_binder_support.
  induction xs as [|x xs IH]; simpl; auto.
Qed.

(** Свободные логические переменные атома посылки закона в точности
    совпадают с переменными значения: переменная типа связана, а старое
    окружение содержит только eigen-имена. *)
Lemma hm_let_premise_support : forall value names,
    term_logical_support
      (args3 (hm_under_binder value)
        (hm_under_binder (hm_names names)) v0) =
    term_logical_support value.
Proof.
  intros. unfold args3, v0. simpl.
  rewrite hm_under_binder_support, hm_names_logical_support.
  now rewrite app_nil_r.
Qed.

(** Нерекурсивный чистый закон [let]: посылка типизирует значение в
    сохранённом старом окружении, а заключение связывает новое имя.
    Этот закон описывает исходную forward-формулу, а не доказательство её
    выводимости и не алгоритмически построенную схему после обобщения. *)
Definition hm_let_law (value : runtime_term) (old_names : list variable)
    (key : variable) : RF.clause Empty_set :=
  RF.DForall
    (RF.DImplies
      (typeof (hm_under_binder value) (hm_under_binder (hm_names old_names))
        v0)
      hm_binding (Con (EVar key) v0)).

(** Тело закона хранит переданную старую среду: определение не добавляет
    в неё ключ заключения. При этом ключ может уже встречаться в переданных
    значении или списке имён; его отсутствие здесь не предполагается. *)
Lemma hm_let_law_exact : forall value names key,
    hm_let_law value names key =
    RF.DForall
      (RF.DImplies
        (typeof (hm_under_binder value) (hm_under_binder (hm_names names))
          v0)
        hm_binding (Con (EVar key) v0)).
Proof. reflexivity. Qed.

(** Мономорфный факт либо универсальная схема для одного жёсткого ключа.
    Тип факта и тело схемы не ограничиваются красивыми кодами типов HM. *)
Inductive hm_local_binding : Type :=
| hm_mono : variable -> runtime_term -> hm_local_binding
| hm_poly : variable -> term (option Empty_set) -> hm_local_binding.

(** Ключ локальной записи независимо от её формы. *)
Definition hm_local_key (b : hm_local_binding) : variable :=
  match b with
  | hm_mono k _ | hm_poly k _ => k
  end.

(** Реальная клауза расширенного синтаксиса для локальной записи. *)
Definition hm_local_clause (b : hm_local_binding) : RF.clause Empty_set :=
  match b with
  | hm_mono k t => binding_fact (EVar k) t
  | hm_poly k t => RF.DForall (binding_fact (EVar k) t)
  end.

(** Замыкание локальной формулы не имеет свободных синтаксических имён. *)
Definition hm_local_closure (b : hm_local_binding) : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := hm_local_clause b;
     RF.closure_env := closed_environment |}.

(** Контекст содержит локальный стек и ровно девять исходных клауз. *)
Definition hm_lexical_context (bs : list hm_local_binding) : RF.context :=
  map hm_local_closure bs ++ hm_context.

(** Одному ключу соответствует ровно одна запись стека. *)
Definition hm_fresh_stack (bs : list hm_local_binding) : Prop :=
  NoDup (map hm_local_key bs).

(** Добавление записи с новым ключом сохраняет попарную различность. *)
Lemma hm_fresh_stack_push : forall b bs,
    hm_fresh_stack bs -> ~ In (hm_local_key b) (map hm_local_key bs) ->
    hm_fresh_stack (b :: bs).
Proof. unfold hm_fresh_stack; simpl; intros; constructor; assumption. Qed.

(** Одинаковые ключи двух записей корректного стека означают равные записи. *)
Lemma hm_fresh_stack_key_unique : forall bs b c,
    hm_fresh_stack bs -> In b bs -> In c bs ->
    hm_local_key b = hm_local_key c -> b = c.
Proof.
  intros bs. induction bs as [|a bs IH]; intros b c H B C E; simpl in *.
  - contradiction.
  - inversion H as [|? ? Fresh Tail]; subst.
    destruct B as [<-|B], C as [<-|C]; auto.
    + exfalso. apply Fresh. apply in_map_iff. exists c; auto.
    + exfalso. apply Fresh. apply in_map_iff. exists b; split; auto.
Qed.

(** Свежая запись не меняет множество записей со старым ключом. *)
Lemma hm_fresh_push_old_key : forall b bs k old,
    k <> hm_local_key b ->
    (In old (b :: bs) /\ hm_local_key old = k <->
     In old bs /\ hm_local_key old = k).
Proof.
  intros b bs k old H; simpl; split.
  - intros [[E|I] K]; [subst; contradiction|auto].
  - intros [I K]; auto.
Qed.
