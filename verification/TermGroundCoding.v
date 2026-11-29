From Stdlib Require Import Arith Lia.
Require Import Terms TermBinders.

(** * Кодирование термов без логических переменных

    Отсутствие логических переменных можно обеспечить двумя способами.
    Замена на одну константу устраняет их без сохранения различий;
    кодирование в eigen-имена сохраняет различия и позволяет восстановить
    исходные термы в заданных границах. В обоих случаях речь идёт лишь об
    отсутствии [LVar], а не о замкнутости терма. *)

(** Чётные идентификаторы кодируют логические переменные, нечётные —
    eigen-переменные; уровень не изменяется ни в одном пространстве имён. *)
Definition open_code_logical (x : variable) : variable :=
  (2 * fst x, snd x).

(** Код eigen-переменной отличен от всех кодов логических переменных. *)
Definition open_code_eigen (x : variable) : variable :=
  (S (2 * fst x), snd x).

(** Коды двух пространств имён не пересекаются; в каждом пространстве
    кодирование инъективно и сохраняет уровень. *)
Lemma open_codes_injective :
    (forall x y, open_code_logical x = open_code_logical y -> x = y) /\
    (forall x y, open_code_eigen x = open_code_eigen y -> x = y) /\
    (forall x y, open_code_logical x <> open_code_eigen y) /\
    (forall x, snd (open_code_logical x) = snd x /\
               snd (open_code_eigen x) = snd x).
Proof.
  repeat split; intros [i k] [j l] H;
    unfold open_code_logical, open_code_eigen in *; simpl in *;
    inversion H; subst; f_equal; lia.
Qed.

(** Термы без свободных логических переменных; связанные и eigen-переменные
    разрешены. Это условие не требует замкнутости терма. *)
Fixpoint herbrand_no_logical {B} (t : term B) : Prop :=
  match t with
  | LVar _ => False
  | Con a b => herbrand_no_logical a /\ herbrand_no_logical b
  | _ => True
  end.

(** Одновременная подстановка одной и той же константы вместо каждой
    логической переменной не затрагивает связанные и eigen-переменные. *)
Fixpoint herbrand_ground_term {B} (t : term B) : term B :=
  match t with
  | LVar _ => Cst 0
  | EVar x => EVar x
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (herbrand_ground_term a) (herbrand_ground_term b)
  end.

(** Ground-кодирование двух пространств свободных имён eigen-переменными;
    функции выбираются отдельно, поэтому совпадения контролируются явно. *)
Fixpoint open_encode_term {B} (fl fe : variable -> variable) (t : term B)
    : term B :=
  match t with
  | LVar x => EVar (fl x)
  | EVar x => EVar (fe x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (open_encode_term fl fe a) (open_encode_term fl fe b)
  end.

(** Eigen-имя с уровнем не выше [level] декодируется по чётности
    идентификатора. У имени более высокого уровня, введённого при спуске
    под квантор, вычитается сдвиг [n]; имя остаётся eigen-переменной. *)
Definition open_decode_eigen n level (x : variable) : runtime_term :=
  if snd x <=? level then
    if Nat.even (fst x) then LVar (Nat.div2 (fst x), snd x)
    else EVar (Nat.div2 (fst x), snd x)
  else EVar (fst x - n, snd x).

(** Декодирование сохраняет конструкторы и связанные переменные; логические
    переменные в произвольных внутренних свидетелях заменяются константой.
    Кодированные термы не содержат таких переменных. *)
Fixpoint open_decode_term {B} n level (t : term B) : term B :=
  match t with
  | LVar _ => Cst 0
  | EVar x => lift_runtime (open_decode_eigen n level x)
  | BVar b => BVar b
  | Cst c => Cst c
  | Con a b => Con (open_decode_term n level a) (open_decode_term n level b)
  end.

(** Подстановка не создаёт свободных логических имён. *)
Lemma herbrand_ground_no_logical : forall B (t : term B),
    herbrand_no_logical (herbrand_ground_term t).
Proof.
  intros B t; induction t; simpl; auto.
Qed.

(** Неподвижный относительно ground-подстановки терм не содержит
    свободных логических имён. *)
Lemma herbrand_ground_fixed_no_logical : forall B (t : term B),
    herbrand_ground_term t = t -> herbrand_no_logical t.
Proof.
  intros B t E. rewrite <- E. apply herbrand_ground_no_logical.
Qed.

(** Раскрытие связанных имён коммутирует с одновременной подстановкой:
    окружение также преобразуется поточечно. *)
Lemma herbrand_ground_instantiate : forall B (t : term B) e,
    instantiate (fun x => herbrand_ground_term (e x))
      (herbrand_ground_term t) = herbrand_ground_term (instantiate e t).
Proof.
  intros B t; induction t; intros e; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Подстановка сохраняет ограничения идентификаторов и уровней свидетеля:
    логическое имя удаляется, а все остальные имена остаются прежними. *)
Lemma herbrand_ground_proof_term : forall t n l,
    proof_term n l t -> proof_term n l (herbrand_ground_term t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n l [I S]; simpl in *.
  - split; [unfold ids_below; simpl; intuition|constructor].
  - split; assumption.
  - destruct x.
  - split; assumption.
  - apply ids_below_pair in I as [A B]. destruct S as [C D].
    destruct (IH n l (conj A C)) as [A' C'].
    destruct (IH' n l (conj B D)) as [B' D'].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Кодированный терм не содержит логических переменных. *)
Lemma open_encode_term_ground : forall B (t : term B) fl fe,
    herbrand_no_logical (open_encode_term fl fe t).
Proof. intros B t; induction t; simpl; auto. Qed.

(** На исходных допустимых именах обратное преобразование различает два
    пространства имён и не меняет уровни. *)
Lemma open_decode_code_names : forall n level x,
    snd x <= level ->
    open_decode_eigen n level (open_code_logical x) = LVar x /\
    open_decode_eigen n level (open_code_eigen x) = EVar x.
Proof.
  intros n level [i k] K. unfold open_decode_eigen, open_code_logical,
    open_code_eigen; cbn [fst snd].
  rewrite (proj2 (Nat.leb_le k level) K), Nat.even_even, Nat.div2_double.
  replace (S (2 * i)) with (2 * i + 1) by lia.
  rewrite Nat.even_odd.
  replace (2 * i + 1) with (S (2 * i)) by lia.
  rewrite Nat.div2_succ_double. auto.
Qed.

(** Eigen-переменная, выделяемая на глубине [depth] после кодирования,
    декодируется в eigen-переменную той же глубины исходного счётчика. *)
Lemma open_decode_fresh_eigen : forall n level depth,
    open_decode_eigen n level (2 * n + depth, S (level + depth)) =
      EVar (n + depth, S (level + depth)).
Proof.
  intros n level depth. unfold open_decode_eigen; cbn [fst snd].
  assert (E : (S (level + depth) <=? level) = false)
    by (apply Nat.leb_gt; lia).
  rewrite E. f_equal; f_equal; lia.
Qed.

(** Вложение runtime-терма коммутирует с его декодированием. *)
Lemma open_decode_lift_runtime : forall B t n level,
    @open_decode_term B n level (lift_runtime t) =
    lift_runtime (open_decode_term n level t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH']; intros n level;
    simpl; try reflexivity.
  - unfold open_decode_eigen.
    destruct (snd x <=? level); [destruct (Nat.even (fst x))|]; reflexivity.
  - destruct x.
  - now rewrite IH, IH'.
Qed.

(** Декодирование коммутирует с раскрытием терма в декодированном
    окружении; это сохраняет все равенства и совместное использование имён. *)
Lemma open_decode_term_instantiate : forall B (t : term B) e n level,
    instantiate (fun b => open_decode_term n level (e b))
      (open_decode_term n level t) =
    open_decode_term n level (instantiate e t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH']; intros e n level;
    simpl; try reflexivity.
  - rewrite instantiate_lift_runtime. unfold open_decode_eigen.
    destruct (snd x <=? level); [destruct (Nat.even (fst x))|]; reflexivity.
  - now rewrite IH, IH'.
Qed.

(** Половина идентификатора, меньшего двойной текущей границы, строго меньше
    исходной границы. Случай нулевой границы исключается неравенством. *)
Lemma open_div2_below : forall i n depth,
    i < 2 * n + depth -> Nat.div2 i < n + depth.
Proof.
  intros i n depth I.
  assert (P : 0 < n + depth) by lia.
  set (k := n + depth - 1).
  assert (L : i <= S (2 * k)) by (unfold k; lia).
  pose proof (Nat.div2_le_mono i (S (2 * k)) L) as H.
  rewrite Nat.div2_succ_double in H. unfold k in H. lia.
Qed.

(** Декодирование произвольного допустимого свидетеля сохраняет текущий
    уровень и переводит границу [2*n+depth] в [n+depth]. Это включает как
    ground-, так и неграундовые свидетели; в последних допустимые логические
    переменные заменяются константой. *)
Lemma open_decode_proof_term : forall t n level depth,
    proof_term (2 * n + depth) (level + depth) t ->
    proof_term (n + depth) (level + depth) (open_decode_term n level t).
Proof.
  induction t as [x|[i k]|x|c|a IH b IH'];
    intros n level depth [Ids Scope]; simpl in *.
  - split; [unfold ids_below; simpl; intuition|exact I].
  - unfold ids_below in Ids. simpl in Ids.
    specialize (Ids i (or_introl eq_refl)).
    unfold open_decode_eigen; cbn [fst snd].
    destruct (k <=? level); [destruct (Nat.even i)|]; simpl;
      split; try exact Scope; unfold ids_below; simpl;
      intros j [<-|[]]; try (eapply open_div2_below; exact Ids); lia.
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact I].
  - apply ids_below_pair in Ids as [A B0]. destruct Scope as [C D].
    destruct (IH n level depth (conj A C)) as [A' C'].
    destruct (IH' n level depth (conj B0 D)) as [B' D'].
    split; [apply ids_below_pair; now split|simpl; now split].
Qed.

(** Кодирование типизированного терма укладывается в удвоенную границу;
    уровень и структура связанных имён сохраняются. *)
Lemma open_encode_term_wf : forall B (t : term B) n level,
    formula_term_wf n level t ->
    formula_term_wf (2 * n) level
      (open_encode_term open_code_logical open_code_eigen t).
Proof.
  intros B t; induction t; intros bound level W; simpl in *; try tauto.
  - unfold open_code_logical; simpl. destruct W; split; lia.
  - unfold open_code_eigen; simpl. destruct W; split; lia.
  - destruct W; split; auto.
Qed.

(** Декодирование сохраняет корректность терма на каждой глубине;
    для eigen-переменной используется допустимость runtime-свидетеля. *)
Lemma open_decode_formula_term_wf : forall B (t : term B) n level depth,
    formula_term_wf (2 * n + depth) (level + depth) t ->
    formula_term_wf (n + depth) (level + depth) (open_decode_term n level t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level depth W; simpl in *; try exact I.
  - apply open_lift_runtime_wf.
    pose proof (formula_term_wf_to_runtime (EVar x) _ _ W) as P.
    pose proof (open_decode_proof_term (EVar x) n level depth P) as Q.
    cbn [open_decode_term] in Q. now rewrite lift_runtime_runtime in Q.
  - destruct W as [A B0]. split; [apply IH|apply IH']; auto.
Qed.

(** Декодирование восстанавливает каждый корректный исходный терм после
    кодирования, включая связанные переменные и пары. *)
Lemma open_decode_encode_term : forall B (t : term B) n level bound,
    formula_term_wf bound level t ->
    open_decode_term n level
      (open_encode_term open_code_logical open_code_eigen t) = t.
Proof.
  intros B t; induction t; intros count level bound W; simpl in *;
    try reflexivity.
  - now rewrite (proj1 (open_decode_code_names count level v (proj2 W))).
  - now rewrite (proj2 (open_decode_code_names count level v (proj2 W))).
  - destruct W as [A B0]. now rewrite (IHt1 count level bound A),
      (IHt2 count level bound B0).
Qed.
