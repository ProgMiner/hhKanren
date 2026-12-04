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

(** ** Устранение логических имён подстановкой константы *)

(** Термы без свободных логических переменных; связанные и eigen-переменные
    разрешены. Это условие не требует замкнутости терма. *)
Definition no_logical_vars {B} (t : term B) : Prop :=
  term_fold (fun _ => False) (fun _ => True)
    (fun _ => True) (fun _ => True) and t.
Arguments no_logical_vars {B} !t /.

(** Одновременная подстановка одной и той же константы вместо каждой
    логической переменной не затрагивает связанные и eigen-переменные. *)
Definition logical_vars_to_zero {B} (t : term B) : term B :=
  term_fold (fun _ => Cst 0) (fun x => EVar x)
    (fun b => BVar b) (fun c => Cst c) (fun a b => Con a b) t.
Arguments logical_vars_to_zero {B} !t /.

(** Подстановка не создаёт свободных логических имён. *)
Lemma logical_vars_to_zero_no_logical : forall B (t : term B),
    no_logical_vars (logical_vars_to_zero t).
Proof.
  intros B t; induction t; simpl; auto.
Qed.

(** Неподвижный относительно ground-подстановки терм не содержит
    свободных логических имён. *)
Lemma logical_vars_to_zero_fixed_no_logical : forall B (t : term B),
    logical_vars_to_zero t = t -> no_logical_vars t.
Proof.
  intros B t E. rewrite <- E. apply logical_vars_to_zero_no_logical.
Qed.

(** Раскрытие связанных имён коммутирует с одновременной подстановкой:
    окружение также преобразуется поточечно. *)
Lemma logical_vars_to_zero_apply_bound_env : forall B (t : term B) e,
    apply_bound_env (fun x => logical_vars_to_zero (e x))
      (logical_vars_to_zero t) = logical_vars_to_zero (apply_bound_env e t).
Proof.
  intros B t; induction t; intros e; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Подстановка сохраняет ограничения идентификаторов и уровней свидетеля:
    логическое имя удаляется, а все остальные имена остаются прежними. *)
Lemma logical_vars_to_zero_wf : forall t n l,
    runtime_term_wf n l t -> runtime_term_wf n l (logical_vars_to_zero t).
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

(** ** Обратимое кодирование двух пространств имён *)

(** Ground-кодирование двух пространств свободных имён eigen-переменными;
    функции выбираются отдельно, поэтому совпадения контролируются явно. *)
Definition open_encode_term {B} (fl fe : variable -> variable)
    (t : term B) : term B :=
  term_fold (fun x => EVar (fl x)) (fun x => EVar (fe x))
    (fun b => BVar b) (fun c => Cst c) (fun a b => Con a b) t.
Arguments open_encode_term {B} fl fe !t /.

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
Definition open_decode_term {B} (n level : nat) (t : term B) : term B :=
  term_fold (fun _ => Cst 0)
    (fun x => lift_runtime (open_decode_eigen n level x))
    (fun b => BVar b) (fun c => Cst c) (fun a b => Con a b) t.
Arguments open_decode_term {B} n level !t /.

(** Кодированный терм не содержит логических переменных. *)
Lemma open_encode_term_ground : forall B (t : term B) fl fe,
    no_logical_vars (open_encode_term fl fe t).
Proof.
  unfold no_logical_vars, open_encode_term.
  intros B t; induction t; simpl; auto.
Qed.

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
    open_decode_term n level (@lift_runtime B t) =
    lift_runtime (open_decode_term n level t).
Proof.
  unfold open_decode_term.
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
    apply_bound_env (fun b => open_decode_term n level (e b))
      (open_decode_term n level t) =
    open_decode_term n level (apply_bound_env e t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH']; intros e n level;
    simpl; try reflexivity.
  - rewrite apply_bound_env_lift_runtime. unfold open_decode_eigen.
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
    runtime_term_wf (2 * n + depth) (level + depth) t ->
    runtime_term_wf (n + depth) (level + depth) (open_decode_term n level t).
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
  unfold open_encode_term, formula_term_wf.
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
  unfold open_decode_term, formula_term_wf.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level depth W; simpl in *; try exact I.
  - apply lift_runtime_wf.
    pose proof (formula_term_wf_to_runtime (EVar x) _ _ W) as P.
    pose proof (open_decode_proof_term (EVar x) n level depth P) as Q.
    cbn [open_decode_term Terms.term_fold] in Q.
    now rewrite lift_runtime_runtime in Q.
  - destruct W as [A B0]. split; [apply IH|apply IH']; auto.
Qed.

(** Декодирование восстанавливает каждый корректный исходный терм после
    кодирования, включая связанные переменные и пары. *)
Lemma open_decode_encode_term : forall B (t : term B) n level bound,
    formula_term_wf bound level t ->
    open_decode_term n level
      (open_encode_term open_code_logical open_code_eigen t) = t.
Proof.
  unfold open_decode_term, open_encode_term, formula_term_wf.
  intros B t; induction t; intros count level bound W; simpl in *;
    try reflexivity.
  - now rewrite (proj1 (open_decode_code_names count level v (proj2 W))).
  - now rewrite (proj2 (open_decode_code_names count level v (proj2 W))).
  - destruct W as [A B0]. now rewrite (IHt1 count level bound A),
      (IHt2 count level bound B0).
Qed.
