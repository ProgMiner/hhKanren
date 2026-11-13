From Stdlib Require Import List Arith Lia.
Import ListNotations.

Definition variable := (nat * nat)%type.

(** The three variable namespaces are disjoint even when their numeric
    identifiers coincide. Logical and eigen variables carry an identifier and
    a universe level. [B] determines which syntactic variables can occur. *)
#[universes(template)]
Inductive term (B : Type) : Type :=
| LVar : variable -> term B
| EVar : variable -> term B
| BVar : B -> term B
| Cst : nat -> term B
| Con : term B -> term B -> term B.

Arguments LVar {B} _.
Arguments EVar {B} _.
Arguments BVar {B} _.
Arguments Cst {B} _.
Arguments Con {B} _ _.

(** Formula terms use de Bruijn indices for syntactic variables. Runtime
    terms cannot contain them: [Empty_set] has no inhabitants. *)
Definition formula_term := term nat.
Definition runtime_term := term Empty_set.

(** Bounds include identifiers of both logical and rigid variables. *)
Fixpoint term_ids (t : runtime_term) : list nat :=
  match t with
  | LVar x | EVar x => [fst x]
  | BVar x => match x with end
  | Cst _ => []
  | Con a b => term_ids a ++ term_ids b
  end.

Definition ids_below n t := forall i, In i (term_ids t) -> i < n.

Lemma ids_below_mono : forall n m t,
    n <= m -> ids_below n t -> ids_below m t.
Proof. unfold ids_below; intros; specialize (H0 _ H1); lia. Qed.

Lemma ids_below_pair : forall n a b,
    ids_below n (Con a b) <-> ids_below n a /\ ids_below n b.
Proof.
  unfold ids_below; simpl; intros; split.
  - intros H; split; intros i I; apply H, in_or_app; auto.
  - intros [A B] i I; apply in_app_or in I; destruct I; auto.
Qed.

(** Decidable syntactic equality, independent of unification. *)
Definition variable_eq_dec : forall x y : variable, {x = y} + {x <> y}.
Proof.
  decide equality; apply Nat.eq_dec.
Defined.

Definition term_eq_dec {B : Type}
    (binder_eq_dec : forall x y : B, {x = y} + {x <> y}) :
    forall x y : term B, {x = y} + {x <> y}.
Proof.
  decide equality; try apply binder_eq_dec; try apply variable_eq_dec;
    apply Nat.eq_dec.
Defined.

Definition runtime_term_eq_dec :
    forall x y : runtime_term, {x = y} + {x <> y} :=
  term_eq_dec (fun x : Empty_set => match x with end).

(** Simultaneous instantiation of logical variables. Eigenvariables remain
    rigid; images are not recursively instantiated in the same pass. *)
Fixpoint instance (rho : variable -> runtime_term) (t : runtime_term)
    : runtime_term :=
  match t with
  | LVar x => rho x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (instance rho a) (instance rho b)
  end.

(** Terms permitted as the image of a variable at a given universe level. *)
Fixpoint scoped_term (level : nat) (t : runtime_term) : Prop :=
  match t with
  | LVar x | EVar x => snd x <= level
  | BVar x => match x with end
  | Cst _ => True
  | Con a b => scoped_term level a /\ scoped_term level b
  end.

Definition scoped_instance (rho : variable -> runtime_term) : Prop :=
  forall x, scoped_term (snd x) (rho x).

Lemma scoped_identity : scoped_instance (fun x => LVar x).
Proof. intros x; simpl; apply Nat.le_refl. Qed.

Lemma scoped_term_mono : forall t k l,
    k <= l -> scoped_term k t -> scoped_term l t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros k l Hkl H; simpl in *; try lia; try trivial.
  destruct H as [Ha Hb]; split; eauto.
Qed.

Lemma instance_scoped : forall t rho level,
    scoped_instance rho -> scoped_term level t ->
    scoped_term level (instance rho t).
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros rho level Hr Ht; simpl in *; try assumption; try trivial.
  - eapply scoped_term_mono; [exact Ht | apply Hr].
  - destruct x.
  - destruct Ht as [Ha Hb]; split; eauto.
Qed.

Lemma instance_identity : forall t,
    instance (fun x => LVar x) t = t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb]; simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

Lemma instance_compose : forall rho sigma t,
    instance rho (instance sigma t) =
    instance (fun x => instance rho (sigma x)) t.
Proof.
  intros rho sigma t; induction t as [x | x | x | c | a IHa b IHb];
    simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

Lemma scoped_instance_compose : forall rho sigma,
    scoped_instance rho -> scoped_instance sigma ->
    scoped_instance (fun x => instance rho (sigma x)).
Proof.
  intros rho sigma R S x; apply instance_scoped; auto.
Qed.

(** The finite-tree size and occurrence relation support the occurs check. *)
Fixpoint term_size (t : runtime_term) : nat :=
  match t with
  | Con a b => S (term_size a + term_size b)
  | _ => 1
  end.

Inductive occurs (x : variable) : runtime_term -> Prop :=
| Occurs_variable : occurs x (LVar x)
| Occurs_left : forall a b, occurs x a -> occurs x (Con a b)
| Occurs_right : forall a b, occurs x b -> occurs x (Con a b).

Lemma occurs_scoped : forall t k y,
    scoped_term k t -> occurs y t -> snd y <= k.
Proof.
  intros t k y S O; induction O; simpl in S; intuition.
Qed.

Lemma term_size_positive : forall t, 0 < term_size t.
Proof.
  destruct t; simpl; lia.
Qed.

Lemma instance_occurs_size : forall x t rho,
    occurs x t -> term_size (rho x) <= term_size (instance rho t).
Proof.
  intros x t rho H; induction H; simpl.
  - reflexivity.
  - pose proof (term_size_positive (instance rho b)); lia.
  - pose proof (term_size_positive (instance rho a)); lia.
Qed.

Lemma instance_occurs_pair : forall x a b rho,
    occurs x (Con a b) -> rho x <> instance rho (Con a b).
Proof.
  intros x a b rho H E; inversion H as [|a' b' Hocc|a' b' Hocc]; subst.
  - pose proof (instance_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (instance rho b)).
    rewrite E in Hsize; simpl in Hsize; lia.
  - pose proof (instance_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (instance rho a)).
    rewrite E in Hsize; simpl in Hsize; lia.
Qed.
