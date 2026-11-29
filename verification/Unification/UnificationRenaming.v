From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Renaming Store Substitution.SubstitutionLower
  Unification.Unification Unification.UnificationSoundness.

(** * Эквивариантность унификации

    Расширение запаса идентификаторов согласованно сдвигает уравнения,
    записи и счётчик, сохраняя уровни. Такой сдвиг переносит конечный вывод
    унификации, в том числе явный отказ. Сам перенос требует лишь
    согласия счётчиков и записей; для успешного решения одного
    ограниченного уравнения получаем также сохранение инвариантов
    корректных состояний. *)

(** Успех унификации сравнивает сырые состояния; отказ соответствует отказу. *)
Definition search_unify_result_rel n m (a b : option state) : Prop :=
  match a, b with
  | None, None => True
  | Some s, Some s' => search_raw_state_rel n m s s'
  | _, _ => False
  end.

(** Взаимный перенос вычисления списка уравнений и обработки голов сохраняет
    точный исход [None] либо соответствие состояний успешного исхода. *)
Lemma search_unify_work_rename_mutual : forall n m,
    n <= m ->
    (forall work s r, unify_work work s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', unify_work (search_rename_work n m work) s' r' /\
        search_unify_result_rel n m r r') /\
    (forall a b work s r, unify_heads a b work s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', unify_heads (search_rename_term (search_rename_var n m) a)
        (search_rename_term (search_rename_var n m) b)
        (search_rename_work n m work) s' r' /\
        search_unify_result_rel n m r r').
Proof.
  intros n m NM.
  assert (Inj : forall x y, search_rename_var n m x = search_rename_var n m y ->
      x = y) by (intros; eapply (search_rename_var_injective n m); eauto).
  apply unify_mutind; intros.
  - exists (Some s'); split; [constructor|exact H].
  - destruct (H s' H0) as [r' [U R]]. exists r'; split; [|exact R].
    unfold search_rename_work in *; simpl in *.
    eapply Unify_walk.
    + eapply search_walk_rename; [exact w|exact (proj2 (proj2 H0))].
    + eapply search_walk_rename; [exact w0|exact (proj2 (proj2 H0))].
    + exact U.
  - destruct (H s' H0) as [r' [U R]]. exists r'; split;
      [now apply Unify_equal|exact R].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s' H)
      as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [|exact I]. simpl. apply Unify_left_failure; [|exact L].
    intro E. apply n0. eapply search_rename_term_injective; [exact Inj|exact E].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s'0 H0)
      as [[p|] [L R]]; [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H (put (search_rename_var n m x)
      (search_rename_term (search_rename_var n m) u) mid)) as [r' [U RR]].
    + now apply search_raw_put.
    + exists r'; split; [|exact RR]. simpl. eapply Unify_left_success;
        [|exact L|exact U].
      intro E. apply n0. eapply search_rename_term_injective;
        [exact Inj|exact E].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s' H)
      as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [|exact I]. simpl. apply Unify_right_failure;
      [now apply search_rename_non_variable|exact L].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s'0 H0)
      as [[p|] [L R]]; [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H (put (search_rename_var n m x)
      (search_rename_term (search_rename_var n m) u) mid)) as [r' [U RR]].
    + now apply search_raw_put.
    + exists r'; split; [|exact RR]. simpl. eapply Unify_right_success;
        [now apply search_rename_non_variable|exact L|exact U].
  - destruct (H s' H0) as [r' [U R]]. exists r'; split; [|exact R].
    simpl. eapply Unify_pair.
    + intro E. apply n0. eapply search_rename_term_injective;
        [exact Inj|exact E].
    + exact U.
  - exists None; split; [|exact I]. apply Unify_clash.
    now apply search_clash_rename.
Qed.

(** Предпосылка нормализуемости уравнений также переносится поэлементно. *)
Lemma search_normal_work_rename : forall work st st' n m,
    normal_work st work -> search_store_rel (search_rename_var n m) st st' ->
    normal_work st' (search_rename_work n m work).
Proof.
  intros work st st' n m W R. induction W as [|[a b] work [A B] W IH].
  - constructor.
  - unfold search_rename_work in *. simpl. constructor; [|exact IH].
    simpl in *. destruct A as [u U], B as [v V]. split; eexists;
      eapply search_normal_rename; eauto.
Qed.

(** Эквивариантность спецификации [unify] включает и конечный отказ, и успех;
    предпосылки корректности состояний для этого утверждения не нужны. *)
Theorem search_unify_rename : forall n m work s r s',
    n <= m -> search_raw_state_rel n m s s' -> unify work s r ->
    exists r', unify (search_rename_work n m work) s' r' /\
      search_unify_result_rel n m r r'.
Proof.
  intros n m work s r s' NM Rel [Norm U].
  destruct (proj1 (search_unify_work_rename_mutual n m NM) _ _ _ U s' Rel)
    as [r' [U' R]]. exists r'; split; [|exact R]. split; [|exact U'].
  eapply search_normal_work_rename; [exact Norm|exact (proj2 (proj2 Rel))].
Qed.

(** Для одного корректно ограниченного уравнения успешные состояния после
    унификации связаны уже полным отношением [search_state_rel]. *)
Theorem search_unify_pair_rename : forall n m a b s s' r,
    n <= m -> search_state_rel n m s s' ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s r ->
    exists r', unify [(search_rename_term (search_rename_var n m) a,
                       search_rename_term (search_rename_var n m) b)] s' r' /\
      match r, r' with
      | None, None => True
      | Some out, Some out' => search_state_rel n m out out'
      | _, _ => False
      end.
Proof.
  intros n m a b s s' r NM Rel A B U.
  destruct (search_unify_rename n m [(a,b)] s r s' NM
    (search_state_rel_raw _ _ _ _ Rel) U) as [r' [U' Raw]].
  simpl in U'. exists r'; split; [exact U'|].
  destruct r as [out|], r' as [out'|]; simpl in Raw |- *; try contradiction;
    try exact I.
  destruct Rel as [N [Counter [SW [SW' StoreRel]]]].
  destruct (unification_state_wf a b s out SW A B U) as [OW _].
  assert (A' : ids_below (next_id s')
      (search_rename_term (search_rename_var n m) a)).
  { rewrite Counter. now apply search_rename_ids. }
  assert (B' : ids_below (next_id s')
      (search_rename_term (search_rename_var n m) b)).
  { rewrite Counter. now apply search_rename_ids. }
  destruct (unification_state_wf _ _ _ _ SW' A' B' U') as [OW' _].
  destruct Raw as [R0 [R1 R2]]. unfold search_state_rel.
  split; [exact R0|]. split; [exact R1|]. split; [exact OW|]. auto.
Qed.
