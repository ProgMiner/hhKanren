From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Rule.RuleInstantiation.
Require Rule.RuleFormulas Rule.RuleTranslation.

Module RF := RuleFormulas.
Module RT := RuleTranslation.

(** * Согласованность с семантикой

    Фиксируем модель Крипке и покажем, что открытие формулы соответствует
    оценке её связанных имён значениями вставленных runtime-термов:
    истинность открытой формулы при оценке [sigma] равносильна истинности
    исходной формулы при оценке, где каждое открываемое имя обозначает
    значение своего образа в [sigma]. *)
Section Semantics.
  Context (M : kripke_model).

  (** Согласованность поднимается через телескоп [binders_valuation]:
      каждый слой телескопа получает общее значение, а на глубине [n]
      действует исходное отображение. Индукция по числу слоёв опирается
      на совпадение [binders_pmap (S n)] с поднятием [lift_pmap]. *)
  Lemma open_agree_binders {B C} {pm : B -> option C} {t : runtime_term}
      {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree M pm t rho sigma) n (f : nat -> individual M) :
    open_agree M (binders_pmap n pm) t
      (RT.binders_valuation M n f rho) (RT.binders_valuation M n f sigma).
  Proof.
    revert n f; induction n as [|n IHn]; intros f.
    - exact H.
    - rewrite binders_pmap_succ.
      exact (open_agree_lift M (IHn (fun i => f (S i))) (f 0)).
  Qed.

  (** Открытие формулы семантически верно: истинность открытой цели или
      программной формулы при целевой оценке равносильна истинности
      исходной формулы при исходной оценке. Доказательство — взаимная
      индукция; под каждым квантором согласованность восстанавливается для
      расширенных оценок и поднятого отображения, а для посылки и
      заключения [GRule] — для оценок [binders_valuation] и отображения
      [binders_pmap]. *)
  Theorem rename_open_semantics :
    (forall B (g : RF.goal B) C (pm : B -> option C) (t : runtime_term)
        (rho : valuation M B) (sigma : valuation M C),
      open_agree M pm t rho sigma ->
      forall w, RT.rule_forces_goal M w sigma (rename_open_goal pm t g) <->
                RT.rule_forces_goal M w rho g) /\
    (forall B (d : RF.clause B) C (pm : B -> option C) (t : runtime_term)
        (rho : valuation M B) (sigma : valuation M C),
      open_agree M pm t rho sigma ->
      forall w, RT.rule_forces_clause M w sigma (rename_open_clause pm t d) <->
                RT.rule_forces_clause M w rho d).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_goal rename_open_goal].
      now rewrite (rename_open_term_eval M AG).
    - intros B a b C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_goal rename_open_goal].
      rewrite !(rename_open_term_eval M AG). reflexivity.
    - intros B C0 pm t rho sigma AG w. reflexivity.
    - intros B C0 pm t rho sigma AG w. reflexivity.
    - intros B a Ha b Hb C0 pm t rho sigma AG w; split.
      + intros [G1 G2]; split.
        * exact (proj1 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj1 (Hb C0 pm t rho sigma AG w) G2).
      + intros [G1 G2]; split.
        * exact (proj2 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj2 (Hb C0 pm t rho sigma AG w) G2).
    - intros B a Ha b Hb C0 pm t rho sigma AG w; split.
      + intros [G1|G2]; [left|right].
        * exact (proj1 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj1 (Hb C0 pm t rho sigma AG w) G2).
      + intros [G1|G2]; [left|right].
        * exact (proj2 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj2 (Hb C0 pm t rho sigma AG w) G2).
    - intros B a Ha C0 pm t rho sigma AG w; split.
      + intros [x [Dx G]]; exists x; split; [exact Dx|].
        exact (proj1 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) w) G).
      + intros [x [Dx G]]; exists x; split; [exact Dx|].
        exact (proj2 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) w) G).
    - intros B a Ha C0 pm t rho sigma AG w; split.
      + intros H' v x F Dx.
        exact (proj1 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) v) (H' v x F Dx)).
      + intros H' v x F Dx.
        exact (proj2 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) v) (H' v x F Dx)).
    - intros B d Hd a Ha C0 pm t rho sigma AG w; split; intros H' v F D.
      + exact (proj1 (Ha C0 pm t rho sigma AG v)
          (H' v F (proj2 (Hd C0 pm t rho sigma AG v) D))).
      + exact (proj2 (Ha C0 pm t rho sigma AG v)
          (H' v F (proj1 (Hd C0 pm t rho sigma AG v) D))).
    - intros B q Hq n a Ha d Hd k Hk C0 pm t rho sigma AG w; split.
      + intros [Q K]; split.
        * exact (proj1 (Hq C0 pm t rho sigma AG w) Q).
        * intros v F L.
          exact (proj1 (Hk C0 pm t rho sigma AG v)
            (K v F (fun u f S Ds A0 =>
              proj2 (Hd (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u)
              (L u f S Ds (proj1 (Ha (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u) A0))))).
      + intros [Q K]; split.
        * exact (proj2 (Hq C0 pm t rho sigma AG w) Q).
        * intros v F L.
          exact (proj2 (Hk C0 pm t rho sigma AG v)
            (K v F (fun u f S Ds A0 =>
              proj1 (Hd (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u)
              (L u f S Ds (proj2 (Ha (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u) A0))))).
    - intros B p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_clause rename_open_clause].
      now rewrite (rename_open_term_eval M AG).
    - intros B g Hg p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_clause rename_open_clause].
      rewrite (rename_open_term_eval M AG); split; intros H' v F G.
      + exact (H' v F (proj2 (Hg C0 pm t rho sigma AG v) G)).
      + exact (H' v F (proj1 (Hg C0 pm t rho sigma AG v) G)).
    - intros B d Hd C0 pm t rho sigma AG w; split.
      + intros H' v x F Dx.
        exact (proj1 (Hd (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) v) (H' v x F Dx)).
      + intros H' v x F Dx.
        exact (proj2 (Hd (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift M AG x) v) (H' v x F Dx)).
    - intros B d Hd e He C0 pm t rho sigma AG w; split.
      + intros [D1 D2]; split.
        * exact (proj1 (Hd C0 pm t rho sigma AG w) D1).
        * exact (proj1 (He C0 pm t rho sigma AG w) D2).
      + intros [D1 D2]; split.
        * exact (proj2 (Hd C0 pm t rho sigma AG w) D1).
        * exact (proj2 (He C0 pm t rho sigma AG w) D2).
  Qed.

  (** Единичное открытие семантически верно: истинность открытой цели при
      оценке [rho] равносильна истинности исходной цели при оценке, где
      новое связанное имя обозначает значение вставленного терма. *)
  Lemma open_goal_semantics : forall B (t : runtime_term)
      (g : RF.goal (option B)) (rho : valuation M B) w,
    RT.rule_forces_goal M w rho (open_goal t g) <->
    RT.rule_forces_goal M w (extend M (eval_runtime M rho t) rho) g.
  Proof.
    intros B t g rho w.
    exact (proj1 rename_open_semantics (option B) g B (fun x => x) t
      (extend M (eval_runtime M rho t) rho) rho (open_agree_outer M) w).
  Qed.

  (** Взаимный вариант единичной семантики для программных формул. *)
  Lemma open_clause_semantics : forall B (t : runtime_term)
      (d : RF.clause (option B)) (rho : valuation M B) w,
    RT.rule_forces_clause M w rho (open_clause t d) <->
    RT.rule_forces_clause M w (extend M (eval_runtime M rho t) rho) d.
  Proof.
    intros B t d rho w.
    exact (proj2 rename_open_semantics (option B) d B (fun x => x) t
      (extend M (eval_runtime M rho t) rho) rho (open_agree_outer M) w).
  Qed.

  (** Семантический двойник телескопического открытия: оценка, построенная
      рекурсией по числу слоёв, в точности повторяет рекурсию
      [open_telescope_goal]: внешний слой получает значение головы списка
       runtime-термов, внутренние слои — рекурсивное значение хвоста.
       При исчерпании списка используется заданный терм [dflt]. *)
  Fixpoint telescope_valuation {B} (dflt : runtime_term)
      (ts : list runtime_term) (n : nat) (rho : valuation M B) {struct n}
      : valuation M (RF.binders n B) :=
    match n as n0 return valuation M (RF.binders n0 B) with
    | O => rho
    | S n' => extend M (eval_runtime M rho (hd dflt ts))
        (telescope_valuation dflt (tl ts) n' rho)
    end.

  (** Свободные компоненты оценки [telescope_valuation] совпадают с
      исходной оценкой: телескоп добавляет только связанные значения. *)
  Lemma telescope_valuation_logical : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) x,
    logical_value M (telescope_valuation dflt ts n rho) x =
    logical_value M rho x.
  Proof.
    intros B dflt ts n; revert ts; induction n as [|n IHn]; intros ts rho x;
      simpl; auto.
  Qed.

  (** Eigen-компонента оценки [telescope_valuation] также совпадает с
      исходной оценкой. *)
  Lemma telescope_valuation_eigen : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) x,
    eigen_value M (telescope_valuation dflt ts n rho) x =
    eigen_value M rho x.
  Proof.
    intros B dflt ts n; revert ts; induction n as [|n IHn]; intros ts rho x;
      simpl; auto.
  Qed.

  (** Значение вставленного терма не меняется при переходе к оценке
      [telescope_valuation]. *)
  Lemma eval_runtime_telescope_valuation {B} (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) t :
    eval_runtime M (telescope_valuation dflt ts n rho) t =
    eval_runtime M rho t.
  Proof.
    exact (eval_runtime_logical_agrees M _ _ _ _ t
      (telescope_valuation_logical B dflt ts n rho)
      (telescope_valuation_eigen B dflt ts n rho)).
  Qed.

  (** Телескопическое открытие семантически верно: истинность открытой
      цели при оценке [rho] равносильна истинности исходной цели при оценке
      [telescope_valuation], где [i]-й слой обозначает значение [i]-го
      элемента списка свежих переменных. Индукция по числу слоёв опирается
      на единичную семантику и независимость значений вставленных термов
      от связанных имён оценки. *)
  Lemma open_telescope_goal_semantics : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (g : RF.goal (RF.binders n B))
      (rho : valuation M B) w,
    RT.rule_forces_goal M w rho (open_telescope_goal dflt ts n g) <->
    RT.rule_forces_goal M w (telescope_valuation dflt ts n rho) g.
  Proof.
    intros B dflt ts n g rho w; revert ts g;
      induction n as [|n IHn]; intros ts g.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [open_telescope_goal tl hd].
        rewrite (IHn [] (open_goal dflt g)).
        rewrite open_goal_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
      + cbn [open_telescope_goal tl hd].
        rewrite (IHn ts' (open_goal t0 g)).
        rewrite open_goal_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
  Qed.

  (** Взаимный вариант телескопической семантики для программных формул. *)
  Lemma open_telescope_clause_semantics : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (d : RF.clause (RF.binders n B))
      (rho : valuation M B) w,
    RT.rule_forces_clause M w rho (open_telescope_clause dflt ts n d) <->
    RT.rule_forces_clause M w (telescope_valuation dflt ts n rho) d.
  Proof.
    intros B dflt ts n d rho w; revert ts d;
      induction n as [|n IHn]; intros ts d.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [open_telescope_clause tl hd].
        rewrite (IHn [] (open_clause dflt d)).
        rewrite open_clause_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
      + cbn [open_telescope_clause tl hd].
        rewrite (IHn ts' (open_clause t0 d)).
        rewrite open_clause_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
  Qed.

End Semantics.
