From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching
  Rule.RuleFormulas.

Module RF := RuleFormulas.
Module M := Matching.

(** * Синтаксическое сопоставление формул FOHH без захвата переменных

    Это расширение однонаправленного [Matching.match_term] на цели и
    программные формулы [RuleFormulas]:
    кванторы, импликации, вложенный [rule] с телескопами. Домен подстановки —
    свободные логические имена [bindable]; образы — runtime-термы (без
    связанных переменных [BVar]); внутренние связанные переменные жёсткие
    и сравниваются напрямую разрешимым
    равенством [beq : forall x y : B, {x = y} + {x <> y}], поднятым на
    [option B] под кванторами и на [RF.binders n B] под телескопом.
    Внешние связанные имена лексического окружения [env] раскрываются в
    runtime-термы. В отличие от сопоставления одних runtime-термов, здесь
    приходится сохранять внутренние связанные имена под связующими операторами.
    Отказ означает лишь неуспех этой синтаксической процедуры.

    Для обхода двух зависимых формул вводятся зависимые пары [gpair B] и
    [cpair B], хранящие компоненты одного типа B. Это позволяет провести
    структурную рекурсию без кодирования [B] в [nat] и без [Eqdep]. *)

(** ** Разрешимое равенство связанных имён и его подъём

    Сопоставление сравнивает связанные имена строго по равенству. Разрешимость
    равенства для [B] передаётся вызывающим кодом и поднимается на [option] и
    [RF.binders]. *)
Definition eq_dec (B : Type) := forall x y : B, {x = y} + {x <> y}.

(** Под квантором [None] обозначает вновь связанное имя, а [Some b] —
    прежнее имя. Сравнение различает эти случаи и использует [beq] для
    прежних имён. *)
Definition option_eq_dec {B} (beq : eq_dec B) : eq_dec (option B).
Proof.
  intros [x|] [y|]; simpl.
  - destruct (beq x y) as [E|NE].
    + left. f_equal. exact E.
    + right. intro H. injection H as H1. exact (NE H1).
  - right; congruence.  - right; congruence.  - left; reflexivity.
Defined.

(** Для телескопа из [n] связующих операторов сравнение поднимается
    последовательно, по одному оператору. *)
Fixpoint binders_eq_dec {B} (beq : eq_dec B) :
  forall n, eq_dec (RF.binders n B).
Proof.
  induction n as [|n IH]; simpl.
  - exact beq.
  - intros [x|] [y|]; simpl.
    + destruct (IH x y) as [E|NE].
      * left. f_equal. exact E.
      * right. intro H. injection H as H1. exact (NE H1).
    + right; congruence.  + right; congruence.  + left; reflexivity.
Defined.

(** ** Зависимые пары формул

    [gpair B] и [cpair B] представляют попарно соответствующие части целей
    и программных формул. Их внутренние [BVar] сохраняются и сравниваются
    через подходящим образом поднятое разрешимое равенство. *)
Inductive gpair (B : Type) : Type :=
| gpAtom : nat -> term B -> term B -> gpair B
| gpEq : term B -> term B -> term B -> term B -> gpair B
| gpTrue : gpair B
| gpFalse : gpair B
| gpAnd : gpair B -> gpair B -> gpair B
| gpOr : gpair B -> gpair B -> gpair B
| gpExists : gpair (option B) -> gpair B
| gpForall : gpair (option B) -> gpair B
| gpImplies : cpair B -> gpair B -> gpair B
| gpRule : forall n, gpair B -> gpair (RF.binders n B) ->
                     cpair (RF.binders n B) -> gpair B -> gpair B
with cpair (B : Type) : Type :=
| cpAtom : nat -> term B -> term B -> cpair B
| cpImplies : gpair B -> nat -> term B -> nat -> term B -> cpair B
| cpForall : cpair (option B) -> cpair B
| cpAnd : cpair B -> cpair B -> cpair B.

(** Взаимный принцип индукции для зависимых пар: он обобщает тип имён [B]
    под кванторами и телескопом и используется в доказательствах. *)
Scheme gpair_mutual_ind := Induction for gpair Sort Prop
with cpair_mutual_ind := Induction for cpair Sort Prop.
Combined Scheme gpair_cpair_mutual_ind from gpair_mutual_ind, cpair_mutual_ind.

Arguments gpAtom {B} _ _ _. Arguments gpEq {B} _ _ _ _.
Arguments gpTrue {B}. Arguments gpFalse {B}.
Arguments gpAnd {B} _ _. Arguments gpOr {B} _ _.
Arguments gpExists {B} _. Arguments gpForall {B} _.
Arguments gpImplies {B} _ _. Arguments gpRule {B} n _ _ _ _.
Arguments cpAtom {B} _ _ _. Arguments cpImplies {B} _ _ _ _ _.
Arguments cpForall {B} _. Arguments cpAnd {B} _ _.

(** При равенстве длин телескопов переносим цель второго типа в первый;
    аналогичное приведение ниже используется для программной формулы. *)
Definition cast_goal {B} {n n' : nat} (E : n = n')
  (g : RF.goal (RF.binders n' B)) : RF.goal (RF.binders n B) :=
  match E in _ = X return RF.goal (RF.binders X B) ->
                         RF.goal (RF.binders n B) with
  | eq_refl => fun z => z end g.

(** Перенос программной формулы вдоль равенства длин телескопов. *)
Definition cast_clause {B} {n n' : nat} (E : n = n')
  (d : RF.clause (RF.binders n' B)) : RF.clause (RF.binders n B) :=
  match E in _ = X return RF.clause (RF.binders X B) ->
                          RF.clause (RF.binders n B) with
  | eq_refl => fun z => z end d.

(** ** Построение зависимых пар из двух формул

    Сборка проверяет совпадение конструкторов и номеров предикатов, а для
    [rule] — также длин телескопов. При несовпадении она возвращает [None].
    Зависимый разбор передаёт компоненты первой формулы как аргументы,
    сохраняя общий тип связанных имён. Сами термы сопоставляются позднее. *)
Fixpoint build_gpair {B} (g h : RF.goal B) : option (gpair B) :=
  (match g in RF.goal B0 return RF.goal B0 -> option (gpair B0) with
   | RF.GAtom p t => fun h0 =>
       (match h0 in RF.goal B1 return term B1 -> option (gpair B1) with
        | RF.GAtom q u => fun t0 =>
            if Nat.eq_dec p q then Some (gpAtom p t0 u) else None
        | _ => fun _ => None end) t
   | RF.GEq a b => fun h0 =>
       (match h0 in RF.goal B1 return
          term B1 -> term B1 -> option (gpair B1) with
        | RF.GEq c d => fun a0 b0 => Some (gpEq a0 b0 c d)
        | _ => fun _ _ => None end) a b
   | RF.GTrue => fun h0 =>
       match h0 with RF.GTrue => Some gpTrue | _ => None end
   | RF.GFalse => fun h0 =>
       match h0 with RF.GFalse => Some gpFalse | _ => None end
   | RF.GAnd a b => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.goal B1 -> RF.goal B1 -> option (gpair B1) with
        | RF.GAnd c d => fun a0 b0 =>
            match build_gpair a0 c, build_gpair b0 d with
            | Some pa, Some pb => Some (gpAnd pa pb)
            | _, _ => None end
        | _ => fun _ _ => None end) a b
   | RF.GOr a b => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.goal B1 -> RF.goal B1 -> option (gpair B1) with
        | RF.GOr c d => fun a0 b0 =>
            match build_gpair a0 c, build_gpair b0 d with
            | Some pa, Some pb => Some (gpOr pa pb)
            | _, _ => None end
        | _ => fun _ _ => None end) a b
   | RF.GExists a => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.goal (option B1) -> option (gpair B1) with
        | RF.GExists b => fun a0 =>
            match build_gpair a0 b with Some p => Some (gpExists p)
                                     | None => None end
        | _ => fun _ => None end) a
   | RF.GForall a => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.goal (option B1) -> option (gpair B1) with
        | RF.GForall b => fun a0 =>
            match build_gpair a0 b with Some p => Some (gpForall p)
                                     | None => None end
        | _ => fun _ => None end) a
   | RF.GImplies d a => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.clause B1 -> RF.goal B1 -> option (gpair B1) with
        | RF.GImplies e b => fun d0 a0 =>
            match build_cpair d0 e, build_gpair a0 b with
            | Some pd, Some pa => Some (gpImplies pd pa)
            | _, _ => None end
        | _ => fun _ _ => None end) d a
   | RF.GRule q n a d k => fun h0 =>
       (match h0 in RF.goal B1 return
          RF.goal B1 -> RF.goal (RF.binders n B1) ->
          RF.clause (RF.binders n B1) -> RF.goal B1 ->
          option (gpair B1) with
        | RF.GRule q' n' a' d' k' => fun q0 a0 d0 k0 =>
            match Nat.eq_dec n n' with
            | left E =>
                match build_gpair q0 q', build_gpair a0 (cast_goal E a'),
                      build_cpair d0 (cast_clause E d'), build_gpair k0 k' with
                | Some pq, Some pa, Some pd, Some pk =>
                    Some (gpRule n pq pa pd pk)
                | _, _, _, _ => None
                end
            | right _ => None
            end
        | _ => fun _ _ _ _ => None end) q a d k
   end) h

with build_cpair {B} (d e : RF.clause B) : option (cpair B) :=
  (match d in RF.clause B0 return RF.clause B0 -> option (cpair B0) with
   | RF.DAtom p t => fun e0 =>
       (match e0 in RF.clause B1 return term B1 -> option (cpair B1) with
        | RF.DAtom q u => fun t0 =>
            if Nat.eq_dec p q then Some (cpAtom p t0 u) else None
        | _ => fun _ => None end) t
   | RF.DImplies g p t => fun e0 =>
       (match e0 in RF.clause B1 return
          RF.goal B1 -> nat -> term B1 -> option (cpair B1) with
        | RF.DImplies h q u => fun g0 p0 t0 =>
            if Nat.eq_dec p q then
              match build_gpair g0 h with
              | Some pg => Some (cpImplies pg p t0 q u)
              | None => None end
            else None
        | _ => fun _ _ _ => None end) g p t
   | RF.DForall d => fun e0 =>
       (match e0 in RF.clause B1 return
          RF.clause (option B1) -> option (cpair B1) with
        | RF.DForall e => fun d0 =>
            match build_cpair d0 e with Some p => Some (cpForall p)
                                     | None => None end
        | _ => fun _ => None end) d
   | RF.DAnd d1 d2 => fun e0 =>
       (match e0 in RF.clause B1 return
          RF.clause B1 -> RF.clause B1 -> option (cpair B1) with
        | RF.DAnd e1 e2 => fun d10 d20 =>
            match build_cpair d10 e1, build_cpair d20 e2 with
            | Some p1, Some p2 => Some (cpAnd p1 p2)
            | _, _ => None end
        | _ => fun _ _ => None end) d1 d2
   end) e.

(** ** Раскрытие внешнего окружения

    [opening B] отображает внешнее имя в его runtime-значение; внутренние
    имена (введённые кванторами самой формулы) остаются [None]. *)
Definition opening (B : Type) := B -> option runtime_term.

(** Полное внешнее окружение раскрывает каждое своё имя. *)
Definition env_opening {B} (env : environment B) : opening B :=
  fun b => Some (env b).

(** Под квантором новое имя остаётся закрытым, а прежние раскрываются по [op]. *)
Definition option_opening {B} (op : opening B) : opening (option B) :=
  fun x => match x with None => None | Some b => op b end.

(** Под телескопом все введённые им имена остаются закрытыми. *)
Fixpoint binders_opening {B} (op : opening B) :
  forall n, opening (RF.binders n B) :=
  fun n => match n with
  | O => op
  | S n' => fun x => match x with
                     | None => None
                     | Some b => binders_opening op n' b end
  end.

(** Раскрытие терма: внешние связанные переменные заменяются поднятыми
    runtime-термами, внутренние сохраняются. *)
Fixpoint reveal_term {B} (op : opening B) (t : term B) : term B :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar b => match op b with Some r => lift_runtime r | None => BVar b end
  | Cst c => Cst c
  | Con a b => Con (reveal_term op a) (reveal_term op b)
  end.

(** ** Преобразование терма в runtime-терм: отказ при наличии связанных переменных *)
Fixpoint term_to_runtime {B} (t : term B) : option runtime_term :=
  match t with
  | LVar x => Some (LVar x)
  | EVar x => Some (EVar x)
  | BVar _ => None
  | Cst c => Some (Cst c)
  | Con a b =>
      match term_to_runtime a, term_to_runtime b with
      | Some r1, Some r2 => Some (Con r1 r2)
      | _, _ => None
      end
  end.

(** ** Сопоставление термов с нераскрытыми связанными переменными

    Связываемые логические переменные получают runtime-термы в качестве
    образов; связанные переменные жёсткие и сравниваются через [beq];
    прочие листья жёсткие. *)
Fixpoint match_term_full {B} (beq : eq_dec B)
  (bindable : list variable) (a b : term B)
  (s : StoreImpl.t) : option StoreImpl.t :=
  match a with
  | LVar x =>
      if in_dec variable_eq_dec x bindable then
        match StoreImpl.lookup x s with
        | None =>
            match term_to_runtime b with
            | Some r => Some (StoreImpl.set x r s)
            | None => None
            end
        | Some c =>
            match term_to_runtime b with
            | Some r => if runtime_term_eq_dec c r then Some s else None
            | None => None
            end
        end
      else match b with LVar y => if variable_eq_dec x y then Some s else None
           | _ => None end
  | EVar x => match b with EVar y => if variable_eq_dec x y then Some s else None
              | _ => None end
  | BVar x => match b with BVar y => if beq x y then Some s else None
              | _ => None end
  | Cst c => match b with Cst d => if Nat.eq_dec c d then Some s else None
             | _ => None end
  | Con a1 a2 =>
      match b with
      | Con b1 b2 =>
          match match_term_full beq bindable a1 b1 s with
          | Some s' => match_term_full beq bindable a2 b2 s'
          | None => None
          end
      | _ => None
      end
  end.

(** ** Сопоставление зависимых пар

    Имена, раскрываемые [op], заменяются до сопоставления термов; остальные
    [BVar] жёсткие. Для последовательных компонент передаётся накопленное
    хранилище, поэтому повторные вхождения должны согласоваться. *)
Fixpoint match_gpair {B} (op : opening B)
  (beq : eq_dec B)
  (bindable : list variable) (p : gpair B)
  (s : StoreImpl.t) : option StoreImpl.t :=
  match p with
  | gpAtom n a b =>
      if Nat.eq_dec n n then
        match_term_full beq bindable (reveal_term op a) (reveal_term op b) s
      else None
  | gpEq a b c d =>
      match match_term_full beq bindable
              (reveal_term op a) (reveal_term op c) s with
      | Some s' => match_term_full beq bindable
                     (reveal_term op b) (reveal_term op d) s'
      | None => None
      end
  | gpTrue => Some s
  | gpFalse => Some s
  | gpAnd p1 p2 =>
      match match_gpair op beq bindable p1 s with
      | Some s' => match_gpair op beq bindable p2 s'
      | None => None
      end
  | gpOr p1 p2 =>
      match match_gpair op beq bindable p1 s with
      | Some s' => match_gpair op beq bindable p2 s'
      | None => None
      end
  | gpExists p =>
      match_gpair (option_opening op) (option_eq_dec beq) bindable p s
  | gpForall p =>
      match_gpair (option_opening op) (option_eq_dec beq) bindable p s
  | gpImplies d a =>
      match match_cpair op beq bindable d s with
      | Some s' => match_gpair op beq bindable a s'
      | None => None
      end
  | gpRule n q a d k =>
      match match_gpair op beq bindable q s with
      | Some s1 =>
          match match_gpair (binders_opening op n) (binders_eq_dec beq n)
                  bindable a s1 with
          | Some s2 =>
              match match_cpair (binders_opening op n) (binders_eq_dec beq n)
                      bindable d s2 with
              | Some s3 => match_gpair op beq bindable k s3
              | None => None
              end
          | None => None
          end
      | None => None
      end
  end

with match_cpair {B} (op : opening B)
  (beq : eq_dec B)
  (bindable : list variable) (p : cpair B)
  (s : StoreImpl.t) : option StoreImpl.t :=
  match p with
  | cpAtom n a b =>
      if Nat.eq_dec n n then
        match_term_full beq bindable (reveal_term op a) (reveal_term op b) s
      else None
  | cpImplies g p t q u =>
      if Nat.eq_dec p q then
        match match_gpair op beq bindable g s with
        | Some s' =>
            match_term_full beq bindable
              (reveal_term op t) (reveal_term op u) s'
        | None => None
        end
      else None
  | cpForall d =>
      match_cpair (option_opening op) (option_eq_dec beq) bindable d s
  | cpAnd d1 d2 =>
      match match_cpair op beq bindable d1 s with
      | Some s' => match_cpair op beq bindable d2 s'
      | None => None
      end
  end.

(** ** Сопоставление исходных формул

    Сначала строится пара по общей форме, затем она сопоставляется после
    раскрытия внешнего окружения. [None] может возникнуть на любом из этих
    этапов и сам по себе не означает логической невозможности. *)
Definition match_goal_full {B} (env : environment B) (beq : eq_dec B)
  (bindable : list variable) (g h : RF.goal B) (s : StoreImpl.t)
  : option StoreImpl.t :=
  match build_gpair g h with
  | None => None
  | Some p =>
      match_gpair (env_opening env) beq bindable p s
  end.

(** Та же двухэтапная процедура для программных формул. *)
Definition match_clause_full {B} (env : environment B) (beq : eq_dec B)
  (bindable : list variable) (d e : RF.clause B) (s : StoreImpl.t)
  : option StoreImpl.t :=
  match build_cpair d e with
  | None => None
  | Some p =>
      match_cpair (env_opening env) beq bindable p s
  end.
