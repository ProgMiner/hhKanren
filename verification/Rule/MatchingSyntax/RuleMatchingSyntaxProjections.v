From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Rule.MatchingSyntax.RuleMatchingSyntax Rule.RuleFormulas.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.

(** * Тотальные проекции зависимых пар на исходные формулы

    Каждая пара [gpair B] / [cpair B] безусловно соответствует двум формулам
    одного и того же типа имён [B]; проекции восстанавливают их структурно.
    В [gpRule] компоненты под телескопом уже используют тип [binders n B],
    поэтому проекция не нуждается в приведении по равенству длин. Заметим,
    что произвольная [cpImplies] может содержать разные номера предикатов;
    проекции сохраняют каждый из них на своей стороне. *)
Fixpoint left_goal {B} (p : S.gpair B) : RF.goal B :=
  (match p in S.gpair _ return RF.goal _ with
   | S.gpAtom pred t u => RF.GAtom pred t
   | S.gpEq a b c d => RF.GEq a b
   | S.gpTrue => RF.GTrue
   | S.gpFalse => RF.GFalse
   | S.gpAnd p q => RF.GAnd (left_goal p) (left_goal q)
   | S.gpOr p q => RF.GOr (left_goal p) (left_goal q)
   | S.gpExists p => RF.GExists (left_goal p)
   | S.gpForall p => RF.GForall (left_goal p)
   | S.gpImplies d g => RF.GImplies (left_clause d) (left_goal g)
   | S.gpRule n q a d k =>
       RF.GRule (left_goal q) n (left_goal a) (left_clause d) (left_goal k)
   end)

with left_clause {B} (d : S.cpair B) : RF.clause B :=
  (match d in S.cpair _ return RF.clause _ with
   | S.cpAtom pred t u => RF.DAtom pred t
   | S.cpImplies g pred t pred' u =>
       RF.DImplies (left_goal g) pred t
   | S.cpForall d => RF.DForall (left_clause d)
   | S.cpAnd d e => RF.DAnd (left_clause d) (left_clause e)
   end).

Fixpoint right_goal {B} (p : S.gpair B) : RF.goal B :=
  (match p in S.gpair _ return RF.goal _ with
   | S.gpAtom pred t u => RF.GAtom pred u
   | S.gpEq a b c d => RF.GEq c d
   | S.gpTrue => RF.GTrue
   | S.gpFalse => RF.GFalse
   | S.gpAnd p q => RF.GAnd (right_goal p) (right_goal q)
   | S.gpOr p q => RF.GOr (right_goal p) (right_goal q)
   | S.gpExists p => RF.GExists (right_goal p)
   | S.gpForall p => RF.GForall (right_goal p)
   | S.gpImplies d g => RF.GImplies (right_clause d) (right_goal g)
   | S.gpRule n q a d k =>
       RF.GRule (right_goal q) n (right_goal a) (right_clause d) (right_goal k)
   end)

with right_clause {B} (d : S.cpair B) : RF.clause B :=
  (match d in S.cpair _ return RF.clause _ with
   | S.cpAtom pred t u => RF.DAtom pred u
   | S.cpImplies g pred t pred' u =>
       RF.DImplies (right_goal g) pred' u
   | S.cpForall d => RF.DForall (right_clause d)
   | S.cpAnd d e => RF.DAnd (right_clause d) (right_clause e)
   end).


(** ** Согласованность проекций со сборкой пар

    Успешная сборка пары из двух формул восстанавливается проекциями;
    доказательство находится в [RuleMatchingSyntaxProjectionProof]. *)
