From Stdlib Require Import List.
Import ListNotations.
Require Import Terms.
Require Rule.RuleFormulas Rule.RuleInstantiation.

Module RF := RuleFormulas.

(** * Списки логических имён в образах Rule-формул

    Действия на логическом листе и на значении связанного имени
    задаются отдельно. В конкретном поиске оба вычисляют нормальную
    форму; в символическом чтении они применяют заданную подстановку.
    Обход сохраняет порядок и кратность: вклады соединяются
    конкатенацией слева направо. *)
(** Термы дают список логических имён образов листьев. Eigen-имена
    и константы вклада не дают. *)
Definition term_support_by (logical : variable -> runtime_term)
    (bound : runtime_term -> runtime_term) {B} (env : environment B)
    : term B -> list variable :=
  Terms.term_fold (fun x => term_logical_support (logical x))
    (fun _ => []) (fun b => term_logical_support (bound (env b)))
    (fun _ => []) (@app variable).

(** Взаимный обход охватывает все части вложенного [GRule].
    Новые связанные имена получают константу в окружении, а внешние
    значения сохраняются. Окружение телескопа применяется только
    к посылке и заключению. *)
Fixpoint goal_support_by (logical : variable -> runtime_term)
    (bound : runtime_term -> runtime_term)
    {B} (env : environment B) (g : RF.goal B) {struct g} : list variable :=
  (match g in RF.goal B0 return environment B0 -> list variable with
   | RF.GAtom _ t => fun e => term_support_by logical bound e t
   | RF.GEq a b => fun e =>
       term_support_by logical bound e a ++ term_support_by logical bound e b
   | RF.GTrue | RF.GFalse => fun _ => []
   | RF.GAnd a b | RF.GOr a b => fun e =>
       goal_support_by logical bound e a ++ goal_support_by logical bound e b
   | RF.GExists a | RF.GForall a => fun e =>
       goal_support_by logical bound
         (fun x => match x with None => Cst 0 | Some b => e b end) a
   | RF.GImplies d a => fun e =>
       clause_support_by logical bound e d ++ goal_support_by logical bound e a
   | RF.GRule q n a d k => fun e =>
       goal_support_by logical bound e q ++
       goal_support_by logical bound (RuleInstantiation.env_binders n e) a ++
       clause_support_by logical bound (RuleInstantiation.env_binders n e) d ++
       goal_support_by logical bound e k
   end) env
(** В программных формулах сначала учитывается тело, затем голова. *)
with clause_support_by (logical : variable -> runtime_term)
    (bound : runtime_term -> runtime_term)
    {B} (env : environment B) (d : RF.clause B) {struct d} : list variable :=
  (match d in RF.clause B0 return environment B0 -> list variable with
   | RF.DAtom _ t => fun e => term_support_by logical bound e t
   | RF.DImplies g _ t => fun e =>
       goal_support_by logical bound e g ++ term_support_by logical bound e t
   | RF.DForall a => fun e =>
       clause_support_by logical bound
         (fun x => match x with None => Cst 0 | Some b => e b end) a
   | RF.DAnd a b => fun e =>
       clause_support_by logical bound e a ++ clause_support_by logical bound e b
   end) env.
