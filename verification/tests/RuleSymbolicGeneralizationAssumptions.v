(** Проверка предположений производственного модуля. *)
Require Import Rule.Preparation.RulePreparationSymbolicGeneralization.
From Stdlib Require Import List.
Import ListNotations.
Require Import Terms.
Require Rule.RuleFormulas.

Print Assumptions symbolic_derived_derive_ctx.

(** Порядок [GRule] — запрос, посылка, заключение, продолжение. Повтор
    сохраняется, новое имя телескопа пропускается, внешнее читается
    из окружения. *)
Example symbolic_support_preserves_order_and_duplicates :
  symbolic_goal_support (fun x => LVar x) (fun _ : unit => LVar (2, 0))
    (RuleFormulas.GRule (RuleFormulas.GAtom 0 (LVar (3, 0))) 1
      (RuleFormulas.GEq (BVar (Some tt)) (BVar None))
      (RuleFormulas.DAtom 0 (LVar (3, 0)))
      (RuleFormulas.GAtom 0 (LVar (1, 0)))) =
  [(3, 0); (2, 0); (3, 0); (1, 0)].
Proof. reflexivity. Qed.
