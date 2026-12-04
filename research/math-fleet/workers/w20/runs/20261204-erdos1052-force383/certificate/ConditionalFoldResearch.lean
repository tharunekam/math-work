import Mathlib

/- Refactoring equivalence for a conditional fold and filtering first; research only. -/
namespace FleetCertificate

theorem conditional_fold_filter {α β : Type*} (P : α → Prop) [DecidablePred P]
    (step : β → α → β) (xs : List α) (b : β) :
    xs.foldl (fun acc a => if P a then step acc a else acc) b =
      (xs.filter (fun a => decide (P a))).foldl step b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    by_cases hin : P a
    · have hit : decide (P a) = true := decide_eq_true hin
      simp only [List.filter_cons_of_pos (p := fun x => decide (P x)) (a := a) hit,
        List.foldl_cons, if_pos hin]
      exact ih (step b a)
    · have miss : ¬ decide (P a) = true := fun h => hin (of_decide_eq_true h)
      simp only [List.filter_cons_of_neg (p := fun x => decide (P x)) (a := a) miss,
        List.foldl_cons, if_neg hin]
      exact ih b

#print axioms conditional_fold_filter

end FleetCertificate
