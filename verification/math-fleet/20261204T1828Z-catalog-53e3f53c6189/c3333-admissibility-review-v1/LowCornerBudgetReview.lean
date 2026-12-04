import PhysicalBudgetNormalization35Review

/-!
Finite and physical reduction of a hypothetical corner total below twelve.

Only the already explicit individual and adjacent-corner lower bounds are used.
No physical corner inequality is asserted here. The conclusion identifies the
two cap shapes used by the saved A0/A2/B certificates. Its final application
retains the exact-fifteen-hole hypothesis and a genuine whole-packing D4 map.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294
open Packing35.BudgetNormalization

namespace Packing35.LowCornerBudgetReview

def LowBudget (b : Budget) : Prop :=
  2 ≤ b.1 ∧ 2 ≤ b.2.1 ∧ 2 ≤ b.2.2.1 ∧ 2 ≤ b.2.2.2 ∧
  5 ≤ b.1 + b.2.1 ∧ 5 ≤ b.1 + b.2.2.1 ∧
  5 ≤ b.2.1 + b.2.2.2 ∧ 5 ≤ b.2.2.1 + b.2.2.2 ∧
  total b ≤ 11

instance lowBudgetDecidable : DecidablePred LowBudget := fun b => by
  unfold LowBudget total
  infer_instance

/-- Case A is exact (2,3,3,3). Case B has NW=SE=2, NE=3 and SW≤4.
    Case B intentionally includes the total-ten vector (2,3,3,2). -/
def LowNormalForm (b : Budget) : Prop :=
  b = (2,3,3,3) ∨
    (b.1 = 2 ∧ b.2.1 = 3 ∧ b.2.2.1 ≤ 4 ∧ b.2.2.2 = 2)

instance lowNormalFormDecidable : DecidablePred LowNormalForm := fun b => by
  unfold LowNormalForm
  infer_instance

abbrev SmallBudget := Quad (Fin 6)

def unpack (b : SmallBudget) : Budget :=
  (b.1.val,b.2.1.val,b.2.2.1.val,b.2.2.2.val)

theorem low_coordinate_bounds (b : Budget) (low : LowBudget b) :
    b.1 < 6 ∧ b.2.1 < 6 ∧ b.2.2.1 < 6 ∧ b.2.2.2 < 6 := by
  rcases b with ⟨a,b,c,d⟩
  dsimp [LowBudget,total] at low ⊢
  omega

/-- A kernel decision on 6^4 bounded tuples and the actual eight D4 actions.
    It includes all ten directed low-budget vectors, not only total eleven. -/
theorem finite_low_cases :
    ∀ b : SmallBudget, LowBudget (unpack b) →
      ∃ g : D4, LowNormalForm (act g (unpack b)) := by
  decide +kernel

/-- The bounded calculation applies to every natural-number budget satisfying
    the stated inequalities; the coordinate bound is proved above. -/
theorem low_budget_cases (b : Budget) (low : LowBudget b) :
    ∃ g : D4, LowNormalForm (act g b) := by
  obtain ⟨ha,hb,hc,hd⟩ := low_coordinate_bounds b low
  let bounded : SmallBudget :=
    (⟨b.1,ha⟩,⟨b.2.1,hb⟩,⟨b.2.2.1,hc⟩,⟨b.2.2.2,hd⟩)
  have same : unpack bounded = b := by
    rcases b with ⟨a,b,c,d⟩
    rfl
  have lowBounded : LowBudget (unpack bounded) := by
    simpa only [same] using low
  simpa only [same] using finite_low_cases bounded lowBounded

/-- The D4 witness is realized by an actual transform of all whole tiles.
    No symmetry property of the original family is assumed. -/
theorem physical_low_cases (F : Family) (packing : IsPacking 35 F)
    (low : LowBudget (PhysicalSymmetryReview.budgets F)) :
    ∃ g : D4,
      IsPacking 35 (PhysicalBudgetNormalizationReview.transform g F) ∧
      (PhysicalBudgetNormalizationReview.transform g F).card = F.card ∧
      (holes 35 (PhysicalBudgetNormalizationReview.transform g F)).card =
        (holes 35 F).card ∧
      LowNormalForm (PhysicalSymmetryReview.budgets
        (PhysicalBudgetNormalizationReview.transform g F)) := by
  obtain ⟨g,normal⟩ := low_budget_cases (PhysicalSymmetryReview.budgets F) low
  obtain ⟨legal,sameTiles,sameHoles⟩ :=
    PhysicalBudgetNormalizationReview.transform_preserves g F packing
  refine ⟨g,legal,sameTiles,sameHoles,?_⟩
  simpa only [PhysicalBudgetNormalizationReview.transform_budgets] using normal

/-- Exact-fifteen-hole application of the same exhaustive low-budget reduction.
    The adjacent and individual lower bounds remain explicit in LowBudget. -/
theorem physical_fifteen_low_cases (F : Family) (packing : IsPacking 35 F)
    (fifteen : (holes 35 F).card = 15)
    (low : LowBudget (PhysicalSymmetryReview.budgets F)) :
    ∃ g : D4,
      IsPacking 35 (PhysicalBudgetNormalizationReview.transform g F) ∧
      (PhysicalBudgetNormalizationReview.transform g F).card = F.card ∧
      (holes 35 (PhysicalBudgetNormalizationReview.transform g F)).card = 15 ∧
      LowNormalForm (PhysicalSymmetryReview.budgets
        (PhysicalBudgetNormalizationReview.transform g F)) := by
  obtain ⟨g,legal,sameTiles,sameHoles,normal⟩ := physical_low_cases F packing low
  exact ⟨g,legal,sameTiles,sameHoles.trans fifteen,normal⟩

#print axioms low_coordinate_bounds
#print axioms finite_low_cases
#print axioms low_budget_cases
#print axioms physical_low_cases
#print axioms physical_fifteen_low_cases
end Packing35.LowCornerBudgetReview
