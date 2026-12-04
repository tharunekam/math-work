import BudgetNormalization35Review
import PhysicalSymmetry35Review

/-!
# Physical realization of the finite forty-case budget normalization

UNCOMPILED SOURCE. This module joins two separately prepared source modules;
no elaboration, kernel acceptance, or target-level refutation is claimed.

Every named D4 operation is implemented by physical transpose and row
reflection of whole tile families. The main reduction assumes both an actual
`IsPacking 35 F` and the explicit finite predicate on its actual corner counts.
It does not derive the corner lower bounds, adjacent-pair lower bounds, or the
twelve-corner-hole lower bound. No certificate or CNF symmetry is used.

The whole-board hole count is preserved. The finite module's arithmetic
`cross = 15 - cornerTotal` is not identified here with a physical cross count.
-/

open OMA.S_oeis_a214294

namespace Packing35.PhysicalBudgetNormalizationReview

def transposeFamily (F : Family) : Family :=
  PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F

def reflectFamily (F : Family) : Family :=
  PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.reflectCell F

/-- Function composition order is outermost first, matching the finite action.
T is transpose and R is row reflection. Rot90 is R after T. -/
def transform : BudgetNormalization.D4 → Family → Family
  | .identity, F => F
  | .rot90, F => reflectFamily (transposeFamily F)
  | .rot180, F => reflectFamily (transposeFamily (reflectFamily (transposeFamily F)))
  | .rot270, F => transposeFamily (reflectFamily F)
  | .reflectRows, F => reflectFamily F
  | .reflectColumns, F => transposeFamily (reflectFamily (transposeFamily F))
  | .transpose, F => transposeFamily F
  | .antiTranspose, F => reflectFamily (transposeFamily (reflectFamily F))

/-- Actual packing, number of tiles, and number of board holes are preserved. -/
def Preserves (f : Family → Family) : Prop :=
  ∀ F : Family, IsPacking 35 F →
    IsPacking 35 (f F) ∧ (f F).card = F.card ∧
      (holes 35 (f F)).card = (holes 35 F).card

theorem identity_preserves : Preserves (fun F => F) := by
  intro F packing
  exact ⟨packing, rfl, rfl⟩

theorem transposeFamily_preserves : Preserves transposeFamily := by
  intro F packing
  exact PhysicalSymmetryReview.transpose_preserves packing

theorem reflectFamily_preserves : Preserves reflectFamily := by
  intro F packing
  exact PhysicalSymmetryReview.reflect_preserves packing

theorem preserves_comp (f g : Family → Family)
    (hf : Preserves f) (hg : Preserves g) :
    Preserves (fun F => f (g F)) := by
  intro F packing
  obtain ⟨gPacking, gTiles, gHoles⟩ := hg F packing
  obtain ⟨fgPacking, fgTiles, fgHoles⟩ := hf (g F) gPacking
  exact ⟨fgPacking, fgTiles.trans gTiles, fgHoles.trans gHoles⟩

/-- All eight physical transforms preserve the relevant packing quantities. -/
theorem transform_preserves (g : BudgetNormalization.D4) : Preserves (transform g) := by
  have hRT : Preserves (fun F => reflectFamily (transposeFamily F)) :=
    preserves_comp reflectFamily transposeFamily
      reflectFamily_preserves transposeFamily_preserves
  have hTR : Preserves (fun F => transposeFamily (reflectFamily F)) :=
    preserves_comp transposeFamily reflectFamily
      transposeFamily_preserves reflectFamily_preserves
  cases g with
  | identity => exact identity_preserves
  | rot90 => exact hRT
  | rot180 =>
      change Preserves (fun F =>
        reflectFamily (transposeFamily (reflectFamily (transposeFamily F))))
      exact preserves_comp
        (fun F => reflectFamily (transposeFamily F))
        (fun F => reflectFamily (transposeFamily F)) hRT hRT
  | rot270 => exact hTR
  | reflectRows => exact reflectFamily_preserves
  | reflectColumns =>
      change Preserves (fun F => transposeFamily (reflectFamily (transposeFamily F)))
      exact preserves_comp transposeFamily
        (fun F => reflectFamily (transposeFamily F)) transposeFamily_preserves hRT
  | transpose => exact transposeFamily_preserves
  | antiTranspose =>
      change Preserves (fun F => reflectFamily (transposeFamily (reflectFamily F)))
      exact preserves_comp reflectFamily
        (fun F => transposeFamily (reflectFamily F)) reflectFamily_preserves hTR

theorem transform_isPacking (g : BudgetNormalization.D4) (F : Family)
    (packing : IsPacking 35 F) : IsPacking 35 (transform g F) :=
  (transform_preserves g F packing).1

theorem transform_card (g : BudgetNormalization.D4) (F : Family)
    (packing : IsPacking 35 F) : (transform g F).card = F.card :=
  (transform_preserves g F packing).2.1

theorem transform_holes_card (g : BudgetNormalization.D4) (F : Family)
    (packing : IsPacking 35 F) :
    (holes 35 (transform g F)).card = (holes 35 F).card :=
  (transform_preserves g F packing).2.2

/-- Exact connection between physical corner counts and the finite D4 action.
The tuple order on both sides is NW, NE, SW, SE. -/
theorem transform_budgets (g : BudgetNormalization.D4) (F : Family) :
    PhysicalSymmetryReview.budgets (transform g F) =
      BudgetNormalization.act g (PhysicalSymmetryReview.budgets F) := by
  cases g <;>
    simp only [transform, transposeFamily, reflectFamily,
      PhysicalSymmetryReview.transpose_budgets,
      PhysicalSymmetryReview.reflect_budgets, BudgetNormalization.act]

theorem transform_admissible (g : BudgetNormalization.D4) (F : Family)
    (admissible : BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets F)) :
    BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets (transform g F)) := by
  rw [transform_budgets]
  exact BudgetNormalization.admissible_act g _ admissible

/-- The physically transformed family chosen by the finite normalizer. -/
def normalizeFamily (F : Family) : Family :=
  transform (BudgetNormalization.normalizingSymmetry (PhysicalSymmetryReview.budgets F)) F

theorem normalizeFamily_budgets (F : Family) :
    PhysicalSymmetryReview.budgets (normalizeFamily F) =
      BudgetNormalization.normalize (PhysicalSymmetryReview.budgets F) :=
  transform_budgets _ _

theorem normalizeFamily_preserves (F : Family) (packing : IsPacking 35 F) :
    IsPacking 35 (normalizeFamily F) ∧
      (normalizeFamily F).card = F.card ∧
      (holes 35 (normalizeFamily F)).card = (holes 35 F).card :=
  transform_preserves _ F packing

theorem normalizeFamily_budget_case (F : Family)
    (admissible : BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets F)) :
    PhysicalSymmetryReview.budgets (normalizeFamily F) ∈ BudgetNormalization.representatives := by
  rw [normalizeFamily_budgets]
  exact BudgetNormalization.normalize_mem_representatives _ admissible

/-- Conditional physical forty-case reduction; all lower-bound hypotheses are
retained explicitly in `admissible`. No representative is excluded here. -/
theorem physical_normal_form (F : Family) (packing : IsPacking 35 F)
    (admissible : BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets F)) :
    IsPacking 35 (normalizeFamily F) ∧
      (normalizeFamily F).card = F.card ∧
      (holes 35 (normalizeFamily F)).card = (holes 35 F).card ∧
      PhysicalSymmetryReview.budgets (normalizeFamily F) ∈ BudgetNormalization.representatives := by
  obtain ⟨normalizedPacking, sameTiles, sameHoles⟩ := normalizeFamily_preserves F packing
  exact ⟨normalizedPacking, sameTiles, sameHoles, normalizeFamily_budget_case F admissible⟩

/-- The D4 witness is the actual computable normalizing symmetry, and its
physical realization preserves the packing and its two relevant cardinalities. -/
theorem physical_forty_case_reduction (F : Family) (packing : IsPacking 35 F)
    (admissible : BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets F)) :
    ∃ g : BudgetNormalization.D4,
      IsPacking 35 (transform g F) ∧
      (transform g F).card = F.card ∧
      (holes 35 (transform g F)).card = (holes 35 F).card ∧
      PhysicalSymmetryReview.budgets (transform g F) ∈ BudgetNormalization.representatives :=
  ⟨BudgetNormalization.normalizingSymmetry (PhysicalSymmetryReview.budgets F),
    physical_normal_form F packing admissible⟩

/-- The same physical representative can be chosen for an exact-fifteen-hole
packing; the geometric admissibility assumptions are still explicit. -/
theorem physical_fifteen_hole_case_reduction (F : Family) (packing : IsPacking 35 F)
    (admissible : BudgetNormalization.Admissible (PhysicalSymmetryReview.budgets F))
    (fifteen : (holes 35 F).card = 15) :
    ∃ G : Family, IsPacking 35 G ∧ G.card = F.card ∧
      (holes 35 G).card = 15 ∧
      PhysicalSymmetryReview.budgets G ∈ BudgetNormalization.representatives := by
  obtain ⟨normalizedPacking, sameTiles, sameHoles, representative⟩ :=
    physical_normal_form F packing admissible
  exact ⟨normalizeFamily F, normalizedPacking, sameTiles,
    sameHoles.trans fifteen, representative⟩

end Packing35.PhysicalBudgetNormalizationReview

#print axioms Packing35.PhysicalBudgetNormalizationReview.identity_preserves
#print axioms Packing35.PhysicalBudgetNormalizationReview.transposeFamily_preserves
#print axioms Packing35.PhysicalBudgetNormalizationReview.reflectFamily_preserves
#print axioms Packing35.PhysicalBudgetNormalizationReview.preserves_comp
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_preserves
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_isPacking
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_card
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_holes_card
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_budgets
#print axioms Packing35.PhysicalBudgetNormalizationReview.transform_admissible
#print axioms Packing35.PhysicalBudgetNormalizationReview.normalizeFamily_budgets
#print axioms Packing35.PhysicalBudgetNormalizationReview.normalizeFamily_preserves
#print axioms Packing35.PhysicalBudgetNormalizationReview.normalizeFamily_budget_case
#print axioms Packing35.PhysicalBudgetNormalizationReview.physical_normal_form
#print axioms Packing35.PhysicalBudgetNormalizationReview.physical_forty_case_reduction
#print axioms Packing35.PhysicalBudgetNormalizationReview.physical_fifteen_hole_case_reduction
