import CoverageCore
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace Erdos132.NineCatalogueCounts
open Erdos132.Coverage

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def code (model : Fin 4) : Nat :=
  if model = 0 then 3147022743509375416464
  else if model = 1 then 696431585994286357392
  else if model = 2 then 2268414264231282321924
  else 4718767191127854824292

def label (model : Fin 4) (i j : Fin 9) : Fin 4 :=
  packed 9 (code model) (lower i j) (upper i j)

def multiplicity (model r : Fin 4) : Nat :=
  Fintype.card {e : Fin 9 × Fin 9 // e.1 ≠ e.2 ∧ label model e.1 e.2 = r} / 2

def rowDegree (model : Fin 4) (i : Fin 9) (r : Fin 4) : Nat :=
  Fintype.card {j : Fin 9 // i ≠ j ∧ label model i j = r}

/-- Three distinct colours have canonical unordered multiplicity from one to nine. -/
theorem three_light (model : Fin 4) :
    ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (0 < multiplicity model a ∧ multiplicity model a ≤ 9) ∧
      (0 < multiplicity model b ∧ multiplicity model b ≤ 9) ∧
      (0 < multiplicity model c ∧ multiplicity model c ≤ 9) := by
  revert model
  decide

theorem representatives : ∀ model r : Fin 4, ∃ i j : Fin 9, i < j ∧ packed 9 (code model) i j = r := by decide

theorem all_used : ∀ model r : Fin 4, 0 < multiplicity model r := by decide

/-- The unique retained model with every multiplicity at most eleven has
exactly two neighbours of each colour at each vertex. -/
theorem regular_if_small : ∀ model : Fin 4, (∀ r, multiplicity model r ≤ 11) →
    ∀ i r, rowDegree model i r = 2 := by decide

end Erdos132.NineCatalogueCounts

#print axioms Erdos132.NineCatalogueCounts.three_light
#print axioms Erdos132.NineCatalogueCounts.representatives
#print axioms Erdos132.NineCatalogueCounts.all_used
#print axioms Erdos132.NineCatalogueCounts.regular_if_small
