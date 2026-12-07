import FleetHelpers.SubsetSampling
import Mathlib.Tactic.NormNum

namespace FleetHelpers.MarkedPairSampling
open Finset SubsetSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eight unmarked vertices are sampled. Core triples and each of the two
endpoint links have different containment multiplicities. A positive local
deficit can be retained sample by sample. -/
theorem eightSampleBound
    (core left right : Finset (Finset V)) (deficit : Finset V → ℕ)
    (hc : ∀ e ∈ core, e.card = 3)
    (hl : ∀ e ∈ left, e.card = 2) (hr : ∀ e ∈ right, e.card = 2)
    (localBound : ∀ S ∈ (univ : Finset V).powersetCard 8,
      (inside core S).card + (inside left S).card + (inside right S).card + deficit S ≤ 72) :
    core.card * (Fintype.card V - 3).choose 5 +
    (left.card + right.card) * (Fintype.card V - 2).choose 6 +
    (∑ S ∈ (univ : Finset V).powersetCard 8, deficit S) ≤
      (Fintype.card V).choose 8 * 72 := by
  classical
  have summed := sum_le_sum localBound
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    incidence core 3 8 (by decide) hc, incidence left 2 8 (by decide) hl,
    incidence right 2 8 (by decide) hr] at summed
  simpa [Nat.add_mul, card_powersetCard, Nat.add_assoc] using summed

/-- If the marked links disagree on a given pair, all eight-sets containing
that pair contribute at least one unit to the deficit. -/
theorem oneDisagreement
    (core left right : Finset (Finset V)) (pair : Finset V)
    (hp : pair.card = 2)
    (hc : ∀ e ∈ core, e.card = 3)
    (hl : ∀ e ∈ left, e.card = 2) (hr : ∀ e ∈ right, e.card = 2)
    (localBound : ∀ S ∈ (univ : Finset V).powersetCard 8,
      (inside core S).card + (inside left S).card + (inside right S).card +
      (if pair ⊆ S then 1 else 0) ≤ 72) :
    core.card * (Fintype.card V - 3).choose 5 +
    (left.card + right.card + 1) * (Fintype.card V - 2).choose 6 ≤
      (Fintype.card V).choose 8 * 72 := by
  classical
  have result := eightSampleBound core left right _ hc hl hr localBound
  have one : (∑ S ∈ (univ : Finset V).powersetCard 8,
      if pair ⊆ S then 1 else 0 : ℕ) = (Fintype.card V - 2).choose 6 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [card_filter_powersetCard_subset pair univ 8 (subset_univ pair) (by omega), card_univ, hp] 
    norm_num
  rw [one] at result
  simpa [Nat.add_mul, Nat.add_assoc] using result

end FleetHelpers.MarkedPairSampling
