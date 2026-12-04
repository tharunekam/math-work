import C4IndependentCounting
import C4AnchorCapacity

/-!
# The square anchor-capacity bound for actual C4-free graphs

The anchor and index sets may overlap and need not be independent. Only the
sets themselves are finite; the ambient vertex type need not be finite.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Neighbors of a vertex restricted to a specified finite anchor set. -/
noncomputable def neighborsInFinset (T : Finset V) (b : V) : Finset V := by
  classical
  exact T.filter (fun i => G.Adj b i)

@[simp] theorem mem_neighborsInFinset {T : Finset V} {b i : V} :
    i ∈ neighborsInFinset G T b ↔ i ∈ T ∧ G.Adj b i := by
  classical
  simp only [neighborsInFinset, Finset.mem_filter]

theorem neighborsInFinset_subset (T : Finset V) (b : V) :
    neighborsInFinset G T b ⊆ T := by
  intro i hi
  exact ((mem_neighborsInFinset G).mp hi).1

/-- Common-neighbor uniqueness makes the restricted supports a linear system. -/
theorem neighborsInFinset_inter_card_le_one_of_common_unique [DecidableEq V]
    (hunique : CommonNeighborUnique G) (T : Finset V) {b c : V} (hbc : b ≠ c) :
    (neighborsInFinset G T b ∩ neighborsInFinset G T c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := Finset.mem_inter.mp hi
  have hj' := Finset.mem_inter.mp hj
  exact hunique hbc
    ((mem_neighborsInFinset G).mp hi'.1).2
    ((mem_neighborsInFinset G).mp hi'.2).2
    ((mem_neighborsInFinset G).mp hj'.1).2
    ((mem_neighborsInFinset G).mp hj'.2).2

/-- The intersection bound uses Mathlib's actual non-induced C4 exclusion. -/
theorem neighborsInFinset_inter_card_le_one [DecidableEq V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) (T : Finset V)
    {b c : V} (hbc : b ≠ c) :
    (neighborsInFinset G T b ∩ neighborsInFinset G T c).card ≤ 1 :=
  neighborsInFinset_inter_card_le_one_of_common_unique G
    ((not_cycleFour_contained_iff G).mp hC4) T hbc

/--
If every vertex of `B` has at least `r ≥ 2` neighbors in `T`, and `|T| < r²`,
then `|B| ≤ |T|`. No independence or disjointness hypothesis is needed.
-/
theorem c4free_anchor_card_le_of_card_lt_sq
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (B T : Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hdegree : ∀ b ∈ B, r ≤ (neighborsInFinset G T b).card)
    (hsmall : T.card < r ^ 2) : B.card ≤ T.card := by
  classical
  apply linear_support_card_le_of_card_lt_sq B T (neighborsInFinset G T) r hr
  · intro b _hb
    exact neighborsInFinset_subset G T b
  · exact hdegree
  · intro b _hb c _hc hbc
    exact neighborsInFinset_inter_card_le_one G hC4 T hbc
  · exact hsmall

end Erdos159Research
