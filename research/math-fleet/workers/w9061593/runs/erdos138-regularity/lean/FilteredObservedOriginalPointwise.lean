import ObservedOriginalSmallDifference
import OriginalBandTriangle
import ProjectedGenuineBandWeights

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open E138Regularity.OriginalWeightedNeighborhood

/-- The compactly filtered row is a pointwise genuine subweight, regardless
of the hidden probe outputs and whether or not the tuple is a good tuple. -/
theorem filtered_observed_original_pointwise {Z V K : Type*} [Fintype Z] [Fintype V]
    [AddCommGroup Z] [AddCommGroup V] [AddCommGroup K] [DecidableEq K]
    (μ : Z × V → ℝ) (s : Fin 4096 → Z × V) (v : V → K) (b : K) (W : Finset K)
    (wn : W.Nonempty) (np : ∀ x, 0 ≤ μ x) (cp : ∀ x, μ x ≤ 1)
    (tot : (∑ x, μ x) ≤ Fintype.card Z) (x : Z × V) :
    let q := observedOriginalWeight μ s x*bandTriangle W (v x.2-b)
    0 ≤ q ∧ q ≤ μ x := by
  classical
  intro q
  have pp : 0 < (Fintype.card Z:ℝ) := by exact_mod_cast Fintype.card_pos
  have edge := (pair_sums_probability_cap _ pp μ np cp tot).1
  let R (i y : Z × V) := normalizedPairSums (Fintype.card Z:ℝ) μ (i+y)
  have hit : 0 ≤ tupleHit R s x ∧ tupleHit R s x ≤ 1 :=
    ⟨prod_nonneg (fun j _ => (edge (s j+x)).1),
      prod_le_one (fun j _ => (edge (s j+x)).1) (fun j _ => (edge (s j+x)).2)⟩
  have tri := band_triangle_range W wn (v x.2-b)
  change 0 ≤ ((μ x)^2*tupleHit R s x)*bandTriangle W (v x.2-b) ∧ _ ≤ μ x
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) hit.1) tri.1
  · calc
      _ ≤ ((μ x)^2*tupleHit R s x)*1 := mul_le_mul_of_nonneg_left tri.2 (mul_nonneg (sq_nonneg _) hit.1)
      _ ≤ (μ x)^2*1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hit.2 (sq_nonneg _)
      _ ≤ μ x := by simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left (cp x) (np x)

end E138Regularity.PhysicalProbeSampling
