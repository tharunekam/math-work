import CubicInverseCore
import WeightedPoorPartnerCore

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open OMA.AP4Counting

/-- The verified four-popular-sums path injection can be applied to a
weighted near-full core, with every intermediate still an actual vertex. -/
theorem difference_bound_from_weighted_intermediates {K : Type*} [Fintype K]
    [AddCommGroup K] [DecidableEq K] (C D : Finset K) (Y : K → ℝ)
    (poor : K → K → Prop) {ω τ : ℝ} (tp : 0 ≤ τ)
    (cap : ∀ x, Y x ≤ 1)
    (between : ∀ x ∈ C, ∀ y ∈ C, ω ≤ ∑ w : K, if ¬poor x w ∧ ¬poor y w then Y w else 0)
    (neighbors : ∀ x w, ¬poor x w → τ ≤ ((sumCommonNeighbors univ D id id x w).card:ℝ)) :
    ((C-C).card:ℝ)*(ω*τ^2) ≤ (D.card:ℝ)^4 := by
  classical
  have paths (x : K) (hx : x ∈ C) (y : K) (hy : y ∈ C) :
      ω*τ^2 ≤ ((fourSumPaths univ univ D id id x y).card:ℝ) := by
    let W := univ.filter fun w => ¬poor x w ∧ ¬poor y w
    have size : ω ≤ (W.card:ℝ) := by
      calc
        _ ≤ ∑ w : K, if ¬poor x w ∧ ¬poor y w then Y w else 0 := between x hx y hy
        _ ≤ ∑ w : K, if ¬poor x w ∧ ¬poor y w then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro w _
          split_ifs <;> first | exact cap w | exact le_rfl
        _ = _ := by simp [W,Finset.sum_boole]
    calc
      _ ≤ (W.card:ℝ)*τ^2 := mul_le_mul_of_nonneg_right size (sq_nonneg τ)
      _ ≤ ((fourSumPaths univ W D id id x y).card:ℝ) :=
        fourSumPaths_card_lower univ W D id id x y τ tp
          (fun w hw => neighbors x w (mem_filter.mp hw).2.1)
          (fun w hw => neighbors y w (mem_filter.mp hw).2.2)
      _ ≤ _ := by
        exact_mod_cast (Finset.card_le_card
          (fourSumPaths_mono_intermediates univ W univ D id id x y (subset_univ _)))
  simpa using difference_bound_of_paths univ univ C D id id (fun _ _ h => h) (fun _ _ h => h)
    (ω*τ^2) paths

/-- The actual near-full observed core has small difference set. No minimum
right-atom cutoff is used, so its quantitative bound is independent of ε
once ε≤1/4. The total cardinality of the physical ambient group is p. -/
theorem dense_weighted_popular_sum_core {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
    {p δ θ ε : ℝ} (pp : 0 < p) (dp : 0 < δ) (tp : 0 < θ) (ep : 0 < ε) (es : ε ≤ 1/4)
    (L Y r : K → ℝ) (nl : ∀ i, 0 ≤ L i) (cl : ∀ i, L i ≤ 1)
    (ny : ∀ x, 0 ≤ Y x) (cy : ∀ x, Y x ≤ 1) (nr : ∀ x, 0 ≤ r x) (cr : ∀ x, r x ≤ 1)
    (lmin : δ*p ≤ ∑ i, L i) (lmax : (∑ i, L i) ≤ p) (rmax : (∑ s, r s) ≤ p)
    (yp : 0 < ∑ x, Y x)
    (poor : K → K → Prop)
    (sound : ∀ x w, ¬poor x w → θ*(∑ i, L i) ≤ ∑ i, L i*(r (i+x)*r (i+w)))
    (bad : (∑ x, ∑ y, if poor x y then Y x*Y y else 0) ≤ ε^2*(∑ x, Y x)^2) :
    let b := ∑ x, Y x
    let τ := θ*δ
    ∃ C : Finset K, (∀ x ∈ C, 0 < Y x) ∧ (∑ x : K, if x ∈ C then 0 else Y x) ≤ ε*b ∧
      ((C-C).card:ℝ) * ((b/2)*(τ*p/2)^2) ≤ (4*p/τ)^4 := by
  classical
  intro b τ
  have τp : 0 < τ := mul_pos tp dp
  let D := univ.filter fun s => τ/4 ≤ r s
  obtain ⟨C,live,loss,between⟩ := trim_weighted_poor_partners Y poor ep ny yp bad
  refine ⟨C,live,?_,?_⟩
  · apply le_trans _ loss
    apply sum_le_sum
    intro x _
    by_cases hx : x∈C <;> simp [hx]
  have nb (x w : K) (hw : ¬poor x w) : τ*p/2 ≤ ((sumCommonNeighbors univ D id id x w).card:ℝ) := by
    have input : τ*p ≤ ∑ i, L i*(r (i+x)*r (i+w)) := by
      calc
        _ = θ*(δ*p) := by dsimp only [τ]; ring
        _ ≤ θ*(∑ i, L i) := mul_le_mul_of_nonneg_left lmin tp.le
        _ ≤ _ := sound x w hw
    have h := popular_original_common_neighbors L (fun i => r (i+x)) (fun i => r (i+w))
      pp τp.le nl cl (fun _ => nr _) (fun _ => cr _) (fun _ => nr _) (fun _ => cr _) lmax input
    simpa [sumCommonNeighbors,D] using h
  have common (x : K) (hx : x ∈ C) (y : K) (hy : y ∈ C) :
      b/2 ≤ ∑ w : K, if ¬poor x w ∧ ¬poor y w then Y w else 0 := by
    apply le_trans _ (between x hx y hy)
    nlinarith [mul_nonneg (show 0 ≤ 1/4-ε by linarith) yp.le]
  have bounds := difference_bound_from_weighted_intermediates C D Y poor
    (show 0 ≤ τ*p/2 by positivity) cy common nb
  apply bounds.trans
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 4
  apply (le_div_iff₀ τp).mpr
  have counted : (D.card:ℝ)*(τ/4) ≤ p := by
    calc
      _ = ∑ _s ∈ D, τ/4 := by simp
      _ ≤ ∑ s ∈ D, r s := sum_le_sum (fun s hs => (mem_filter.mp hs).2)
      _ ≤ ∑ s : K, r s := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => nr s)
      _ ≤ _ := rmax
  linarith

end E138Regularity.PhysicalProbeSampling
