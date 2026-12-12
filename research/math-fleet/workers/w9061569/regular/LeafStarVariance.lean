import Mathlib

namespace Erdos552

/-- Equal-degree one-leave rows give the cross symmetry hypothesis; uniqueness
of original common neighbors then forces a single partner per marked row. -/
theorem leaf_star_partner_unique {V : Type*} (A : V → V → Prop)
    (f : V → V) (F : Set V)
    (hAdj : ∀ u ∈ F, A u (f u))
    (hcross : ∀ u ∈ F, ∀ v ∈ F, A u (f v) ↔ A v (f u))
    (hcodegree : ∀ {u v w z : V}, u ≠ v → w ≠ z →
      A u w → A v w → A u z → A v z → False)
    (u v : V) (hu : u ∈ F) (hv : v ∈ F) :
    A u (f v) ↔ f u = f v := by
  constructor
  · intro huv
    by_contra hne
    have hUV : u ≠ v := by
      intro he
      exact hne (congrArg f he)
    exact hcodegree hUV hne (hAdj u hu) ((hcross u hu v hv).mp huv)
      huv (hAdj v hv)
  · intro he
    rw [← he]
    exact hAdj u hu

theorem leaf_star_high_cap (a s ell K : ℕ)
    (h1 : a ≤ s) (h2 : a ≤ ell) (h3 : s + ell = K) :
    2 * a ≤ K := by omega

theorem leaf_star_weight (a c z : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : 0 < c) (hcz : c ≤ z) :
    a * (z-c)^2 ≤ c * (z-a)^2 := by
  have hsq : (z-c)^2 ≤ (z-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (show 0 ≤ 2*z-a-c by linarith)]
  exact le_trans (mul_le_mul_of_nonneg_right hac (sq_nonneg (z-c)))
    (mul_le_mul_of_nonneg_left hsq hc.le)

open scoped BigOperators in
theorem leaf_star_sum_cost {ι : Type*} (T : Finset ι) (a cost : ι → ℝ)
    (d V : ℝ) (h : ∀ i ∈ T, (33/100 : ℝ)*d*a i ≤ cost i)
    (hV : ∑ i ∈ T, cost i ≤ V) :
    (33/100 : ℝ)*d*(∑ i ∈ T, a i) ≤ V := by
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum h) hV

theorem leaf_star_finite_exception (d N f cheap centers V : ℝ)
    (hd : 0 < d) (hN : 0 ≤ N) (hf : 49*N ≤ 100*f)
    (hV : V ≤ 14*N*d/100) (hc : 33*d*cheap/100 ≤ V)
    (hgroups : f-cheap ≤ d*centers) :
    N ≤ 20*d*centers := by
  have hcheap : 33*cheap ≤ 14*N := by
    by_contra! hbad
    have hp := mul_pos hd (sub_pos.mpr hbad)
    nlinarith
  linarith

theorem leaf_star_stability_gap (q : ℝ) (hq : q ≤ 1/4) :
    (1/2-q)^2-q/4 ≥ 3/4*(1/4-q) := by
  nlinarith [sq_nonneg (q-1/4)]

theorem leaf_star_saturated_packing (c : ℝ)
    (h : (c-1)^2 ≤ c/2) : 1/2 ≤ c ∧ c ≤ 2 := by
  constructor
  · by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 2-c by linarith)]
  · by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < c-1/2 by linarith)]

end Erdos552

#print axioms Erdos552.leaf_star_partner_unique
#print axioms Erdos552.leaf_star_high_cap
#print axioms Erdos552.leaf_star_weight
#print axioms Erdos552.leaf_star_sum_cost
#print axioms Erdos552.leaf_star_finite_exception
#print axioms Erdos552.leaf_star_stability_gap
#print axioms Erdos552.leaf_star_saturated_packing
