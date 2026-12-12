import Mathlib

namespace Erdos552

theorem srg_zero_wedge_pointwise (l c lam : ℝ) (hc : c ≤ l-1) :
    |l-1-lam| ≤ l-1-c + |c-lam| := by
  have he : l-1-lam = (l-1-c)+(c-lam) := by ring
  rw [he]
  calc
    |l-1-c + (c-lam)| ≤ |l-1-c| + |c-lam| := abs_add_le _ _
    _ = l-1-c + |c-lam| := by rw [abs_of_nonneg (sub_nonneg.mpr hc)]

theorem srg_zero_level_gap (r s : ℤ) (x y : ℝ)
    (hrs : r < s) (hxy : x-y = (s : ℝ)-(r : ℝ))
    (hx : x ≤ 1) (hy : 0 ≤ y) :
    x = 1 ∧ y = 0 ∧ s = r+1 := by
  have hi : r+1 ≤ s := by omega
  have hr : (r : ℝ)+1 ≤ (s : ℝ) := by exact_mod_cast hi
  have h1 : x = 1 := by linarith
  have h2 : y = 0 := by linarith
  have h3 : (s : ℝ) = (r : ℝ)+1 := by linarith
  exact ⟨h1,h2,by exact_mod_cast h3⟩

theorem srg_zero_one_class_impossible (r : ℤ)
    (h0 : 0 ≤ (3 : ℝ)/2-2*(r : ℝ))
    (h1 : (3 : ℝ)/2-2*(r : ℝ) ≤ 1) : False := by
  by_cases hr : r ≤ 0
  · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    linarith
  · have hi : 1 ≤ r := by omega
    have hi' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
    linarith

theorem srg_zero_balanced (r : ℤ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h : 2*(r : ℝ)+p = 1/2) : r = 0 ∧ p = 1/2 := by
  have hr : r = 0 := by
    by_contra hn
    by_cases hneg : r < 0
    · have hi : r ≤ -1 := by omega
      have hi' : (r : ℝ) ≤ -1 := by exact_mod_cast hi
      linarith
    · have hi : 1 ≤ r := by omega
      have hi' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
      linarith
  refine ⟨hr, ?_⟩
  rw [hr] at h
  norm_num at h
  exact h

theorem srg_zero_odd_vertex_cost (l lam m eps : ℝ)
    (hl : 1 ≤ l) (hu : l ≤ eps*m) (hLam : (1-eps)*m ≤ lam)
    (hm : 0 ≤ m) (heps : eps ≤ 1/2) :
    (1-2*eps)*m ≤ l*|l-1-lam| := by
  have hb : 0 ≤ (1-2*eps)*m := mul_nonneg (by linarith) hm
  have hc : (1-2*eps)*m ≤ -(l-1-lam) := by nlinarith only [hu,hLam]
  have hn : l-1-lam ≤ 0 := by linarith
  rw [abs_of_nonpos hn]
  have hp := mul_nonneg (sub_nonneg.mpr hl) (neg_nonneg.mpr hn)
  nlinarith only [hc,hp]

end Erdos552

#print axioms Erdos552.srg_zero_wedge_pointwise
#print axioms Erdos552.srg_zero_level_gap
#print axioms Erdos552.srg_zero_one_class_impossible
#print axioms Erdos552.srg_zero_balanced
#print axioms Erdos552.srg_zero_odd_vertex_cost
