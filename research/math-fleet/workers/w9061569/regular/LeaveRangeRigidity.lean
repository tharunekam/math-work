import Mathlib

namespace Erdos552

/-- Orient a distinct-degree pair positively and retain the minimum degree gap. -/
theorem leave_range_pair_bound (m h r d b : ℝ)
    (hh : 0 < h) (hr : 0 ≤ r) (hd : h ≤ d)
    (hb : b ≤ r) (hm : r ≤ m*h) :
    ((m*h-r)*d)^2 ≤ (h*(m*d-b))^2 := by
  have h0 : 0 ≤ (m*h-r)*d :=
    mul_nonneg (sub_nonneg.mpr hm) (le_trans (le_of_lt hh) hd)
  have hb' : h*b ≤ r*d := calc
    h*b ≤ h*r := mul_le_mul_of_nonneg_left hb (le_of_lt hh)
    _ = r*h := by ring
    _ ≤ r*d := mul_le_mul_of_nonneg_left hd hr
  have h1 : (m*h-r)*d ≤ h*(m*d-b) := by nlinarith
  have h2 : 0 ≤ h*(m*d-b) := h0.trans h1
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg h2 h0)]

/-- The exact strict order inequality for a nonregular graph of narrow leave range,
after the graph-level pair-norm and local row-budget extractions. -/
theorem leave_range_irregular_order (N t m D M s r h : ℝ)
    (ht : 1 ≤ t) (hh : 0 < h) (hm : t < m)
    (hr : 0 ≤ r) (hsmall : r ≤ t*h)
    (hs : t*(t+1) ≤ s) (hD : t*D ≤ s+r)
    (hN : s+M=N-1) (hcap : (m*h-r)^2 ≤ (D-1+M)*h^2) :
    t*(t*h-r)^2 < t*h^2*(N-1-t^2)+r*h^2 := by
  have ht0 : 0 < t := by linarith
  have hdiff : t*h < m*h := mul_lt_mul_of_pos_right hm hh
  have hleft : 0 ≤ t*h-r := sub_nonneg.mpr hsmall
  have hright : 0 < m*h-r := by linarith
  have hsquare : (t*h-r)^2 < (m*h-r)^2 := by
    have hp := mul_pos (sub_pos.mpr (show t*h-r < m*h-r by linarith))
      (add_pos_of_nonneg_of_pos hleft hright)
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ t-1 by linarith)
  have hbudget : t*(D-1+M) ≤ t*(N-1)-t^3+r := by
    nlinarith [congrArg (fun x : ℝ => t*x) hN]
  calc
    t*(t*h-r)^2 < t*((D-1+M)*h^2) :=
      mul_lt_mul_of_pos_left (hsquare.trans_le hcap) ht0
    _ = (t*(D-1+M))*h^2 := by ring
    _ ≤ (t*(N-1)-t^3+r)*h^2 :=
      mul_le_mul_of_nonneg_right hbudget (sq_nonneg h)
    _ = _ := by ring

/-- A weighted collection of local lower bounds preserves the aggregate budget. -/
theorem leave_range_weight_budget {ι : Type*} [Fintype ι]
    (w e : ι → ℝ) (c K : ℝ)
    (hlocal : ∀ i, c*w i ≤ e i)
    (hglobal : (∑ i, e i) ≤ K) :
    c*(∑ i, w i) ≤ K := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => hlocal i)).trans hglobal

/-- The cross-class second moment of two centered finite sequences. -/
theorem leave_range_cross_variance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (a : ℝ)
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) :
    (∑ i, ∑ j, (a+u i-v j)^2) =
      (Fintype.card ι : ℝ)*(Fintype.card κ : ℝ)*a^2 +
      (Fintype.card κ : ℝ)*(∑ i, u i^2) +
      (Fintype.card ι : ℝ)*(∑ j, v j^2) := by
  have inner (i : ι) : (∑ j, (a+u i-v j)^2) =
      (Fintype.card κ : ℝ)*(a+u i)^2+(∑ j, v j^2) := by
    calc
      (∑ j, (a+u i-v j)^2) =
          ∑ j, ((a+u i)^2+v j^2-(2*(a+u i))*v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
          nsmul_eq_mul]
  have outer : (∑ i, (a+u i)^2) =
      (Fintype.card ι : ℝ)*a^2+(∑ i, u i^2) := by
    calc
      (∑ i, (a+u i)^2) = ∑ i, (a^2+u i^2+(2*a)*u i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu, nsmul_eq_mul]
  calc
    (∑ i, ∑ j, (a+u i-v j)^2) =
        ∑ i, ((Fintype.card κ : ℝ)*(a+u i)^2+(∑ j, v j^2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact inner i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, outer]
      simp [nsmul_eq_mul]
      ring

end Erdos552

#print axioms Erdos552.leave_range_pair_bound
#print axioms Erdos552.leave_range_irregular_order
#print axioms Erdos552.leave_range_weight_budget
#print axioms Erdos552.leave_range_cross_variance
