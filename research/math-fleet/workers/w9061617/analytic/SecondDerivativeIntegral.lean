import FirstDerivativeIntegral

/-!
A second-derivative estimate valid without an interior stationary point.
Choose the point minimizing |f'|. Away from its central neighborhood,
the mean value theorem separates f' from zero. The remaining interval
has length at most twice the neighborhood radius.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Topology

theorem second_derivative_integral (f d dd : ℝ → ℝ) {a b U μ : ℝ}
    (ab : a ≤ b) (hU : 0<U) (hμ : 0<μ)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (ddf : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (cdd : ContinuousOn dd (Icc a b)) (lower : ∀ x ∈ Icc a b, μ ≤ |dd x|)
    (sign : (∀ x ∈ Icc a b, 0 ≤ dd x) ∨ (∀ x ∈ Icc a b, dd x ≤ 0)) :
    ‖∫ x in a..b, cisPhase (U*f x)‖ ≤ 18/Real.sqrt (U*μ) := by
  let E := fun x ↦ cisPhase (U*f x)
  let r := (Real.sqrt (U*μ))⁻¹
  have root : 0<Real.sqrt (U*μ) := Real.sqrt_pos.2 (mul_pos hU hμ)
  have rp : 0<r := inv_pos.mpr root
  have cd : ContinuousOn d (Icc a b) := fun x hx ↦ (ddf x hx).continuousAt.continuousWithinAt
  obtain ⟨z,hz,mini⟩ := isCompact_Icc.exists_isMinOn (Icc_nonempty.mpr ab) cd.abs
  let l := max a (z-r)
  let u := min b (z+r)
  have al : a ≤ l := le_max_left _ _
  have lz : l ≤ z := max_le hz.1 (by linarith)
  have zu : z ≤ u := le_min hz.2 (by linarith)
  have ub : u ≤ b := min_le_left _ _
  have dist (x : ℝ) (hx : x ∈ Icc a b) : μ*|x-z| ≤ 2*|d x| := by
    have gap : μ*|x-z| ≤ |d x-d z| := by
      rcases le_total z x with ord | ord
      · have sub := Icc_subset_Icc hz.1 hx.2
        simpa only [abs_of_nonneg (sub_nonneg.mpr ord)] using
          stationary_derivative_separation d dd ord (fun t ht ↦ ddf t (sub ht))
            (fun t ht ↦ lower t (sub ht))
      · have sub := Icc_subset_Icc hx.1 hz.2
        have h := stationary_derivative_separation d dd ord (fun t ht ↦ ddf t (sub ht))
          (fun t ht ↦ lower t (sub ht))
        rw [abs_of_nonpos (sub_nonpos.mpr ord),neg_sub,abs_sub_comm]
        exact h
    have tr : |d x-d z| ≤ |d x|+|d z| := by simpa [Real.norm_eq_abs] using norm_sub_le (d x) (d z)
    linarith [isMinOn_iff.mp mini x hx]
  have tail (i j : ℝ) (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b)
      (far : ∀ x ∈ Icc i j, r ≤ |x-z|) : ‖∫ x in i..j, E x‖ ≤ 8/(U*μ*r) := by
    have sub : uIcc i j ⊆ Icc a b := by rw [uIcc_of_le ij]; exact Icc_subset_Icc ai jb
    have sep (x : ℝ) (hx : x ∈ uIcc i j) : μ*r/2 ≤ |d x| := by
      have m := mul_le_mul_of_nonneg_left (far x (by simpa [uIcc_of_le ij] using hx)) hμ.le
      linarith [dist x (sub hx)]
    have h := first_derivative_integral f d dd ij hU (show 0<μ*r/2 by positivity)
      (fun x hx ↦ df x (sub hx)) (fun x hx ↦ ddf x (sub hx)) (cdd.mono sub) sep
      (sign.imp (fun p x hx ↦ p x (sub hx)) (fun n x hx ↦ n x (sub hx)))
    calc
      _ ≤ 4/(U*(μ*r/2)) := h
      _ = _ := by field_simp [hU.ne',hμ.ne',rp.ne'] <;> ring
  have L : ‖∫ x in a..l, E x‖ ≤ 8/(U*μ*r) := by
    by_cases e : z-r ≤ a
    · rw [show l=a from max_eq_left e, intervalIntegral.integral_same,norm_zero]
      positivity
    · exact tail a l le_rfl al (lz.trans hz.2) (fun x hx ↦ by
        have t := hx.2
        rw [show l=z-r from max_eq_right (le_of_not_ge e)] at t
        rw [abs_of_nonpos (by linarith)]; linarith)
  have R : ‖∫ x in u..b, E x‖ ≤ 8/(U*μ*r) := by
    by_cases e : b ≤ z+r
    · rw [show u=b from min_eq_left e, intervalIntegral.integral_same,norm_zero]
      positivity
    · exact tail u b (hz.1.trans zu) ub le_rfl (fun x hx ↦ by
        have t := hx.1
        rw [show u=z+r from min_eq_right (le_of_not_ge e)] at t
        rw [abs_of_nonneg (by linarith)]; linarith)
  have mid : ‖∫ x in l..u, E x‖ ≤ 2*r := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=E) (a:=l) (b:=u) (C:=1)
      (fun x _ ↦ by
        unfold E cisPhase
        rw [mul_comm,Complex.norm_exp_ofReal_mul_I])
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (lz.trans zu))] at h
    have ul : u ≤ z+r := min_le_right _ _
    have ll : z-r ≤ l := le_max_right _ _
    linarith
  have cs : Continuous cisPhase := by unfold cisPhase; fun_prop
  have ce : ContinuousOn E (Icc a b) := cs.comp_continuousOn (continuousOn_const.mul
    (fun x hx ↦ (df x hx).continuousAt.continuousWithinAt))
  have integ (i j : ℝ) (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) : IntervalIntegrable E volume i j := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ij]
    exact ce.mono (Icc_subset_Icc ai jb)
  have join : (∫ x in a..b, E x) = (∫ x in a..l, E x)+(∫ x in l..u, E x)+(∫ x in u..b, E x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (integ a l le_rfl al (lz.trans hz.2))
      (integ l u al (lz.trans zu) ub),intervalIntegral.integral_add_adjacent_intervals
      (integ a u le_rfl (al.trans (lz.trans zu)) ub) (integ u b (hz.1.trans zu) ub le_rfl)]
  change ‖∫ x in a..b, E x‖ ≤ _
  rw [join]
  have eq : U*μ*r=Real.sqrt (U*μ) := by
    change U*μ*(Real.sqrt (U*μ))⁻¹=Real.sqrt (U*μ)
    rw [← div_eq_mul_inv, div_eq_iff root.ne', ← sq,Real.sq_sqrt (mul_pos hU hμ).le]
  rw [eq] at L R
  have combine := norm_add_le (∫ x in a..l, E x) (∫ x in l..u, E x)
  refine (norm_add_le _ _).trans ?_
  dsimp only [r] at mid
  rw [←one_div] at mid
  linarith

#print axioms second_derivative_integral
end Fleet687.ClassicalPairs
