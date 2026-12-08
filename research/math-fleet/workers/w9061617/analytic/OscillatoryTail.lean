import Mathlib

/-!
A first-derivative oscillatory integral estimate on a finite interval.
The reciprocal phase slope has one sign of derivative on each tail, so
its total variation is bounded by its endpoint values.
-/

namespace Fleet687.ClassicalPairs
open Set MeasureTheory Filter Topology

theorem oscillatory_weight_error (E E' F : ℝ → ℂ) (w v : ℝ → ℝ) {a b U L : ℝ}
    (ab : a ≤ b) (hU : 0<U)
    (dE : ∀ x ∈ uIcc a b, HasDerivAt E (E' x) x)
    (dw : ∀ x ∈ uIcc a b, HasDerivAt w (v x) x)
    (cv : ContinuousOn v (uIcc a b))
    (cF : ContinuousOn F (uIcc a b))
    (phase : ∀ x ∈ uIcc a b, (w x:ℂ)*E' x = (Complex.I*(U:ℂ))*F x)
    (unit : ∀ x ∈ uIcc a b, ‖E x‖ = 1)
    (amp : ∀ x ∈ uIcc a b, |w x| ≤ L)
    (sign : (∀ x ∈ uIcc a b, 0 ≤ v x) ∨ (∀ x ∈ uIcc a b, v x ≤ 0)) :
    ‖∫ x in a..b, F x‖ ≤ 4*L/U := by
  let D := Complex.I*(U:ℂ)
  have ce : ContinuousOn E (uIcc a b) := fun x hx ↦ (dE x hx).continuousAt.continuousWithinAt
  have cA : ContinuousOn (fun x ↦ (v x:ℂ)*E x) (uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn cv).mul ce
  have cB : ContinuousOn (fun x ↦ D*F x) (uIcc a b) := continuousOn_const.mul cF
  have prod (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y ↦ (w y:ℂ)*E y) ((v x:ℂ)*E x+D*F x) x := by
    rw [show D*F x=(w x:ℂ)*E' x from (phase x hx).symm]
    exact (dw x hx).ofReal_comp.mul (dE x hx)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt prod (cA.add cB).intervalIntegrable
  rw [intervalIntegral.integral_add cA.intervalIntegrable cB.intervalIntegrable,
      intervalIntegral.integral_const_mul] at ft
  have ftv := intervalIntegral.integral_eq_sub_of_hasDerivAt dw cv.intervalIntegrable
  have ba := abs_le.mp (amp a left_mem_uIcc)
  have bb := abs_le.mp (amp b right_mem_uIcc)
  have var : (∫ x in a..b, |v x|) ≤ 2*L := by
    rcases sign with pos | neg
    · rw [intervalIntegral.integral_congr (g:=v) (fun x hx ↦ abs_of_nonneg (pos x hx)),ftv]
      linarith
    · rw [intervalIntegral.integral_congr (g:=fun x ↦ -v x) (fun x hx ↦ abs_of_nonpos (neg x hx)),
          intervalIntegral.integral_neg,ftv]
      linarith
  have int : ‖∫ x in a..b, (v x:ℂ)*E x‖ ≤ 2*L := by
    refine (intervalIntegral.norm_integral_le_of_norm_le ab ?_ cv.abs.intervalIntegrable).trans var
    filter_upwards [] with x
    intro hx
    have inI : x ∈ uIcc a b := by rw [uIcc_of_le ab]; exact ⟨hx.1.le,hx.2⟩
    simp [norm_mul, unit x inI, Complex.norm_real,Real.norm_eq_abs]
  have endpoints : ‖(w b:ℂ)*E b-(w a:ℂ)*E a‖ ≤ 2*L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,unit b right_mem_uIcc,unit a left_mem_uIcc,
        mul_one,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [amp a left_mem_uIcc,amp b right_mem_uIcc]
  have eq : D*(∫ x in a..b, F x) =
      ((w b:ℂ)*E b-(w a:ℂ)*E a) - ∫ x in a..b, (v x:ℂ)*E x := by
    rw [← ft]
    abel
  have bound := norm_sub_le ((w b:ℂ)*E b-(w a:ℂ)*E a) (∫ x in a..b, (v x:ℂ)*E x)
  rw [← eq,norm_mul] at bound
  have normD : ‖D‖=U := by simp [D,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU]
  rw [normD] at bound
  apply (le_div_iff₀ hU).2
  nlinarith

theorem oscillatory_tail (E E' : ℝ → ℂ) (w v : ℝ → ℝ) {a b U L : ℝ}
    (ab : a ≤ b) (hU : 0<U)
    (dE : ∀ x ∈ uIcc a b, HasDerivAt E (E' x) x)
    (dw : ∀ x ∈ uIcc a b, HasDerivAt w (v x) x)
    (cv : ContinuousOn v (uIcc a b))
    (phase : ∀ x ∈ uIcc a b, (w x:ℂ)*E' x = (Complex.I*(U:ℂ))*E x)
    (unit : ∀ x ∈ uIcc a b, ‖E x‖ = 1)
    (amp : ∀ x ∈ uIcc a b, |w x| ≤ L)
    (sign : (∀ x ∈ uIcc a b, 0 ≤ v x) ∨ (∀ x ∈ uIcc a b, v x ≤ 0)) :
    ‖∫ x in a..b, E x‖ ≤ 4*L/U := by
  exact oscillatory_weight_error E E' E w v ab hU dE dw cv
    (fun x hx ↦ (dE x hx).continuousAt.continuousWithinAt) phase unit amp sign

#print axioms oscillatory_tail
end Fleet687.ClassicalPairs
