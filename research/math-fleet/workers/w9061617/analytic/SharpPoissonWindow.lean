import Mathlib

/-!
Symmetric Poisson summation on an interval with integer endpoints. Reflecting the
sum of the unit cells makes the periodic extension continuous at the seam. Its
coefficients are the paired opposite Fourier modes, so only their sum needs to
decay quadratically. Poisson smoothing and derivatives of a cutoff are unnecessary.
-/

namespace Fleet687.ClassicalPairs
open Finset MeasureTheory intervalIntegral
open scoped Interval

private noncomputable def windowChar (k : ℤ) (x : ℝ) : ℂ :=
  AddCircle.fourier (-k) (x : AddCircle (1:ℝ))

private theorem windowChar_cont (k : ℤ) : Continuous (windowChar k) :=
  (map_continuous (AddCircle.fourier (-k))).comp (AddCircle.continuous_mk' 1)

private theorem windowChar_shift (k : ℤ) (n : ℕ) (x : ℝ) :
    windowChar k (x+n)=windowChar k x := by
  have hn : ((n:ℝ):AddCircle (1:ℝ))=0 := AddCircle.coe_eq_zero_iff.mpr
    ⟨(n:ℤ),by simp⟩
  simp only [windowChar, AddCircle.coe_add, hn, add_zero]

private theorem windowChar_reflect (k : ℤ) (x : ℝ) :
    windowChar k (1-x)=windowChar (-k) x := by
  rw [show (1:ℝ)-x=(-x)+1 by ring]
  rw [show windowChar k (-x+1)=windowChar k (-x) by simpa using windowChar_shift k 1 (-x)]
  simp only [windowChar, AddCircle.fourier_coe_apply,Int.cast_neg, Complex.ofReal_neg,
    neg_neg, div_one]
  congr 1
  ring

noncomputable def windowMode (a b : ℕ) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (a:ℝ)..(b:ℝ), windowChar k x * f x

private noncomputable def windowCells (a b : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Ico a b, f (x+n)

private theorem windowCells_cont (a b : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (windowCells a b f) := by
  unfold windowCells
  fun_prop

private theorem windowCells_integral {a b : ℕ} (h : a ≤ b) {f : ℝ → ℂ}
    (hf : Continuous f) (k : ℤ) :
    (∫ x in (0:ℝ)..1, windowChar k x * windowCells a b f x)=windowMode a b f k := by
  simp only [windowCells, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold windowMode
    refine Eq.trans (Finset.sum_congr rfl (fun n _ ↦ ?_)) ?_
    · change (∫ x in (0:ℝ)..1, windowChar k x * f (x+n)) =
          ∫ x in (n:ℝ)..((n+1:ℕ):ℝ), windowChar k x * f x
      calc
        _ = ∫ x in (0:ℝ)..1, (fun u ↦ windowChar k u * f u) (x+n) := by
          apply intervalIntegral.integral_congr
          intro x _
          rw [windowChar_shift]
        _ = _ := by
          rw [intervalIntegral.integral_comp_add_right]
          simp [add_comm]
    · exact intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n:ℕ ↦ (n:ℝ)) h
        (fun _ _ ↦ ((windowChar_cont k).mul hf).intervalIntegrable _ _)
  · intro n _
    exact ((windowChar_cont k).mul (hf.comp (continuous_id.add continuous_const))).intervalIntegrable _ _

theorem symmetric_poisson_window {a b : ℕ} (h : a ≤ b) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : Summable (fun k:ℤ ↦ (windowMode a b f k + windowMode a b f (-k))/2)) :
    HasSum (fun k:ℤ ↦ (windowMode a b f k + windowMode a b f (-k))/2)
      ((∑ n ∈ Ico a b, f n) / 2 + (∑ n ∈ Ico a b, f ((n:ℝ)+1)) / 2) := by
  let c := windowCells a b f
  let u := fun x:ℝ ↦ (c x + c (1-x))/2
  have hc : Continuous c := windowCells_cont a b hf
  have hu : Continuous u := (hc.add (hc.comp (continuous_const.sub continuous_id))).div_const 2
  have endpoints : u 0=u 1 := by simp [u,add_comm]
  let g : C(AddCircle (1:ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 u,AddCircle.liftIco_zero_continuous endpoints hu.continuousOn⟩
  have coeff (k : ℤ) :
      AddCircle.fourierCoeff g k=(windowMode a b f k+windowMode a b f (-k))/2 := by
    change AddCircle.fourierCoeff (AddCircle.liftIco 1 0 u) k=_
    rw [AddCircle.fourierCoeff_liftIco_eq,AddCircle.fourierCoeffOn_eq_integral]
    simp only [zero_add,sub_zero,one_div_one,one_smul,smul_eq_mul]
    change (∫ x in (0:ℝ)..1, windowChar k x * ((c x+c (1-x))/2))=_
    simp_rw [← mul_div_assoc,mul_add]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (((windowChar_cont k).mul hc).intervalIntegrable _ _)
      (((windowChar_cont k).mul (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
    have reflected : (∫ x in (0:ℝ)..1, windowChar k x*c (1-x))=windowMode a b f (-k) := by
      calc
        _ = ∫ x in (0:ℝ)..1, (fun y ↦ windowChar (-k) y*c y) (1-x) := by
          apply intervalIntegral.integral_congr
          intro x _
          rw [windowChar_reflect,neg_neg]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left]
          simpa using windowCells_integral h hf (-k)
    rw [reflected,show (∫ x in (0:ℝ)..1, windowChar k x*c x)=windowMode a b f k from
      windowCells_integral h hf k]
  have sum := AddCircle.has_pointwise_sum_fourier_series_of_summable
    (f:=g) (by simpa only [funext coeff] using hs) 0
  have endpoint : g 0=u 0 := by
    change AddCircle.liftIco 1 0 u ((0:ℝ):AddCircle 1)=u 0
    exact AddCircle.liftIco_zero_coe_apply (by simp)
  simpa only [coeff, AddCircle.fourier_eval_zero,smul_eq_mul,mul_one,endpoint,
    u,c,windowCells,zero_add,sub_zero,add_div,add_comm (1:ℝ)] using sum

#print axioms symmetric_poisson_window
end Fleet687.ClassicalPairs
