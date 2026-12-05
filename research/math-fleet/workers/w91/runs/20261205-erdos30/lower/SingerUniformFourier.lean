import SingerSmoothedLags
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Field

/-! Uniform smoothing of cyclic lag laws against real tests and Fourier projections. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerUniformFourier

open W91.SingerSmoothedLags W91.SingerCyclicLags

private theorem test_times_box (g : ℝ → ℝ) (s w : ℝ) (n : ℕ) :
    (fun x => g x*box s w n x)=(cell s n).indicator (fun x => g x*w) := by
  funext x
  by_cases h : x ∈ cell s n <;> simp [box,h]

/-- Translate a cell back to the common interval for the smoothing noise. -/
theorem box_test (g : ℝ → ℝ) (s w : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (∫ x, g x*box s w n x)=w*(∫ u in -(s/2)..s/2, g (s*(n:ℝ)+u)) := by
  have hends : s*((n:ℝ)-1/2) ≤ s*((n:ℝ)+1/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  rw [test_times_box]
  unfold cell
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hends,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_add_left g (s*(n:ℝ))]
  rw [show s*(n:ℝ)+ -(s/2)=s*((n:ℝ)-1/2) by ring,
      show s*(n:ℝ)+s/2=s*((n:ℝ)+1/2) by ring]
  ring

/-- The finite mixture uses the same centered noise interval for every index.
The integrability condition also permits event indicators and hinge functions. -/
theorem density_test {I : Type*} [Fintype I] (f : I → ℕ) (g : ℝ → ℝ)
    (s w : ℝ) (hs : 0 ≤ s) (hg : ∀ i, IntegrableOn g (cell s (f i))) :
    (∫ x, g x*density f s w x) =
      w*∑ i, ∫ u in -(s/2)..s/2, g (s*(f i:ℝ)+u) := by
  have hI (i : I) : Integrable (fun x => g x*box s w (f i) x) := by
    rw [test_times_box]
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (show Integrable g (volume.restrict (cell s (f i))) from hg i).mul_const w
  simp only [density, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  exact Finset.sum_congr rfl (fun i _ => box_test g s w hs (f i))

private theorem centered_cosine (s t A : ℝ) (hs : 0 < s) :
    (∫ u in -(s/2)..s/2, Real.cos (t*u+A))=s*Real.sinc (t*s/2)*Real.cos A := by
  by_cases ht : t=0
  · subst t
    simp only [zero_mul, zero_add, zero_div, Real.sinc_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hB : t*s/2 ≠ 0 := div_ne_zero (mul_ne_zero ht hs.ne') (by norm_num)
    rw [intervalIntegral.integral_comp_mul_add Real.cos ht A, integral_cos, smul_eq_mul,
      show t*(s/2)+A=A+t*s/2 by ring,
      show t* -(s/2)+A=A-t*s/2 by ring, Real.sin_add, Real.sin_sub, Real.sinc_of_ne_zero hB]
    field [ht,hs.ne',hB]

private theorem shifted_cosine (s t θ : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫ u in -(s/2)..s/2, Real.cos (t*(s*(n:ℝ)+u)+θ)) =
      (s*Real.sinc (t*s/2))*Real.cos (t*s*(n:ℝ)+θ) := by
  have he (u : ℝ) : t*(s*(n:ℝ)+u)+θ=t*u+(t*s*(n:ℝ)+θ) := by ring
  simp_rw [he]
  exact centered_cosine s t (t*s*(n:ℝ)+θ) hs

/-- All real Fourier projections of one cell acquire the same multiplier. -/
theorem box_cosine (s w t θ : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫ x, Real.cos (t*x+θ)*box s w n x) =
      s*w*Real.sinc (t*s/2)*Real.cos (t*s*(n:ℝ)+θ) := by
  rw [box_test (fun x => Real.cos (t*x+θ)) s w hs.le n, shifted_cosine s t θ hs n]
  ring

/-- Smoothing multiplies the full lag coefficient by sinc(t k/(2M)).
The phase θ is arbitrary, including the centering rotation −tj. -/
theorem lag_cosine {k M : ℕ} [NeZero k] [NeZero M] (p : ZMod k → ZMod M)
    (j : ℕ) (t θ : ℝ) :
    (∫ x, Real.cos (t*x+θ)*lagDensity p j x) =
      (Real.sinc (t*((k:ℝ)/M)/2)/(k:ℝ))*
        ∑ i : ZMod k, Real.cos (t*((k:ℝ)/M)*(distance p i j:ℝ)+θ) := by
  let s : ℝ := (k:ℝ)/M
  let w : ℝ := (M:ℝ)/(k:ℝ)^2
  have hk : (0:ℝ)<k := by exact_mod_cast (NeZero.pos k)
  have hM : (0:ℝ)<M := by exact_mod_cast (NeZero.pos M)
  have hs : 0 < s := div_pos hk hM
  have hcont : Continuous (fun x : ℝ => Real.cos (t*x+θ)) := by fun_prop
  have hI (i : ZMod k) : IntegrableOn (fun x => Real.cos (t*x+θ))
      (cell s (distance p i j)) := by
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm : w*s=1/(k:ℝ) := by
    dsimp [w,s]
    field [hk.ne',hM.ne']
  change (∫ x, Real.cos (t*x+θ)*density (fun i => distance p i j) s w x) =
    (Real.sinc (t*s/2)/(k:ℝ))*∑ i : ZMod k, Real.cos (t*s*(distance p i j:ℝ)+θ)
  rw [density_test (fun i => distance p i j) (fun x => Real.cos (t*x+θ)) s w hs.le hI]
  simp_rw [shifted_cosine s t θ hs]
  rw [← Finset.mul_sum]
  calc
    _ = (w*s)*Real.sinc (t*s/2)*(∑ i : ZMod k, Real.cos (t*s*(distance p i j:ℝ)+θ)) := by ring
    _ = _ := by rw [hnorm]; ring

theorem sinc_damping {B : ℝ} (hB : 0 ≤ B) (hπ : B ≤ Real.pi) :
    Real.sinc B ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_,Real.sinc_le_one B⟩
  rcases hB.eq_or_lt with he | hp
  · simpa only [← he, Real.sinc_zero] using (zero_le_one : (0:ℝ) ≤ 1)
  · rw [Real.sinc_of_ne_zero hp.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.le hπ) hp.le

end W91.SingerUniformFourier
