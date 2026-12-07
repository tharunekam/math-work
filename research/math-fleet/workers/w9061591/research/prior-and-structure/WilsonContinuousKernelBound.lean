import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace W9061591.WilsonKernel
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

theorem continuous_separated_kernel_bound {n : ℕ} {K : Points n → ℂ}
    (continuous : ContinuousOn K (WilsonFamily.separated n))
    (integrable : ∀ t : WilsonFamily.SeparatedTest n, Integrable (fun x => t x*K x))
    (bound : ∀ t : WilsonFamily.SeparatedTest n, ‖∫ x, t x*K x‖ ≤ ∫ x, ‖t x‖)
    {x : Points n} (hx : x ∈ WilsonFamily.separated n) : ‖K x‖ ≤ 1 := by
  by_contra! bad
  let ε := (‖K x‖-1)/2
  have hp : 0 < ε := by dsimp [ε]; linarith
  have near := (WilsonFamily.separated n).isOpen.mem_nhds hx
  have close := ((continuous x hx).continuousAt near).eventually (Metric.ball_mem_nhds (K x) hp)
  obtain ⟨R,hR,region⟩ := Metric.mem_nhds_iff.mp (inter_mem near close)
  let b : ContDiffBump x := ⟨R/4,R/2,by linarith,by linarith⟩
  let ρ := b.normed volume
  have supp : tsupport (fun y => (ρ y : ℂ)) = tsupport ρ := by
    apply congrArg closure
    ext y
    simp only [Function.mem_support,Complex.ofReal_ne_zero]
  have small (y) (hy : y ∈ tsupport ρ) :
      y ∈ WilsonFamily.separated n ∧ dist (K y) (K x) < ε := by
    apply region
    rw [Metric.mem_ball]
    have h := hy
    change y ∈ tsupport (b.normed volume) at h
    rw [b.tsupport_normed_eq,Metric.mem_closedBall] at h
    exact h.trans_lt (show b.rOut < R by dsimp [b]; linarith)
  let t : WilsonFamily.SeparatedTest n :=
    ⟨fun y => (ρ y : ℂ),Complex.ofRealCLM.contDiff.comp b.contDiff_normed,
      by rw [HasCompactSupport,supp]; exact b.hasCompactSupport_normed,
      fun y hy => (small y (supp ▸ hy)).1⟩
  have normt (y) : ‖t y‖ = ρ y := by
    change ‖((ρ y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed y)]
  have m : ∫ y, ρ y = 1 := b.integral_normed
  have it : Integrable (fun y => t y) := (map_continuous t).integrable_of_hasCompactSupport (TestFunctionClass.map_hasCompactSupport t)
  have mC : ∫ y, t y = 1 := by
    change ∫ y, ((ρ y:ℝ):ℂ) = 1
    rw [integral_complex_ofReal,m,Complex.ofReal_one]
  let J := ∫ y, t y*K y
  have one : ‖J‖ ≤ 1 := by simpa only [normt,m] using bound t
  have errPt (y) : ‖t y*K y-t y*K x‖ ≤ ρ y*ε := by
    rw [← mul_sub,norm_mul,normt]
    by_cases hz : ρ y = 0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using (small y (subset_tsupport _ hz)).2.le)
        (b.nonneg_normed y)
  have eq : ∫ y, t y*K y - t y*K x = J-K x := by
    rw [integral_sub (integrable t) (it.mul_const (K x)),integral_mul_const,mC,one_mul]
  have err : ‖J-K x‖ ≤ ε := by
    rw [← eq]
    have hg := b.integrable_normed (μ := volume)
    have est := norm_integral_le_of_norm_le (hg.mul_const ε) (Eventually.of_forall errPt)
    have mass : (∫ y, b.normed volume y) = 1 := b.integral_normed
    simpa only [integral_mul_const,mass,one_mul] using est
  have a : ‖K x‖ ≤ ‖J‖ + ‖J-K x‖ := by
    calc
      ‖K x‖ = ‖J-(J-K x)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  dsimp [ε] at err
  linarith

end W9061591.WilsonKernel
