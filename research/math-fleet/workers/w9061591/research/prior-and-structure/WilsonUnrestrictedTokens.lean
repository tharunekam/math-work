import WilsonTokenSelection
import WilsonNormalization
import WilsonContinuumOrder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# An obstruction for the unrestricted token family

A zero-stencil insertion is allowed to depend on the mesh and the marked
site. In the unrestricted family one such insertion cancels precisely the
four-dimensional mesh prefactor at the origin. Its one-point smear on a
test equal to one there is the divergent sequence of natural numbers.
-/

namespace W9061591.WilsonConstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable def originProbe (g : GaugeGroup) : LocalObservable g where
  value N _ x _ := if x=0 then (N : ℂ) * (((scale N).val : ℂ)^4) else 0
  continuous _ _ _ := continuous_const
  invariant _ _ _ _ _ := rfl
  localSupport := ⟨∅,fun _ _ _ _ _ _ => rfl⟩

theorem separating_test : ∃ t : WilsonFamily.SeparatedTest 1, t 0 = 1 := by
  let b : ContDiffBump (0 : Points 1) := ⟨1,2,by norm_num,by norm_num⟩
  let r : _root_.TestFunction (WilsonFamily.separated 1) ℝ ⊤ :=
    ⟨b,b.contDiff,b.hasCompactSupport,fun _ _ => fun i j _ => Subsingleton.elim i j⟩
  refine ⟨_root_.TestFunction.postcompCLM Complex.ofRealCLM r,?_⟩
  change ((b 0 : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  rfl

theorem origin_smear (g : GaugeGroup) (s : ℝ) (μ : Measure g.image)
    (prob : IsProbabilityMeasure μ) (haar : μ.IsHaarMeasure) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest 1) (ht : t 0 = 1) :
    (family g s μ prob haar).smear N p (fun _ : Fin 1 => originProbe g) t = (N : ℂ) := by
  classical
  have := prob
  let C := family g s μ prob haar
  let v : Fin 1 → C.Token := fun _ => originProbe g
  let A := Site (C.period p * C.denominator N)
  let o : Fin 1 → A := 0
  let z : ℂ := (scale N).val
  let B : ℂ := (N : ℂ)*z^4
  have hm (x : Fin 1 → A) : C.finiteMoment N p v x = if x 0 = 0 then B else 0 := by
    have := WilsonNormalization.law_probability (l := latticeSize N p) (C.beta N p) μ
    simp only [WilsonFamily.finiteMoment,Fin.prod_univ_one]
    change (∫ _U : Configuration g (latticeSize N p),
      (if x 0=0 then B else 0) ∂wilsonLaw g _ (C.beta N p) μ) = _
    simp
  have place0 : C.place N p 0 = 0 := by
    apply PiLp.ext
    intro a
    let n := (C.period p * C.denominator N).val
    change C.mesh N * (((0 : ZMod n).valMinAbs : ℤ) : ℝ) = 0
    rw [ZMod.valMinAbs_zero n,Int.cast_zero,mul_zero]
  let points := fun x : Fin 1 → A => WithLp.toLp 2 fun i : Fin 1 => C.place N p (x i)
  have pts0 : points o = (0 : Points 1) := PiLp.ext (fun _ => place0)
  let sample := fun x : Fin 1 → A => t (points x) * (if x 0 = 0 then B else 0)
  have atOrigin : sample o = B := by
    change t (points o) * (if o 0 = 0 then B else 0) = B
    rw [pts0,ht]
    simp [o]
  have vanish (y : Fin 1 → A) (h : y ≠ o) : sample y = 0 := by
    have ny : y 0 ≠ 0 := by
      intro he
      apply h
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact he
    change t (points y) * (if y 0 = 0 then B else 0) = 0
    rw [if_neg ny,mul_zero]
  have total : ∑ x : Fin 1 → A, sample x = B := by
    rw [Finset.sum_eq_single o (fun y _ hy => vanish y hy) (by simp),atOrigin]
  have value : C.smear N p v t = (C.mesh N : ℂ)^4 * ∑ x : Fin 1 → A, sample x := by
    unfold WilsonFamily.smear
    simp only [Nat.mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (fun a : ℂ => t (points x) * a) (hm x)
  change C.smear N p v t = (N : ℂ)
  rw [value,total]
  have nz : z ≠ 0 := by
    change ((scale N).val : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (scale N).property.ne'
  have hmesh : (C.mesh N : ℂ) = z⁻¹ := by simp [WilsonFamily.mesh,C,family,z]
  rw [hmesh]
  change (z⁻¹)^4 * ((N : ℂ)*z^4) = N
  field_simp

theorem unrestricted_not_converges (g : GaugeGroup) (s : ℝ) (μ : Measure g.image)
    (prob : IsProbabilityMeasure μ) (haar : μ.IsHaarMeasure) (order : ℕ → ℕ)
    (F : {n : ℕ} → (Fin n → (family g s μ prob haar).Token) → Points n → ℂ) :
    ¬ (family g s μ prob haar).Converges order F := by
  intro converges
  obtain ⟨t,ht⟩ := separating_test
  obtain ⟨fits,row,inner,_⟩ := converges 1 (fun _ => originProbe g) t
  obtain ⟨k,hk⟩ := fits.exists
  have limit := inner (order k) hk
  simp only [origin_smear g s μ prob haar _ _ t ht] at limit
  have hr : Tendsto (fun N : ℕ => (N : ℝ)) atTop (𝓝 (row (order k)).re) := by
    simpa only [Function.comp_def,Complex.natCast_re] using Complex.continuous_re.continuousAt.tendsto.comp limit
  have lo := hr.eventually (Iio_mem_nhds (lt_add_one (row (order k)).re))
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((row (order k)).re+1))
  obtain ⟨n,hn⟩ := (lo.and hi).exists
  exact (not_lt_of_ge hn.2) hn.1

end W9061591.WilsonConstruction
