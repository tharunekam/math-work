import WilsonQuadratureExact

namespace W9061591.WilsonQuadrature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators

noncomputable def latticeTest {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (t : WilsonFamily.SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ)^(4*n) * ∑ x : Fin n → Site (C.period p*C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i))

theorem suitable_quadrature {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (p : ℕ)
    (t : WilsonFamily.SeparatedTest n) (inside : C.suitable p t) :
    Tendsto (fun N => latticeTest C N p t) atTop (𝓝 (∫ x, t x)) := by
  let F := fun y : Flat n → ℝ => t (coordinates n y)
  have fc : Continuous F := (map_continuous t).comp (coordinates n).continuous
  have fs (y : Flat n → ℝ) (h : F y ≠ 0) : InteriorGrid (C.period p) y := fun i =>
    inside (subset_tsupport _ h) i.1 i.2
  have rc := real_quadrature C p n (fun y => (F y).re) (Complex.continuous_re.comp fc)
    (fun y h => fs y (fun he => h (by rw [he]; rfl)))
  have ic := real_quadrature C p n (fun y => (F y).im) (Complex.continuous_im.comp fc)
    (fun y h => fs y (fun he => h (by rw [he]; rfl)))
  have integrability := (map_continuous t).integrable_of_hasCompactSupport (μ := volume) (TestFunctionClass.map_hasCompactSupport t)
  have hi : Integrable F :=
    ((coordinates_volume n).integrable_comp_emb (coordinates n).measurableEmbedding).mpr integrability
  have comb := ((Complex.continuous_ofReal.tendsto _).comp rc).add
    (((Complex.continuous_ofReal.tendsto _).comp ic).mul_const Complex.I)
  have lim : ((∫ y, (F y).re : ℝ) : ℂ) + ((∫ y, (F y).im : ℝ) : ℂ)*Complex.I = ∫ x, t x := by
    calc
      _ = ∫ y, F y := integral_re_add_im hi
      _ = _ := (coordinates_volume n).integral_comp (coordinates n).measurableEmbedding t
  rw [← lim]
  apply comb.congr'
  apply Eventually.of_forall
  intro N
  change ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ)*Complex.I = latticeTest C N p t
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum]
  rw [mul_assoc,← mul_add,Finset.sum_mul,← Finset.sum_add_distrib]
  unfold latticeTest
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact Complex.re_add_im _

end W9061591.WilsonQuadrature
