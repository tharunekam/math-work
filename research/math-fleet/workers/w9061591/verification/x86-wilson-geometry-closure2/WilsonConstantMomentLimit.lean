import WilsonBareTraceConvergence

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonQuadrature MeasureTheory Filter
open scoped Topology BigOperators

theorem specimen_uniformity (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    (F : (n : ℕ) → X n → ℂ) (z : ℂ)
    (limit : ∀ xs : (n : ℕ) → X n, Tendsto (fun n => F n (xs n)) atTop (𝓝 z)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n x, ‖F n x-z‖ ≤ e n := by
  classical
  choose x _ maximal using fun n => Finset.exists_max_image
    (Finset.univ : Finset (X n)) (fun y => ‖F n y-z‖) Finset.univ_nonempty
  refine ⟨fun n => ‖F n (x n)-z‖,?_,fun n y => maximal n y (Finset.mem_univ _)⟩
  simpa only [sub_self,norm_zero] using ((limit x).sub_const z).norm

theorem constant_smear_error {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) (z : ℂ) {B M : ℝ}
    (pos : 0 ≤ B) (hb : ∀ x, ‖t x‖ ≤ B) (mom : ∀ x, ‖C.finiteMoment N p v x-z‖ ≤ M) :
    ‖C.smear N p v t - z*latticeTest C N p t‖ ≤ ((C.period p).val : ℝ)^(4*n)*(B*M) := by
  let A := Fin n → Site (C.period p*C.denominator N)
  let q := fun x : A => t (WithLp.toLp 2 fun i => C.place N p (x i))
  let m := C.finiteMoment N p v
  let h := (C.mesh N : ℂ)^(4*n)
  have each (x : A) : ‖q x*m x-z*q x‖ ≤ B*M := by
    rw [show q x*m x-z*q x=q x*(m x-z) by ring,norm_mul]
    exact mul_le_mul (hb _) (mom x) (norm_nonneg _) pos
  have total : ‖∑ x, (q x*m x-z*q x)‖ ≤ (Fintype.card A : ℝ)*(B*M) := by
    calc
      _ ≤ ∑ x, ‖q x*m x-z*q x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : A, B*M := Finset.sum_le_sum fun x _ => each x
      _ = _ := by simp
  have hp : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  change ‖h*(∑ x, q x*m x) - z*(h*∑ x, q x)‖ ≤ _
  rw [mul_left_comm z h,← mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib,norm_mul]
  change ‖(C.mesh N : ℂ)^(4*n)‖ * _ ≤ _
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  calc
    _ ≤ (C.mesh N)^(4*n)*((Fintype.card A : ℝ)*(B*M)) :=
      mul_le_mul_of_nonneg_left total (pow_nonneg hp _)
    _ = _ := by rw [← mul_assoc,mesh_cell_sum C N p n]

theorem constant_limit_from_moments {g : GaugeGroup} (C : WilsonFamily g)
    (value : {n : ℕ} → (Fin n → C.Token) → ℂ)
    (moment : ∀ n (v : Fin n → C.Token) p
      (x : (N : ℕ) → Fin n → Site (C.period p*C.denominator N)),
      Tendsto (fun N => C.finiteMoment N p v (x N)) atTop (𝓝 (value v))) :
    C.Converges id (fun v _ => value v) := by
  intro n v t
  obtain ⟨B,hB⟩ := (map_continuous t).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport t)
  have hpos := (norm_nonneg _).trans (hB 0)
  let z := value v
  refine ⟨eventually_suitable C t,fun _ => z * ∫ x, t x,?_,?_⟩
  · intro p inside
    obtain ⟨ε,zero,uniform⟩ := specimen_uniformity
      (fun N => Fin n → Site (C.period p*C.denominator N)) (fun N => C.finiteMoment N p v) z (moment n v p)
    have error : Tendsto (fun N => C.smear N p v t-z*latticeTest C N p t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun N => constant_smear_error C N p v t z hpos hB (uniform N))
      simpa only [mul_zero] using (zero.const_mul B).const_mul (((C.period p).val:ℝ)^(4*n))
    have combined := error.add ((suitable_quadrature C p t inside).const_mul z)
    simpa only [sub_add_cancel,zero_add] using combined
  · change Tendsto _ atTop (𝓝 (∫ x, t x*z))
    rw [integral_mul_const,mul_comm _ z]
    exact tendsto_const_nhds

end W9061591.WilsonUV
