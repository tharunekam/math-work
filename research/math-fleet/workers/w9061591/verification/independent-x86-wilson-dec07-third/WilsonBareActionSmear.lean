import WilsonBareActionMoments

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonFreeEnergy MeasureTheory Filter
open scoped BigOperators Topology

theorem mesh_cell_sum {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ) :
    (C.mesh N)^(4*n)*(Fintype.card (Fin n → Site (C.period p*C.denominator N)) : ℝ)
      = ((C.period p).val : ℝ)^(4*n) := by
  let L : ℝ := (C.period p).val
  let D : ℝ := (C.denominator N).val
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (C.denominator N).property
  have hcard : (Fintype.card (Fin n → Site (C.period p*C.denominator N)) : ℝ) = (L*D)^(4*n) := by
    have hc : Fintype.card (Fin n → Site (C.period p*C.denominator N)) =
        (((C.period p).val*(C.denominator N).val)^4)^n := by
      rw [← Nat.card_eq_fintype_card]
      simp only [Site,Axis,Nat.card_fun,Nat.card_fin,Nat.card_zmod,PNat.mul_coe]
    rw [hc]
    simp only [L,D,Nat.cast_pow,Nat.cast_mul,pow_mul]
  rw [hcard]
  change (D⁻¹)^(4*n)*(L*D)^(4*n)=L^(4*n)
  rw [← mul_pow]
  congr 1
  field_simp [hD.ne']

theorem smear_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) {K M : ℝ}
    (hk : 0 ≤ K) (ht : ∀ y, ‖t y‖ ≤ K)
    (hm : ∀ x, ‖C.finiteMoment N p v x‖ ≤ M) :
    ‖C.smear N p v t‖ ≤ ((C.period p).val : ℝ)^(4*n)*(K*M) := by
  let L := C.period p*C.denominator N
  let f := fun x : Fin n → Site L => t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x
  have hsum : ‖∑ x, f x‖ ≤ (Fintype.card (Fin n → Site L) : ℝ)*(K*M) := by
    calc
      _ ≤ ∑ x, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin n → Site L, (K*M) := Finset.sum_le_sum fun x _ => by
        dsimp only [f]
        rw [norm_mul]
        exact mul_le_mul (ht _) (hm _) (norm_nonneg _) hk
      _ = _ := by simp
  have nonneg : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  change ‖(C.mesh N : ℂ)^(4*n) * ∑ x, f x‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonneg]
  calc
    _ ≤ (C.mesh N)^(4*n)*((Fintype.card (Fin n → Site L) : ℝ)*(K*M)) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg nonneg _)
    _ = _ := by rw [← mul_assoc,mesh_cell_sum C N p n]

theorem bare_action_smear_vanishes (g : GaugeGroup) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [hprob : IsProbabilityMeasure haar] [hhaar : haar.IsHaarMeasure]
    {n : ℕ} (d : Fin (n+1) → Directions) (p : ℕ) (t : WilsonFamily.SeparatedTest (n+1)) :
    let C := family g s haar hprob hhaar
    Tendsto (fun N => C.smear N p (fun i => bareAction g (d i)) t) atTop (𝓝 0) := by
  let C := family g s haar hprob hhaar
  obtain ⟨K,hK⟩ := (map_continuous t).bounded_above_of_compact_support (TestFunctionClass.map_hasCompactSupport t)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let a := fun N => averageAction (C.period p*C.denominator N) (C.beta N p) haar
  have fac : Tendsto (fun N => C.beta N p) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [running_uniformly_large (family_regular g s hs haar hprob hhaar) b] with N hN
    exact hN p
  have av : Tendsto a atTop (𝓝 0) := mean_action_tendsTo_zero g haar _ fac
  have bound (N : ℕ) : ‖C.smear N p (fun i => bareAction g (d i)) t‖ ≤
      ((C.period p).val : ℝ)^(4*(n+1))*(K*((2:ℝ)^n*6*a N)) := by
    apply smear_bound C N p _ t K0 hK
    intro x
    exact finite_bare_action_bound (C.beta N p) haar d x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) bound
  simpa only [mul_zero] using
    ((tendsto_const_nhds (x := ((C.period p).val : ℝ)^(4*(n+1)))).mul
      ((tendsto_const_nhds (x := K)).mul ((tendsto_const_nhds (x := (2:ℝ)^n*6)).mul av)))
end W9061591.WilsonUV
