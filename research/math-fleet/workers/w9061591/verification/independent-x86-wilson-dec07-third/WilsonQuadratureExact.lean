import WilsonQuadratureGrid

namespace W9061591.WilsonQuadrature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped BigOperators Topology

def InteriorGrid {n : ℕ} (p : ℕ+) (u : Flat n → ℝ) : Prop :=
  ∀ i, -((p.val : ℝ)/2) < u i ∧ u i < (p.val : ℝ)/2

theorem interior_mem_box {n : ℕ} (p : ℕ+) {y : Flat n → ℝ} (h : InteriorGrid p y) :
    y ∈ ballBox p n := by
  rw [ballBox,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  have a := h i
  have b : (0 : ℝ) ≤ p.val := by positivity
  constructor <;> linarith [a.1,a.2]

theorem lift_interior {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ)
    {y : Flat n → ℝ} (grid : y ∈ scaledGrid (Flat n) (C.denominator N).val)
    (inside : InteriorGrid (C.period p) y) :
    ∃ x : Fin n → Site (C.period p*C.denominator N), flat C N p x = y := by
  have hd : 0 < ((C.denominator N).val : ℝ) := by exact_mod_cast (C.denominator N).property
  have coords := BoxIntegral.unitPartition.mem_smul_span_iff.mp grid
  choose z h using coords
  have eq (i : Flat n) : (z i : ℝ) = (C.denominator N).val * y i := h i
  let x : Fin n → Site (C.period p*C.denominator N) := fun a j => (z ⟨a,j⟩ : ℤ)
  refine ⟨x,?_⟩
  funext i
  have h1 := mul_lt_mul_of_pos_left (inside i).1 hd
  have h2 := mul_lt_mul_of_pos_left (inside i).2 hd
  have lo : -((C.period p).val : ℝ)*(C.denominator N).val < (z i : ℝ)*2 := by rw [eq]; linarith
  have hi : (z i : ℝ)*2 ≤ ((C.period p).val : ℝ)*(C.denominator N).val := by rw [eq]; linarith
  have repr : (x i.1 i.2).valMinAbs = z i := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_,?_⟩
    · simp only [PNat.mul_coe,Int.natCast_mul]
      rw [← neg_mul]
      exact_mod_cast lo
    · simp only [PNat.mul_coe,Int.natCast_mul]
      exact_mod_cast hi
  change ((C.denominator N).val : ℝ)⁻¹ * ((x i.1 i.2).valMinAbs : ℝ) = _
  rw [repr,eq,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]

theorem exact_sum {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ) {V : Type*} [NormedAddCommGroup V]
    (F : (Flat n → ℝ) → V) (support : ∀ y, F y ≠ 0 → InteriorGrid (C.period p) y) :
    (∑ x : Fin n → Site (C.period p*C.denominator N), F (flat C N p x)) =
      ∑' y : ↑(ballBox (C.period p) n ∩ scaledGrid (Flat n) (C.denominator N).val), F y := by
  classical
  let T := ↥(ballBox (C.period p) n ∩ scaledGrid (Flat n) (C.denominator N).val)
  let : Fintype T := (grid_finite Metric.isBounded_closedBall (C.denominator N).val).fintype
  let e : (Fin n → Site (C.period p*C.denominator N)) ↪ T :=
    ⟨fun x => ⟨flat C N p x,flat_mem C N p n x⟩,fun _ _ eq => flat_injective C N p n (congrArg Subtype.val eq)⟩
  rw [tsum_fintype]
  calc
    _ = (Finset.univ.map e).sum (fun y => F y.val) := by rw [Finset.sum_map]; rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      by_contra h
      obtain ⟨x,hx⟩ := lift_interior C N p n y.property.2 (support y.val h)
      exact hy (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,Subtype.ext hx⟩)

theorem real_quadrature {g : GaugeGroup} (C : WilsonFamily g) (p n : ℕ)
    (F : (Flat n → ℝ) → ℝ) (hc : Continuous F)
    (support : ∀ y, F y ≠ 0 → InteriorGrid (C.period p) y) :
    Tendsto (fun N => (C.mesh N)^(4*n)*
      ∑ x : Fin n → Site (C.period p*C.denominator N), F (flat C N p x))
      atTop (𝓝 (∫ x, F x)) := by
  have bd := tendsto_tsum_div_pow_atTop_integral (ballBox (C.period p) n) F hc
    Metric.isBounded_closedBall Metric.isClosed_closedBall.measurableSet (box_frontier (C.period p) n)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    by_contra hn
    exact hy (interior_mem_box _ (support y hn)))] at bd
  have cardEq : Fintype.card (Flat n) = 4*n := by simp [Flat,Axis,Fintype.card_sigma,Nat.mul_comm]
  convert bd.comp C.denominatorStrict.tendsto_atTop using 1
  funext N
  simp only [Function.comp_apply]
  rw [exact_sum C N p n F support,cardEq,WilsonFamily.mesh,inv_pow,div_eq_inv_mul]
  rfl

end W9061591.WilsonQuadrature
