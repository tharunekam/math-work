import WilsonFamilyConstruction
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace W9061591.WilsonQuadrature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Pointwise BigOperators

abbrev Flat (n : ℕ) := (i : Fin n) × Axis

noncomputable def coordinates (n : ℕ) : (Flat n → ℝ) ≃ₜ Points n :=
  (PiLp.homeomorph 2 (fun _ : Flat n => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toHomeomorph

theorem coordinates_volume (n : ℕ) : MeasurePreserving (coordinates n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Flat n))

def flat {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (x : Fin n → Site (C.period p*C.denominator N)) (ij : Flat n) : ℝ :=
  C.mesh N * ((x ij.1 ij.2).valMinAbs : ℝ)

private theorem flat_injective {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ) :
    Function.Injective (@flat g C N p n) := by
  have hd : C.mesh N ≠ 0 := by unfold WilsonFamily.mesh; positivity
  intro x y e
  funext i j
  apply ZMod.injective_valMinAbs
  have h := congrFun e ⟨i,j⟩
  change C.mesh N * ((x i j).valMinAbs : ℝ) = C.mesh N * ((y i j).valMinAbs : ℝ) at h
  exact_mod_cast (mul_left_cancel₀ hd h)

theorem flat_norm {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ)
    (x : Fin n → Site (C.period p*C.denominator N)) :
    ‖flat C N p x‖ ≤ ((C.period p).val : ℝ) := by
  have hd : 0 < ((C.denominator N).val : ℝ) := by exact_mod_cast (C.denominator N).property
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ij
  have hh := ZMod.valMinAbs_mem_Ioc (x ij.1 ij.2)
  change -((↑(C.period p*C.denominator N) : ℕ) : ℤ) < (x ij.1 ij.2).valMinAbs*2 ∧
    (x ij.1 ij.2).valMinAbs*2 ≤ ((↑(C.period p*C.denominator N) : ℕ) : ℤ) at hh
  have prod : ((↑(C.period p*C.denominator N) : ℕ) : ℤ) =
      ((C.period p).val : ℤ)*(C.denominator N).val := by norm_cast
  rw [prod] at hh
  have hn : (0 : ℤ) ≤ ((C.period p).val : ℤ)*(C.denominator N).val := by positivity
  have lo : -((C.period p).val : ℤ)*(C.denominator N).val ≤ (x ij.1 ij.2).valMinAbs := by nlinarith [hh.1,hh.2]
  have hi : (x ij.1 ij.2).valMinAbs ≤ ((C.period p).val : ℤ)*(C.denominator N).val := by nlinarith [hh.1,hh.2]
  change |((C.denominator N).val : ℝ)⁻¹ * ((x ij.1 ij.2).valMinAbs : ℝ)| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul,div_le_iff₀ hd]
  apply abs_le.mpr
  constructor
  · rw [neg_mul] at lo
    exact_mod_cast lo
  · exact_mod_cast hi

abbrev ballBox (p : ℕ+) (n : ℕ) := Metric.closedBall (0 : Flat n → ℝ) (p.val : ℝ)

theorem box_frontier (p : ℕ+) (n : ℕ) : volume (frontier (ballBox p n)) = 0 := by
  have sub : frontier (ballBox p n) ⊆ Metric.sphere 0 (p.val : ℝ) := by
    intro x hx
    have h1 : x ∈ ballBox p n := by simpa only [ballBox,Metric.isClosed_closedBall.closure_eq] using hx.1
    have h2 : x ∉ Metric.ball 0 (p.val : ℝ) := fun h =>
      hx.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball h)
    exact le_antisymm (Metric.mem_closedBall.mp h1) (le_of_not_gt (fun h => h2 (Metric.mem_ball.mpr h)))
  exact measure_mono_null sub (volume.addHaar_sphere_of_ne_zero _ (by exact_mod_cast p.ne_zero))

def scaledGrid (ι : Type*) [Fintype ι] (d : ℕ) : Set (ι → ℝ) :=
  (d : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))

private theorem flat_mem {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ)
    (x : Fin n → Site (C.period p*C.denominator N)) :
    flat C N p x ∈ ballBox (C.period p) n ∩ scaledGrid (Flat n) (C.denominator N).val := by
  constructor
  · simpa only [ballBox,Metric.mem_closedBall,dist_zero_right] using flat_norm C N p n x
  · apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
    intro ij
    refine ⟨(x ij.1 ij.2).valMinAbs,?_⟩
    change ((x ij.1 ij.2).valMinAbs : ℝ) = _ * (((C.denominator N).val : ℝ)⁻¹ * _)
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (C.denominator N).ne_zero),one_mul]

private theorem grid_finite {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} (hs : Bornology.IsBounded s)
    (d : ℕ) [NeZero d] : (s ∩ scaledGrid ι d).Finite := by
  unfold scaledGrid
  rw [← Submodule.coe_pointwise_smul,ZSpan.smul _ (inv_ne_zero (NeZero.ne _))]
  exact ZSpan.setFinite_inter _ hs

theorem torus_sum_le {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ) (F : (Flat n → ℝ) → ℝ)
    (positive : ∀ x, 0 ≤ F x) :
    ∑ x : Fin n → Site (C.period p*C.denominator N), F (flat C N p x) ≤
      ∑' x : ↑(ballBox (C.period p) n ∩ scaledGrid (Flat n) (C.denominator N).val), F x := by
  classical
  let T := ↥(ballBox (C.period p) n ∩ scaledGrid (Flat n) (C.denominator N).val)
  letI : Fintype T := (grid_finite Metric.isBounded_closedBall (C.denominator N).val).fintype
  let e : (Fin n → Site (C.period p*C.denominator N)) ↪ T :=
    ⟨fun x => ⟨flat C N p x,flat_mem C N p n x⟩,fun _ _ eq => flat_injective C N p n (congrArg Subtype.val eq)⟩
  rw [tsum_fintype]
  calc
    _ = (Finset.univ.map e).sum (fun x => F x.val) := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => positive _)

end
end W9061591.WilsonQuadrature
