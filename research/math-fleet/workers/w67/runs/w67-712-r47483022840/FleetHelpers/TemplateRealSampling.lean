import FleetHelpers.TemplateSampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Real vertex-colour probabilities are limits of distributions on integer clones. -/

namespace FleetHelpers.TemplateSampling

open Finset Filter FleetHelpers.SaturatedTemplate
open scoped Topology

variable {I : Type*} [Fintype I]

/-- Probability that three independent draws satisfy the ternary colour rule. -/
noncomputable def probability (P : I → I → I → Prop) (x : I → ℝ) : ℝ := by
  classical
  exact ∑ i, x i * (∑ j, x j * (∑ k, x k * ((if P i j k then 1 else 0 : ℕ) : ℝ)))

private theorem scale_probability (P : I → I → I → Prop) (x : I → ℝ) (t : ℝ) :
    probability P (fun i => t * x i) = t^3 * probability P x := by
  classical
  simp only [probability, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private theorem integral_probability (P : I → I → I → Prop) (m : I → ℕ) :
    probability P (fun i => (m i : ℝ)) = (orderedWeight P m : ℝ) := by
  classical
  simp only [probability, orderedWeight, Nat.cast_sum, Nat.cast_mul]

private theorem normalized_clone {P : I → I → I → Prop} (sym : Symmetry P) (free : Free P)
    (m : I → ℕ) (mass : 0 < ∑ i, m i) {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    probability P (fun i => (((∑ j, m j : ℕ) : ℝ)⁻¹) * (m i : ℝ)) ≤ d := by
  rw [scale_probability, integral_probability]
  simpa only [inv_pow, div_eq_inv_mul] using clone_density sym free m mass hd

/-- Every real probability vector on a finite colour alphabet gives a lower bound
for the limiting tetrahedron-free triple density, with zero weights allowed. -/
theorem real_density {P : I → I → I → Prop} (sym : Symmetry P) (free : Free P)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1)
    {d : ℝ} (hd : FleetHelpers.Erdos712.HasDensity 4 3 d) :
    probability P x ≤ d := by
  classical
  obtain ⟨a,ha⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have hz := Finset.sum_nonpos (s := (univ : Finset I)) (fun i _ => h i)
    linarith only [mass, hz]
  let m (t : ℝ) (i : I) := ⌈x i * t⌉₊
  let y (t : ℝ) (i : I) := (m t i : ℝ) / t
  let z (t : ℝ) (i : I) := y t i / (∑ j, y t j)
  have coord (i : I) : Tendsto (fun t => y t i) atTop (𝓝 (x i)) :=
    tendsto_nat_ceil_mul_div_atTop (nn i)
  have total : Tendsto (fun t => ∑ i, y t i) atTop (𝓝 1) := by
    rw [← mass]
    exact tendsto_finsetSum _ fun i _ => coord i
  have normalized : Tendsto z atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [z, div_one] using (coord i).div total one_ne_zero
  have cont : Continuous (probability P) := by unfold probability; fun_prop
  apply le_of_tendsto ((cont.continuousAt.tendsto).comp normalized)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have pos : 0 < ∑ i, m t i :=
    Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨a,mem_univ _,Nat.ceil_pos.mpr (mul_pos ha ht)⟩
  have size : (0 : ℝ) < ∑ i, (m t i : ℝ) := by exact_mod_cast pos
  have eq : z t = fun i => (((∑ j, m t j : ℕ) : ℝ)⁻¹) * (m t i : ℝ) := by
    funext i
    simp only [z, y, ← Finset.sum_div, Nat.cast_sum]
    field_simp [ht.ne', size.ne']
  change probability P (z t) ≤ d
  rw [eq]
  exact normalized_clone sym free (m t) pos hd

end FleetHelpers.TemplateSampling
