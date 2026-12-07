import WilsonOrderedProduct
import WilsonJointPlaquette

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory Filter Set
open scoped Topology BigOperators

def oriented {G : Type*} [Group G] (reverse : Bool) (h a : G) : G :=
  h * (if reverse then a⁻¹ else a) * h⁻¹

theorem action_oriented {g : GaugeGroup} (reverse : Bool) (h a : g.image) :
    action (oriented reverse h a) = action a := by
  cases reverse <;> simp [oriented,action_conjugation,action_inverse]

def surfaceWord {g : GaugeGroup} {l : ℕ+} {m : ℕ} (x : Fin m → Site l) (d : Fin m → Directions)
    (reverse : Fin m → Bool) (path : Fin m → Configuration g l → g.image)
    (U : Configuration g l) : g.image :=
  word m fun i => oriented (reverse i) (path i U) (plaquette U (x i) (d i).val.1 (d i).val.2)

theorem pathwise_action_bound {g : GaugeGroup} {l : ℕ+} {m : ℕ} (x : Fin m → Site l)
    (d : Fin m → Directions) (reverse : Fin m → Bool) (path : Fin m → Configuration g l → g.image)
    (U : Configuration g l) :
    action (surfaceWord x d reverse path U) ≤
      (m:ℝ)*∑ i, action (plaquette U (x i) (d i).val.1 (d i).val.2) := by
  simpa only [surfaceWord,action_oriented] using action_word m
    (fun i => oriented (reverse i) (path i U) (plaquette U (x i) (d i).val.1 (d i).val.2))

theorem word_continuous {X G : Type*} [TopologicalSpace X] [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    (m : ℕ) (f : Fin m → X → G) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => word m (fun i => f i x)) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem mean_surface_action {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) {m : ℕ} (x : Fin m → Site l) (d : Fin m → Directions)
    (reverse : Fin m → Bool) (path : Fin m → Configuration g l → g.image)
    (continuous_path : ∀ i, Continuous (path i)) :
    (∫ U, action (surfaceWord x d reverse path U) ∂wilsonLaw g l β haar) ≤
      6*(m:ℝ)^2*averageAction l β haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let a := fun i (U : Configuration g l) => plaquette U (x i) (d i).val.1 (d i).val.2
  have ca (i : Fin m) : Continuous (a i) := by dsimp [a,plaquette]; fun_prop
  have ia (i : Fin m) : Integrable (fun U => action (a i U)) μ :=
    ((action_continuous g).comp (ca i)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have hil (i : Fin m) : Continuous (fun U => oriented (reverse i) (path i U) (a i U)) := by
    by_cases h : reverse i = true
    · simpa only [oriented,if_pos h] using ((continuous_path i).mul (ca i).inv).mul (continuous_path i).inv
    · simpa only [oriented,if_neg h] using ((continuous_path i).mul (ca i)).mul (continuous_path i).inv
  have hc : Continuous (surfaceWord x d reverse path) :=
    word_continuous m _ hil
  have it : Integrable (fun U => action (surfaceWord x d reverse path U)) μ :=
    ((action_continuous g).comp hc).integrable_of_hasCompactSupport isClosed_closure.isCompact
  calc
    _ ≤ ∫ U, (m:ℝ)*∑ i, action (a i U) ∂μ :=
      integral_mono it ((integrable_finsetSum _ fun i _ => ia i).const_mul _) (pathwise_action_bound x d reverse path)
    _ = (m:ℝ)*∑ i, ∫ U, action (a i U) ∂μ := by rw [integral_const_mul,integral_finsetSum _ (fun i _ => ia i)]
    _ ≤ (m:ℝ)*∑ _ : Fin m, 6*averageAction l β haar := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => plaquette_action_bound β haar (x i) (d i)) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

end W9061591.WilsonOrdered
end
