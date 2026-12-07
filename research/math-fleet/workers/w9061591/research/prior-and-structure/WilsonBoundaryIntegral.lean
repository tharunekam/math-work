import WilsonBoundaryPositive
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace W9061591.WilsonReflection
open MeasureTheory ProbabilityTheory Filter
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped BigOperators

private theorem integral_preserved {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {F : Y → ℝ} (hF : Integrable F ν) : ∫ x, F (p x) ∂μ = ∫ y, F y ∂ν := by
  have hm : AEStronglyMeasurable F (Measure.map p μ) := hp.map_eq.symm ▸ hF.aestronglyMeasurable
  calc
    _ = ∫ y, F y ∂(Measure.map p μ) := (integral_map hp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hp.map_eq]

private theorem distinct_coordinates {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun z : Fin n → X => (z i,z j)) (Measure.pi (fun _ : Fin n => μ)) (μ.prod μ) := by
  let law := fun _ : Fin n => μ
  have independent := iIndepFun_pi (μ := law) (X := fun _ => (id : X → X)) (fun _ => aemeasurable_id)
  have pair := (independent.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  change (Measure.pi law).map (fun z => (z i,z j)) =
    ((Measure.pi law).map (Function.eval i)).prod ((Measure.pi law).map (Function.eval j)) at pair
  rw [(measurePreserving_eval law i).map_eq,(measurePreserving_eval law j).map_eq] at pair
  exact pair

private theorem count_diagonal (n : ℕ) (d b : ℝ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i=j then d else b) =
      ((n:ℝ)+1) * (d+n*b) := by
  classical
  have split (i j : Fin (n+1)) : (if i=j then d else b) = (if i=j then d-b else 0) + b := by
    by_cases h : i=j <;> simp [h]
  simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem integral_form_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (F : X × X → ℝ)
    (joint : Integrable F (μ.prod μ)) (diag : Integrable (fun x => F (x,x)) μ)
    (positive : ∀ (n : ℕ) (z : Fin n → X), 0 ≤ ∑ i, ∑ j, F (z i,z j)) :
    0 ≤ ∫ t, F t ∂(μ.prod μ) := by
  let d := ∫ x, F (x,x) ∂μ
  let b := ∫ t, F t ∂(μ.prod μ)
  have sampling (n : ℕ) : 0 ≤ d+(n:ℝ)*b := by
    let law := fun _ : Fin (n+1) => μ
    let P := Measure.pi law
    let entry (i j : Fin (n+1)) (z : Fin (n+1) → X) := F (z i,z j)
    have individual (i j) : Integrable (entry i j) P ∧
        (∫ z, entry i j z ∂P) = (if i=j then d else b) := by
      by_cases h : i=j
      · subst j
        let p := measurePreserving_eval law i
        exact ⟨p.integrable_comp_of_integrable diag,(integral_preserved p diag).trans (if_pos rfl).symm⟩
      · let p := distinct_coordinates μ (n+1) h
        exact ⟨p.integrable_comp_of_integrable joint,(integral_preserved p joint).trans (if_neg h).symm⟩
    have hs : 0 ≤ ∫ z, ∑ i, ∑ j, entry i j z ∂P := integral_nonneg (positive (n+1))
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (individual i j).1))] at hs
    simp_rw [integral_finsetSum _ (fun j _ => (individual _ j).1), (individual _ _).2] at hs
    rw [count_diagonal] at hs
    by_contra! neg
    exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg (by positivity) neg)
  by_contra! negative
  change b < 0 at negative
  have hnb : 0 < -b := neg_pos.mpr negative
  obtain ⟨n,hle⟩ := exists_nat_gt (d/(-b))
  have := (div_lt_iff₀ hnb).mp hle
  linarith [sampling n]

theorem integral_boundary_nonnegative {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (g : GaugeGroup) (links : I → X → g.image)
    (β : ℝ) (hβ : 0 ≤ β) (amplitude : X → ℂ)
    (joint : Integrable (fun z : X × X => ((star (amplitude z.1) * amplitude z.2) *
      ((∏ e, Real.exp (-β * action (links e z.1 * (links e z.2)⁻¹))) : ℝ)).re) (μ.prod μ))
    (diagonal : Integrable (fun x => ((star (amplitude x) * amplitude x) *
      ((∏ e, Real.exp (-β * action (links e x * (links e x)⁻¹))) : ℝ)).re) μ) :
    0 ≤ ∫ z : X × X, ((star (amplitude z.1) * amplitude z.2) *
      ((∏ e, Real.exp (-β * action (links e z.1 * (links e z.2)⁻¹))) : ℝ)).re ∂(μ.prod μ) := by
  apply integral_form_nonnegative μ _ joint diagonal
  intro n x
  simpa only [Complex.re_sum] using weighted_boundary_form g links β hβ n x (amplitude ∘ x)

end W9061591.WilsonReflection
end
