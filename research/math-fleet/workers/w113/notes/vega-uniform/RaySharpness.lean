import RayUpper
import C00RegisteredAdmission

open scoped BigOperators
open W113Vega13
namespace VegaC00Sharp

noncomputable def originalRay (e : ℝ) (z : Vertex) : ℝ := ray e (FlatVega.flatten z)

private theorem graph_eq : ∀ i j : V, registered i j ↔ FlatVega.graph i j := by decide

theorem original_cost_lower (e : ℝ) (he : 0≤e) (s : Vertex → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i≤originalRay e i) (hm : (∑ i,s i)=1/2) :
    1/50-(4/13)*e ≤ AffineSelectors.energy Adj s / 2 := by
  let f := FlatVega.weights s
  have cap (i : V) : 0≤f i ∧ f i≤ray e i := by
    simpa only [f,FlatVega.weights,originalRay,Equiv.apply_symm_apply] using
      hs (FlatVega.flatten.symm i)
  have mass : (∑ i,f i)=1/2 := (FlatVega.flatten.symm.sum_comp s).trans hm
  have bound := original_ray_lower e he f cap mass
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees f
  have pull : (fun i => f (FlatVega.flatten i)) = s := by
    funext i
    simp only [f,FlatVega.weights,Equiv.symm_apply_apply]
  rw [pull] at eq
  rw [eq]
  unfold VegaTransport.form at bound
  simp only [graph_eq] at bound
  unfold AffineSelectors.energy
  linarith

/-- Every positive point on the ray has a strict witness on the original graph. -/
theorem original_ray_strict (e : ℝ) (h0 : 0<e) (h1 : e≤1) :
    ∃ s : Vertex → ℝ, (∀ v, 0 ≤ s v ∧ s v≤originalRay e v) ∧
      (∑ v,s v)=1/2 ∧ AffineSelectors.energy Adj s / 2 < 1/50 := by
  obtain ⟨s,hs,hm,he⟩ := VegaRayUpper.original_ray_attains e h0.le h1
  refine ⟨s,hs,hm,?_⟩
  rw [he]
  have sq : e^2≤e := by nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr h1)]
  by_cases cut : e≤13/18
  · simp only [VegaRayUpper.attainedCost,if_pos cut,VegaRayUpper.leftCost]
    linarith
  · simp only [VegaRayUpper.attainedCost,if_neg cut,VegaRayUpper.rightCost]
    linarith

/-- Sharpness remains visible entirely inside the fully positive all-low registered cell. -/
theorem sharp_under_strict_guards (δ : ℝ) (hδ : 0<δ) :
    ∃ w : Vertex → ℝ, Admissible w ∧ InStrongCell (OuterForms.bits 0) w ∧
      (∀ z, 0<w z) ∧ (∀ i, pairMass w i < 11/50) ∧ SparseHalf w ∧
      ∀ s : Vertex → ℝ, (∀ i, 0 ≤ s i ∧ s i≤w i) → (∑ i,s i)=1/2 →
        1/50-δ < AffineSelectors.energy Adj s / 2 := by
  let e : ℝ := min 1 δ
  have h0 : 0<e := lt_min (by norm_num) hδ
  have h1 : e≤1 := min_le_left _ _
  have hd : e≤δ := min_le_right _ _
  obtain ⟨adm,cell,hpos,pairs⟩ := original_ray_admissible e h0 h1
  obtain ⟨half,hbox,hm,hcost⟩ := original_ray_strict e h0 h1
  refine ⟨originalRay e,adm,cell,hpos,pairs,⟨half,hbox,hm,?_⟩,?_⟩
  · unfold AffineSelectors.energy at hcost
    linarith
  · intro s hs hmass
    have h := original_cost_lower e h0.le s hs hmass
    linarith

end VegaC00Sharp
#print axioms VegaC00Sharp.original_cost_lower
#print axioms VegaC00Sharp.original_ray_strict
#print axioms VegaC00Sharp.sharp_under_strict_guards
