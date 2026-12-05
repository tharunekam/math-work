import BoxPolicy
import C00BoundaryLower
import H1Bridge

open scoped BigOperators

namespace VegaRayEndpoint
noncomputable section
open W113Vega13
open W113Vega13.AffineSelectors (energy)
open VegaC00Sharp (ray)

abbrev V := Fin 13

/-- The graph on the enumerator's thirteen coordinates is exactly the registered flat graph. -/
private def registeredGraph : SimpleGraph V where
  Adj := FlatVega.graph
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel registeredGraph.Adj := inferInstanceAs (DecidableRel FlatVega.graph)

def full (b : V → Bool) : Finset V := Finset.univ.filter fun i => b i = true

def residual (t : ℝ) (b : V → Bool) : ℝ := 1/2 - ∑ i ∈ full b, ray t i

def selector (t : ℝ) (p : V) (b : V → Bool) : V → ℝ :=
  VegaBox.policy (ray t) (1/2) p (full b)

theorem selector_apply (t : ℝ) (p : V) (b : V → Bool) (i : V) :
    selector t p b i = if i = p then residual t b else if b i then ray t i else 0 := by
  simp [selector, VegaBox.policy, residual, full]

def originalSelector (t : ℝ) (p : V) (b : V → Bool) (v : Vertex) : ℝ :=
  selector t p b (FlatVega.flatten v)

/-- All side conditions required for a real endpoint represented by the thirteen flags and pivot. -/
structure Feasible (t : ℝ) (p : V) (b : V → Bool) : Prop where
  pivot_false : b p = false
  full_positive : ∀ i, b i = true → 0 < ray t i
  residual_nonneg : 0 ≤ residual t b
  residual_le : residual t b ≤ ray t p
  box : ∀ i, 0 ≤ selector t p b i ∧ selector t p b i ≤ ray t i
  mass : (∑ i, selector t p b i) = 1/2

/-- A vanishing capacity has a false full flag and carries exactly zero selected mass. -/
theorem Feasible.zero_capacity {t : ℝ} {p : V} {b : V → Bool}
    (h : Feasible t p b) (i : V) (hz : ray t i = 0) :
    b i = false ∧ selector t p b i = 0 := by
  have hs : selector t p b i = 0 := le_antisymm ((h.box i).2.trans_eq hz) (h.box i).1
  cases he : b i with
  | false => exact ⟨rfl, hs⟩
  | true =>
    have hp := h.full_positive i he
    rw [hz] at hp
    exact (lt_irrefl _ hp).elim

/-- The real half can be replaced by one of the enumerated Boolean-full-set/pivot policies. -/
theorem flat_half_to_policy (t : ℝ) (s : V → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ray t i) (hm : (∑ i, s i) = 1/2) :
    ∃ (p : V) (b : V → Bool), Feasible t p b ∧
      energy FlatVega.graph (selector t p b) ≤ energy FlatVega.graph s := by
  obtain ⟨p, F, hp, hpos, h0, hcap, hbox, hmass, he⟩ :=
    VegaBox.exists_policy_no_larger registeredGraph (ray t) s (1/2) hs hm
  let b : V → Bool := fun i => decide (i ∈ F)
  have hF : full b = F := by ext i; simp [full, b]
  have hsel : selector t p b = VegaBox.policy (ray t) (1/2) p F := by rw [selector, hF]
  have hr : residual t b = 1/2 - ∑ i ∈ F, ray t i := by rw [residual, hF]
  refine ⟨p, b, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [b, hp]
  · intro i hi
    exact hpos i (of_decide_eq_true hi)
  · rwa [hr]
  · rwa [hr]
  · rwa [hsel]
  · rwa [hsel]
  · change VegaBox.orderedEnergy registeredGraph (selector t p b) ≤ VegaBox.orderedEnergy registeredGraph s
    rwa [hsel]

/-- The replacement preserves half mass on the original vertex type and cannot increase the
literal ordered adjacency energy. No strict positivity of the ray capacities is assumed. -/
theorem original_half_to_policy (t : ℝ) (s : Vertex → ℝ)
    (hs : ∀ v, 0 ≤ s v ∧ s v ≤ ray t (FlatVega.flatten v)) (hm : (∑ v, s v) = 1/2) :
    ∃ (p : V) (b : V → Bool), Feasible t p b ∧
      (∀ v, 0 ≤ originalSelector t p b v ∧
        originalSelector t p b v ≤ ray t (FlatVega.flatten v)) ∧
      (∑ v, originalSelector t p b v) = 1/2 ∧
      energy Adj (originalSelector t p b) ≤ energy Adj s := by
  let x : V → ℝ := fun i => s (FlatVega.flatten.symm i)
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ ray t i := by
    intro i
    simpa only [x, Equiv.apply_symm_apply] using hs (FlatVega.flatten.symm i)
  have hm' : (∑ i, x i) = 1/2 := (FlatVega.flatten.symm.sum_comp s).trans hm
  obtain ⟨p, b, h, he⟩ := flat_half_to_policy t x hx hm'
  refine ⟨p, b, h, fun v => h.box (FlatVega.flatten v),
    (FlatVega.flatten.sum_comp (selector t p b)).trans h.mass, ?_⟩
  have pull : (fun v => x (FlatVega.flatten v)) = s := by
    funext v
    simp only [x, Equiv.symm_apply_apply]
  calc
    energy Adj (originalSelector t p b) = energy FlatVega.graph (selector t p b) :=
      FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees _
    _ ≤ energy FlatVega.graph x := he
    _ = energy Adj (fun v => x (FlatVega.flatten v)) :=
      (FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees x).symm
    _ = energy Adj s := congrArg (energy Adj) pull

end
end VegaRayEndpoint
#print axioms VegaRayEndpoint.flat_half_to_policy
#print axioms VegaRayEndpoint.original_half_to_policy
#print axioms VegaRayEndpoint.Feasible.zero_capacity
