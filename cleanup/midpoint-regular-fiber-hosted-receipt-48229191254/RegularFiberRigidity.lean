module

public import Mathlib.Analysis.Calculus.MeanValue

/-! A zero-derivative criterion localized to an open set of values. -/

public section

open Set

namespace MidpointRegularFiber

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the derivative vanishes whenever the value of a differentiable field
lies in an open regularity region, hitting the region once forces constancy
on the entire connected domain. -/
theorem constant_of_regular_value {Ω : Set E} {U : Set F} {f : E → F} {p : E}
    (openDomain : IsOpen Ω) (connected : IsPreconnected Ω)
    (smooth : DifferentiableOn ℝ f Ω) (regular : IsOpen U)
    (vanishes : ∀ x ∈ Ω, f x ∈ U → fderiv ℝ f x = 0)
    (atPoint : p ∈ Ω) (hits : f p ∈ U) : ∀ x ∈ Ω, f x = f p := by
  let V := Ω ∩ f ⁻¹' U
  have openV : IsOpen V := smooth.continuousOn.isOpen_inter_preimage openDomain regular
  have zeroV : V.EqOn (fderiv ℝ f) 0 := fun x hx => vanishes x hx.1 hx.2
  have openFiber := openV.isOpen_inter_preimage_of_fderiv_eq_zero
    (smooth.mono (inter_subset_left : V ⊆ Ω)) zeroV {f p}
  have openOther := smooth.continuousOn.isOpen_inter_preimage openDomain
    (isClosed_singleton (x := f p)).isOpen_compl
  have disjoint : Disjoint (V ∩ f ⁻¹' {f p}) (Ω ∩ f ⁻¹' ({f p} : Set F)ᶜ) :=
    Set.disjoint_left.mpr fun _ hf hc => hc.2 hf.2
  have covers : Ω ⊆ (V ∩ f ⁻¹' {f p}) ∪ (Ω ∩ f ⁻¹' ({f p} : Set F)ᶜ) := by
    intro x hx
    by_cases same : f x = f p
    · have hxU : f x ∈ U := by simpa only [same] using hits
      exact Or.inl ⟨⟨hx, hxU⟩, same⟩
    · exact Or.inr ⟨hx, same⟩
  have occupied : (Ω ∩ (V ∩ f ⁻¹' {f p})).Nonempty :=
    ⟨p, atPoint, ⟨atPoint, hits⟩, rfl⟩
  have subset := connected.subset_left_of_subset_union openFiber openOther
    disjoint covers occupied
  exact fun _ hx => (subset hx).2

/-- A continuous field constrained by a linear equation in its derivative is
constant as soon as it reaches an injective symbol in an open regularity region. -/
theorem constant_of_injective_symbol {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Set E} {f : E → F} {p : E}
    (symbol : F → (E →L[ℝ] F) →L[ℝ] G)
    (openDomain : IsOpen Ω) (connected : IsPreconnected Ω)
    (smooth : DifferentiableOn ℝ f Ω)
    (regular : IsOpen {c | Function.Injective (symbol c)})
    (equation : ∀ x ∈ Ω, symbol (f x) (fderiv ℝ f x) = 0)
    (atPoint : p ∈ Ω) (hits : Function.Injective (symbol (f p))) :
    ∀ x ∈ Ω, f x = f p := by
  apply constant_of_regular_value openDomain connected smooth regular _ atPoint hits
  intro x hx inj
  exact inj ((equation x hx).trans (map_zero (symbol (f x))).symm)

end MidpointRegularFiber
