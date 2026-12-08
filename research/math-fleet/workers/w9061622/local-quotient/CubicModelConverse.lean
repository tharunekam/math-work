module

public import CubicModelTypes
public import ModelWitnesses

public section

namespace Erdos552.HostCubic

/-- An adjacency-preserving bijection transports the entire leave cycle
and its degree-three property, including absence of outside leave edges. -/
private theorem transport_cycle {U V : Type} {A : U → U → Prop} {E : V → V → Prop}
    (f : U → V) (inj : Injective f) (onto : ∀ v, ∃ u, f u = v)
    (edges : ∀ u w, E (f u) (f w) ↔ A u w) (c : Fin 4 → U)
    (hc : Injective c) (closed : wholeLeave A c) (deg : ∀ i, degreeThree A (c i)) :
    ∃ c' : Fin 4 → V, Injective c' ∧ wholeLeave E c' ∧ ∀ i, degreeThree E (c' i) := by
  let c' := fun i => f (c i)
  refine ⟨c', (fun ⦃i j⦄ e => hc (inj e)), ?_, ?_⟩
  · intro i v ne
    obtain ⟨w,rfl⟩ := onto v
    have different : c i ≠ w := fun eq => ne (congrArg f eq)
    have transfer : (∃ x, E (c' i) x ∧ E (f w) x) ↔ ∃ x, A (c i) x ∧ A w x := by
      constructor
      · rintro ⟨x,hi,hw⟩
        obtain ⟨a,rfl⟩ := onto x
        exact ⟨a,(edges _ _).mp hi,(edges _ _).mp hw⟩
      · rintro ⟨a,hi,hw⟩
        exact ⟨f a,(edges _ _).mpr hi,(edges _ _).mpr hw⟩
    rw [transfer, closed i w different]
    constructor
    · rintro ⟨j,h,p⟩
      exact ⟨j,congrArg f h,p⟩
    · rintro ⟨j,h,p⟩
      exact ⟨j,inj h,p⟩
  · intro i
    obtain ⟨a,b,d,hab,had,hbd,h⟩ := deg i
    refine ⟨f a,f b,f d,fun e => hab (inj e),fun e => had (inj e),fun e => hbd (inj e),?_⟩
    intro x
    obtain ⟨u,rfl⟩ := onto x
    change E (f (c i)) (f u) ↔ _
    rw [edges, h]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (e | e | e)
      · exact Or.inl (inj e)
      · exact Or.inr (Or.inl (inj e))
      · exact Or.inr (Or.inr (inj e))

/-- Both explicit models contain a cubic leave component after any relabeling. -/
theorem cubic_cycle_of_model {V : Type} {E : V → V → Prop}
    (model : IsModel E 10 ∨ IsModel E 11) :
    ∃ c : Fin 4 → V, Injective c ∧ wholeLeave E c ∧ ∀ i, degreeThree E (c i) := by
  rcases model with short | long
  · obtain ⟨f,inj,onto,edges⟩ := short
    obtain ⟨c,hc,hl,hd⟩ := canonical_witnesses.1
    exact transport_cycle f inj onto edges c hc hl hd
  · obtain ⟨f,inj,onto,edges⟩ := long
    obtain ⟨c,hc,hl,hd⟩ := canonical_witnesses.2
    exact transport_cycle f inj onto edges c hc hl hd

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_cycle_of_model
