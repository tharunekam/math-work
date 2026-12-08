module

public import CubicLabels
public import CubicModelTypes

public section

namespace Erdos552.HostCubic

/-- A cubic component of the common-neighbor leave determines all vertices
and all adjacency in the host. The host vertex type need not be assumed finite. -/
theorem cubic_model_alignment {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E)
    (core : Fin 4 → V) (inj : Injective core) (closed : wholeLeave E core)
    (deg : ∀ i, degreeThree E (core i)) : Nonempty (LabelledModel E) := by
  classical
  obtain ⟨c,hc,hl,hd,hm⟩ := extract_matching symm loopless sq core inj closed deg
  obtain ⟨F⟩ := frame_exists hc hl sq hd hm
  obtain ⟨extra,he⟩ := extra_label F hl loopless symm sq
  obtain ⟨boundaryShape,extraShape⟩ := frame_edge_shape F hl loopless symm sq
  refine ⟨⟨c, F.boundary, extra, hc, F.injective, (fun i b => Ne.symm (F.outside b i)),
    (fun v hv => ((he v).mp hv).1), (fun v hv => ((he v).mp hv).2), ?_, hm,
    frame_incidence F, boundaryShape, ?_, ?_⟩⟩
  · intro v
    by_cases a : ∃ i, v = c i
    · exact Or.inl a
    by_cases b : ∃ j, v = F.boundary j
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ((he v).mpr ⟨fun i h => a ⟨i,h⟩,fun j h => b ⟨j,h⟩⟩))
  · intro x hx i edge
    obtain ⟨xc,xb⟩ := (he x).mp hx
    rcases (F.neighbors i x).mp (symm _ _ edge) with eq | eq | eq
    · exact xc _ eq
    · exact xb _ eq
    · exact xb _ eq
  · intro x hx b
    obtain ⟨xc,xb⟩ := (he x).mp hx
    exact extraShape x xc xb b

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_model_alignment
