module

public import CubicFrameRows
public import ExtractMatching
import all CubicCycleBoundary

public section

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

/-- The exterior of the named frame contains zero or one vertex. This
chooses its optional label from actual host vertices. -/
theorem extra_label (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E) :
    ∃ extra : Option V, ∀ v, extra = some v ↔
      (∀ i, v ≠ core i) ∧ (∀ b, v ≠ F.boundary b) := by
  classical
  by_cases h : ∃ x, (∀ i, x ≠ core i) ∧ (∀ b, x ≠ F.boundary b)
  · obtain ⟨x, xc, xb⟩ := h
    refine ⟨some x, fun v => ⟨?_, ?_⟩⟩
    · intro e
      have ex := Option.some.inj e
      subst v
      exact ⟨xc,xb⟩
    · rintro ⟨vc,vb⟩
      exact congrArg some (outside_unique F hl loopless symm square x v xc xb vc vb)
  · refine ⟨none, fun v => ?_⟩
    constructor
    · intro e
      cases e
    · exact fun e => False.elim (h ⟨v,e⟩)

private theorem incident_iff : ∀ b i, incident b i = true ↔ b = hub i ∨ b = single i := by decide

/-- Core–boundary incidence computed from the frame with no exterior
adjacency assumptions. -/
theorem frame_incidence (F : CubicFrame E core) (i : Fin 4) (b : Fin 6) :
    E (core i) (F.boundary b) ↔ incident b i = true := by
  rw [F.neighbors, incident_iff]
  constructor
  · rintro (e | e | e)
    · exact False.elim (F.outside _ _ e)
    · exact Or.inl (F.injective e)
    · exact Or.inr (F.injective e)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.extra_label
#print axioms Erdos552.HostCubic.frame_incidence
