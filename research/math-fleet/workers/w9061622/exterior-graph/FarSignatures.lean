module

public import ComponentBoundary

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat} {F : Family p s q}

/-- Outside the six exterior labels of the component and all its quotient neighbors. -/
def Far (P : ∀ j, SixBoundary F j) (i : Fin p) (w : Fin s) : Prop :=
  ∀ j, (i=j ∨ Joined F i j) → ∀ b, w≠(P j).point b

def extBit (P : ∀ j, SixBoundary F j) (i : Fin p) (w : Fin s) (b : Fin 6) :=
  F.adjacent (.inr w) (.inr ((P i).point b))

private theorem silent_hits (P : ∀ j, SixBoundary F j) (i : Fin p) (w : Fin s) (far : Far P i w) (a : Fin 4) :
    extBit P i w (hubIndex a)=true ∨ extBit P i w (singleIndex a)=true := by
  have ne : (Sum.inl (F.label i a) : Vertex p s) ≠ .inr w := by intro h; cases h
  have common : ∃ x, F.adjacent (.inl (F.label i a)) x=true ∧ F.adjacent (.inr w) x=true := by
    apply Classical.byContradiction
    intro n
    obtain ⟨_,h,_⟩ := (F.leave i a (.inr w) ne).mp n
    cases h
  obtain ⟨x,one,two⟩ := common
  cases x with
  | inr v =>
    rcases ((P i).incidence a v).mp one with rfl|rfl
    · exact .inl two
    · exact .inr two
  | inl u =>
    obtain ⟨j,b,rfl⟩ := F.cover u
    have near : i=j ∨ Joined F i j := by
      by_cases e : i=j
      · exact .inl e
      · exact .inr ⟨e,a,b,one⟩
    rcases ((P j).incidence b w).mp ((F.symmetric _ _).trans two) with h|h <;>
      exact False.elim (far j near _ h)

/-- Three classes suffice: a missing even hub forces both even singletons;
two hubs force those two fixed neighbors; otherwise both odd singletons occur. -/
def farClass (P : ∀ j, SixBoundary F j) (i : Fin p) (w : Fin s) : Fin 3 :=
  if !(extBit P i w 0) then 0 else if extBit P i w 1 then 1 else 2

private def firstWitness (c : Fin 3) : Fin 6 := if c=0 then 2 else if c=1 then 0 else 3
private def secondWitness (c : Fin 3) : Fin 6 := if c=0 then 4 else if c=1 then 1 else 5

private theorem witnesses (P : ∀ j, SixBoundary F j) (i : Fin p) (w : Fin s) (far : Far P i w) :
    extBit P i w (firstWitness (farClass P i w))=true ∧ extBit P i w (secondWitness (farClass P i w))=true := by
  have h₀ : extBit P i w 0=true ∨ extBit P i w 2=true := silent_hits P i w far 0
  have h₁ : extBit P i w 1=true ∨ extBit P i w 3=true := silent_hits P i w far 1
  have h₂ : extBit P i w 0=true ∨ extBit P i w 4=true := silent_hits P i w far 2
  have h₃ : extBit P i w 1=true ∨ extBit P i w 5=true := silent_hits P i w far 3
  cases e : extBit P i w 0 <;> cases f : extBit P i w 1 <;>
    simp [farClass,e,f,firstWitness,secondWitness] at * <;> grind

theorem far_class_injective (P : ∀ j, SixBoundary F j) (i : Fin p) {v w : Fin s}
    (hv : Far P i v) (hw : Far P i w) (eq : farClass P i v=farClass P i w) : v=w := by
  have h := witnesses P i v hv
  have k := witnesses P i w hw
  rw [←eq] at k
  by_cases e : v=w
  · exact e
  · have ne : (Sum.inr v : Vertex p s)≠.inr w := fun a => e (Sum.inr.inj a)
    have same := F.squareFree _ _ _ _ ne h.1 k.1 h.2 k.2
    have diff : ∀ c : Fin 3, firstWitness c≠secondWitness c := by decide
    exact False.elim (diff _ ((P i).injective (Sum.inr.inj same)))

#print axioms far_class_injective

end Erdos552.ExteriorGraph
