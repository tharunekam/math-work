import NormalizeCuts
import AnchorRecode

namespace Ramsey552.StepDeficiency
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.RestoreCases
open Ramsey552.NormalizeCuts Ramsey552.AnchorRecode

/-- For every allowed restoration in an arbitrary intermediate residual
gadget, there is a finite component coding in which the odd-component
deficiency increases or stays equal. The new graph is expressed in the
one-vertex coordinates; NormalizeCuts.inserted is its explicit graph
isomorphism to the full gadget's induced residual after insertion. -/
theorem actualStep {V P Q I : Type} [DecidableEq I] (G : Gadget V P Q)
    (start live : Tok P Q → Prop) (contains : ∀ t, start t → live t)
    (within : ∀ t, live t → target G start t) (x : Tok P Q) (dead : ¬live x) (allowed : target G start x)
    (C : Coding (Live live) I (Residual G live)) :
    ∃ a b : Option I,
    ∃ touch : ∀ z, Touched (Residual G live) (Link G live x) z ↔
      IsTouched ((renamed C a b).owner z),
    (∀ u v, inserted live x u = inserted live x v → u = v) ∧
    (∀ v, ∃ u, inserted live x u = v) ∧
    (∀ u v, Added (Residual G live) (Link G live x) u v ↔
      Residual G (insertToken live x) (inserted live x u) (inserted live x v)) ∧
    ∀ [DecidableEq (Remaining a b)] (vertices : Enumeration (Live live))
      (classes : Enumeration (Remaining a b)) (y : Nat),
    (codedOdd (renamed C a b) vertices.elems
      ([.inl false,.inl true] ++ classes.elems.map Sum.inr):Int) - (y+1:Int) ≤
    (codedOdd (restoreCode (fun u v h => adjSymm G u.val v.val h) (renamed C a b) touch)
      (none::vertices.elems.map some) (none::classes.elems.map some):Int) - (y:Int) := by
  let A := NormalizeCuts.next G start live contains within x allowed
  obtain ⟨a,b,touch⟩ := labelsFromAnchors C A.representatives A.bound
    (fun z => anchorComponents G live x 2 A z)
  refine ⟨a,b,touch,insertedInjective live x dead, insertedSurjective live x,
    insertedAdjacency G live x,?_⟩
  intro inst vertices classes y
  exact oddDeficiencyRestore (fun u v h => adjSymm G u.val v.val h)
    (renamed C a b) touch vertices classes y

#print axioms actualStep
end Ramsey552.StepDeficiency
