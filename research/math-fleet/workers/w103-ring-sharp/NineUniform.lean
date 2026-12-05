import NineNativeMaximum
import BoundaryRingExact

/-! The nine-element classification in the same full-ring predicate as the
larger product-ring constructions. -/
namespace Ramsey552.NineUniform
open BoundaryRingExact

variable {R:Type u} [CommRing R] [Fintype R]

theorem feasible_iff (size:Fintype.card R=9) (k:Nat) : Feasible R k ↔ NineExactLift.Feasible R k := by
  unfold Feasible NineExactLift.Feasible
  rw [size]

theorem lower (size:Fintype.card R=9) : Feasible R 6 :=
  (feasible_iff size 6).mpr (NineNativeMaximum.lower size)

theorem maximum (size:Fintype.card R=9) (nf:¬IsField R) :
    Feasible R 6 ∧ ∀ k,Feasible R k→k≤6 := by
  have exactMax:=NineNativeMaximum.maximum size nf
  exact ⟨lower size,fun k h=>exactMax.2 k ((feasible_iff size k).mp h)⟩

#print axioms feasible_iff
#print axioms lower
#print axioms maximum
end Ramsey552.NineUniform
