prelude
import Support26407PredecessorRows
import Support26407PredecessorForcing
import Support26407BranchConclusion

namespace Support26407PredecessorConclusion
open Repeated41TailEulerOvershoot Support26407DirectMasks Support26407PredecessorForcing
open Support26407PredecessorRows Support26407PackingPhysical

/-- The initial ordinary primes needed on each arm; the remaining four
predecessor implications are discharged by the finite certificates. -/
def initial : Arm → List Nat
  | .x => fixed++[26407,131071,166783]
  | .y => fixed++[26407,131071,262111,524287]

theorem x_forces {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : initial .x ⊆ V) : 524287∈V := by
  exact force_split (p:=1048447) h (by decide +kernel) (by decide +kernel) known xAbsent xPresent

theorem y_forces {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : initial .y ⊆ V) : 524221∈V ∧ 671743∈V ∧ 4194271∈V := by
  have a : 524221∈V := force h (by decide +kernel) known y524221
  have b : 671743∈V := force h (by decide +kernel) known y671743
  have late := add_known (add_known known a) b
  exact ⟨a,b,force h (by decide +kernel) late y4194271⟩

theorem anchors_from_initial (arm : Arm) {V : List Nat} {u v seed : Nat}
    (h : Support V u v seed) (known : initial arm ⊆ V) : anchors arm ⊆ V := by
  cases arm with
  | x => exact add_known known (x_forces h known)
  | y =>
    obtain ⟨a,b,c⟩ := y_forces h known
    exact add_known (add_known (add_known known a) b) c

/-- From the shorter initial prime lists one obtains the actual nine-mask
classification with every numerical and forest premise proved. -/
theorem physical_masks (arm : Arm) {V : List Nat} {u v seed : Nat}
    (h : Support V u v seed) (known : initial arm ⊆ V) :
    actual arm V ∈ Support26407PackingRows.candidates arm :=
  Support26407BranchConclusion.physical_masks arm h.distinct (anchors_from_initial arm h known)
    h.binaryFloor h.otherFloor h.ordinary h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance

theorem named_intersection (arm : Arm) {V : List Nat} {u v seed : Nat}
    (h : Support V u v seed) (known : initial arm ⊆ V) :
    (names arm).filter (fun q => V.contains q) ∈ Support26407BranchConclusion.intersections arm :=
  Support26407BranchConclusion.decode arm V (physical_masks arm h known)

#print axioms x_forces
#print axioms y_forces
#print axioms physical_masks
#print axioms named_intersection
end Support26407PredecessorConclusion
