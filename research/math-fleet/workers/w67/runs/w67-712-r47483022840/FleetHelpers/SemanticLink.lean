prelude
import FleetHelpers.MarkedLinkTransport
namespace FleetHelpers.SemanticLink
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedRelabelling
open FleetHelpers.FamilyIsomorphism

theorem allOfFrom {α : Type} {p : α → Bool} {xs : List α}
    (allYes : ∀ x∈xs, p x = true) : allOf p xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := allYes x (by simp)
    have tail := ih (fun y hy => allYes y (List.mem_cons_of_mem x hy))
    simp [allOf, hx, tail]

theorem isoCertificate {n : Nat} {a tar rho : List Nat}
    (iso : Isomorphism n a tar rho) (len : a.length = tar.length) :
    matchesFamily n a tar rho = true := by
  have lp : rho.length=n := by simpa using iso.1.length_eq
  have vertices : allOf (fun i => rho.contains i) (List.range n) = true := by
    apply allOfFrom
    intro i hi
    simpa using iso.1.mem_iff.mpr hi
  have edges : allOf (fun t => tar.contains (moved rho t)) a = true := by
    apply allOfFrom
    intro t ht
    simpa using iso.2.1 t ht
  have inverseEdges : allOf (fun t => (a.map (moved rho)).contains t) tar = true := by
    apply allOfFrom
    intro t ht
    have hit : t∈a.map (moved rho) := List.mem_map.mpr (iso.2.2 t ht)
    simpa using hit
  unfold matchesFamily
  rw [vertices,edges,inverseEdges,lp,len]
  simp

#print axioms isoCertificate
end FleetHelpers.SemanticLink
