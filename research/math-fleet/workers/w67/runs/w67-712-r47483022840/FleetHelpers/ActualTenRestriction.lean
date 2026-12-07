prelude
import FleetHelpers.MarkedLinkTransport
import FleetHelpers.MarkedTenTransfer

namespace FleetHelpers.ActualTenRestriction

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedRelabelling
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.MarkedLinkTransport

private theorem sumSelected {α : Type} (p : α → Bool) (xs : List α) :
    sumBy (fun t => if p t then 1 else 0) xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [sumBy, h, ih] <;> omega

theorem edgeCountSelected (n : Nat) (p : Nat → Bool) :
    edgeCount n p = (selectedEdges n p).length := sumSelected p (FleetHelpers.MarkedCore.masks n 3)

private theorem notAll {α : Type} (f : α → Bool) (xs : List α) (x : α)
    (mem : x∈xs) (absent : f x=false) : allOf f xs = false := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with same | rest
    · subst a; simp [allOf, absent]
    · simp [allOf, ih rest]

def allSides (g : List Nat) : Bool :=
  every (fun t => sides 9 t == FleetHelpers.MarkedTenTransfer.possiblePairs.filter
     (fun p => (t &&& p) == p)) g

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem exactOldPairSets : every allSides nineParents = true := by decide +kernel
theorem everyNineSize : every (fun old => old.length == 51) nineParents = true := by decide +kernel

theorem actualTen {v index : Nat} (outside : v ∈ outside10) (eligible : index < 3)
    (chosen : Nat → Bool) (size : edgeCount 10 chosen = 73)
    (ordinary : Ordinary 10 chosen) (uncovered : Uncovered 10 chosen)
    (rho target : List Nat)
    (parent : nineParents[index]? = some target)
    (iso : matchesFamily 9 (selectedEdges 9 (restricted v chosen)) target rho = true)
    (mapGeo : validateTransport 9 rho = true) : False := by
  have extracted := tenExtraction chosen outside
  have converted := transportLink (n:=9) (by decide) iso mapGeo (extracted.forbiddenTriangles ordinary)
  have targetInside : target ∈ nineParents := List.mem_of_getElem? parent
  have ts : target.length = 51 := by simpa using everyMem everyNineSize targetInside
  have rowLength : (selectedEdges 9 (restricted v chosen)).length = target.length := by
    simp [matchesFamily, and_assoc] at iso
    exact iso.2.2.1
  have nOld : edgeCount 9 (restricted v chosen)=51 := (edgeCountSelected _ _).trans (rowLength.trans ts)
  have mass := extracted.decomposition
  change edgeCount 10 chosen = edgeCount 9 (restricted v chosen) +
    sumBy (indicator (newLink v chosen)) (FleetHelpers.MarkedCore.masks 9 2) at mass
  have nextCount := converted.count
  have twentyTwo : sumBy (indicator (carried rho (newLink v chosen))) (FleetHelpers.MarkedCore.masks 9 2) = 22 := by omega
  let finalLink := carried rho (newLink v chosen)
  have c : FleetHelpers.MarkedTenTransfer.newLinkCount finalLink = 22 := by
    change (FleetHelpers.MarkedTenTransfer.bit (finalLink 3)) + ((((((FleetHelpers.MarkedTenTransfer.bit (finalLink 5)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 6))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 9)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 10)))) + (((FleetHelpers.MarkedTenTransfer.bit (finalLink 12)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 17))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 18)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 20))))) + ((((FleetHelpers.MarkedTenTransfer.bit (finalLink 24)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 33))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 34)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 36)))) + (((FleetHelpers.MarkedTenTransfer.bit (finalLink 40)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 48))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 65)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 66)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 68))))))) + (((((FleetHelpers.MarkedTenTransfer.bit (finalLink 72)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 80))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 96)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 129)))) + (((FleetHelpers.MarkedTenTransfer.bit (finalLink 130)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 132))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 136)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 144)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 160)))))) + ((((FleetHelpers.MarkedTenTransfer.bit (finalLink 192)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 257))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 258)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 260)))) + (((FleetHelpers.MarkedTenTransfer.bit (finalLink 264)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 272))) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 288)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 320)) + (FleetHelpers.MarkedTenTransfer.bit (finalLink 384)))))))) = 22
    change ((FleetHelpers.MarkedTenTransfer.bit (finalLink 3)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 5)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 6)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 9)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 10)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 12)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 17)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 18)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 20)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 24)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 33)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 34)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 36)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 40)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 48)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 65)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 66)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 68)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 72)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 80)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 96)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 129)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 130)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 132)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 136)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 144)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 160)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 192)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 257)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 258)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 260)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 264)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 272)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 288)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 320)) + ((FleetHelpers.MarkedTenTransfer.bit (finalLink 384)) + 0)))))))))))))))))))))))))))))))))))) = 22 at twentyTwo
    simpa only [Nat.add_zero,Nat.add_assoc] using twentyTwo
  apply FleetHelpers.MarkedTenTransfer.noMarkedTenLift index eligible target parent finalLink c
    (converted.mark (extracted.missingArc uncovered))
  intro t ht
  obtain ⟨p,hp,no⟩ := converted.avoids t ht
  have ready := everyMem exactOldPairSets targetInside
  have sets : sides 9 t = FleetHelpers.MarkedTenTransfer.possiblePairs.filter
      (fun q => (t &&& q)==q) := by simpa using everyMem ready ht
  rw [sets] at hp
  exact notAll finalLink _ p hp no

#print axioms actualTen
end FleetHelpers.ActualTenRestriction
