prelude
import FleetHelpers.MarkedCore
import FleetHelpers.MarkedRelabelling
import Init.Data.List.Find

namespace FleetHelpers.MarkedAncestor

open FleetHelpers.MarkedCore

theorem allowedProjection (selected : Nat → Bool) (allowed : Nat × Nat → Bool)
    (xs : List (Nat × Nat))
    (safe : ∀ t ∈ xs, selected t.1 = true → allowed t = true) :
    pickMask selected (xs.map Prod.fst) =
      pickMask selected ((xs.filter allowed).map Prod.fst) ∧
    pickCount selected (xs.map Prod.fst) =
      pickCount selected ((xs.filter allowed).map Prod.fst) := by
  induction xs with
  | nil => simp [pickMask, pickCount]
  | cons x xs ih =>
    have tail := ih (fun t ht h => safe t (List.mem_cons_of_mem x ht) h)
    cases ha : allowed x with
    | true =>
      simp [ha, pickMask, pickCount, tail.1, tail.2]
    | false =>
      have unselected : selected x.1 = false := by
        cases hs : selected x.1 with
        | false => rfl
        | true =>
          have z := safe x (by simp) hs
          simp [ha] at z
      simp [ha, pickMask, pickCount, unselected, tail.1, tail.2]

theorem belongsToCoreChoices (selected : Nat → Bool) (g : Nat)
    (legal : ∀ row ∈ six.tripleData, selected row.1 = true →
      (row.2 &&& g) != 0)
    (size : Nat) (card : pickCount selected (six.tripleData.map Prod.fst) = size) :
    pickMask selected (six.tripleData.map Prod.fst) ∈ coverChoices (hitAtoms six g) size := by
  have h := allowedProjection selected (fun row => (row.2 &&& g) != 0) six.tripleData legal
  have size' : size = pickCount selected (hitAtoms six g) := by
    rw [← card]
    exact h.2
  rw [h.1, size']
  exact choicesComplete _ _

def assembled (left right k : Nat) : List Nat :=
  let pairs := FleetHelpers.MarkedRelabelling.masks 6 2
  let triples := FleetHelpers.MarkedRelabelling.masks 6 3
  let old := ((triples.zip (List.range 20)).filter
    (fun t => ((1 <<< t.2) &&& k) != 0)).map (fun t => t.1 <<< 2)
  let sides := fun g => ((pairs.zip (List.range 15)).filter
    (fun p => ((1 <<< p.2) &&& g) == 0)).map (fun p => p.1 <<< 2)
  old ++ (sides left).map (fun p => p ||| 1) ++ (sides right).map (fun p => p ||| 2)

theorem assembleIdentical (g k : Nat) :
    assembled g g k = FleetHelpers.MarkedRelabelling.fromShape g k := rfl

def inverseCore (code j : Nat) : Nat := (List.range 6).findIdx (fun i => moveVertex code i == j)

def fullMap (w : Witness) : Option (Nat × List Nat) :=
  match FleetHelpers.MarkedRelabelling.sixToEight[w.kind]? with
  | none => none
  | some (_,target,baseMap) =>
    let rho := [0,1] ++ (List.range 6).map (fun j => baseMap[2+inverseCore w.permutation j]?.getD 8)
    some (target,rho)

def checkFullMap (w : Witness) : Bool :=
  match fullMap w with
  | none => false
  | some (index,rho) =>
    match FleetHelpers.MarkedRelabelling.eightParents[index]? with
    | none => false
    | some target => FleetHelpers.MarkedRelabelling.matchesFamily 8
        (FleetHelpers.MarkedRelabelling.fromShape w.missing w.core) target rho

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

theorem everyFullMap : every checkFullMap sixWitnesses = true := by decide +kernel

theorem matchingParent {left right k : Nat}
    (hl : recognized left k = true) (hr : recognized right k = true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled left right k) target rho = true := by
  have eqLink := coverUnique hl hr
  subst right
  rw [assembleIdentical]
  cases found : lookupCore k with
  | none => simp [recognized, found] at hl
  | some w =>
    have member : w ∈ sixWitnesses := List.mem_of_find?_eq_some found
    have ck : w.core = k := by
      have yes := List.find?_some found
      simpa using yes
    have lk : w.missing = left := by simpa [recognized, found] using hl
    have mapOK := everyMem everyFullMap member
    cases m : fullMap w with
    | none => simp [checkFullMap, m] at mapOK
    | some ix =>
      rcases ix with ⟨index,rho⟩
      cases h : FleetHelpers.MarkedRelabelling.eightParents[index]? with
      | none => simp [checkFullMap, m, h] at mapOK
      | some target =>
        refine ⟨index,rho,target,h,?_⟩
        simpa [checkFullMap, m, h, lk, ck] using mapOK

theorem typedRootTransfer (left right ordinary : Nat → Bool)
    (size miss : Nat)
    (regime : (size=10 ∧ miss=3) ∨ (size=12 ∧ miss=4))
    (dl : pickCount left (powers 15)=miss) (dr : pickCount right (powers 15)=miss)
    (edges : pickCount ordinary (six.tripleData.map Prod.fst)=size)
    (legalLeft : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 15)) != 0)
    (legalRight : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 15)) != 0)
    (noTet : tetraFree six (pickMask ordinary (six.tripleData.map Prod.fst))=true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled (pickMask left (powers 15))
        (pickMask right (powers 15)) (pickMask ordinary (six.tripleData.map Prod.fst)))
        target rho = true := by
  apply matchingParent
  · apply classifiedCore regime _ (belongsToCoreChoices ordinary _ legalLeft size edges) noTet
    simpa only [dl] using choicesComplete left (powers 15)
  · apply classifiedCore regime _ (belongsToCoreChoices ordinary _ legalRight size edges) noTet
    simpa only [dr] using choicesComplete right (powers 15)

#print axioms allowedProjection
#print axioms matchingParent
#print axioms typedRootTransfer
end FleetHelpers.MarkedAncestor
