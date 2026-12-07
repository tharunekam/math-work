prelude
import FleetHelpers.SemanticLink
import FleetHelpers.MarkedFamilyBounds
namespace FleetHelpers.PhysicalEightMap
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedAncestor
open FleetHelpers.MarkedCoreEnvelope
open FleetHelpers.MarkedRelabelling
open FleetHelpers.SmallOrdinaryBounds
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.PhysicalEight
open FleetHelpers.PhysicalEightFamily
open FleetHelpers.FamilyIsomorphism
open FleetHelpers.MarkedLinkTransport
open FleetHelpers.SemanticLink

def NamedEight (ix : Nat) (rho : List Nat) : Prop :=
  ∃ w∈sixWitnesses, fullMap w=some (ix,rho)

theorem matchingWithMap {left right k : Nat}
    (hl : recognized left k = true) (hr : recognized right k = true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled left right k) target rho = true ∧ validateTransport 8 rho = true ∧ NamedEight index rho := by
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
    have geo := everyMem eightTransportMaps member
    cases m : fullMap w with
    | none => simp [checkFullMap, m] at mapOK
    | some ix =>
      rcases ix with ⟨index,rho⟩
      cases h : FleetHelpers.MarkedRelabelling.eightParents[index]? with
      | none => simp [checkFullMap, m, h] at mapOK
      | some target =>
        refine ⟨index,rho,target,h,?_,?_,w,member,m⟩
        · simpa [checkFullMap, m, h, lk, ck] using mapOK
        · simpa [validEightMap,m] using geo


theorem qualifiedRoot (left right ordinary : Nat → Bool)
    (edgeCap : pickCount ordinary (six.tripleData.map Prod.fst) ≤ 14)
    (high : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      (15-pickCount left (powers 15)) + (15-pickCount right (powers 15)))
    (ll : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 15)) != 0)
    (lr : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 15)) != 0)
    (safe : tetraFree six (pickMask ordinary (six.tripleData.map Prod.fst))=true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled (pickMask left (powers 15))
        (pickMask right (powers 15)) (pickMask ordinary (six.tripleData.map Prod.fst)))
        target rho = true ∧ validateTransport 8 rho = true ∧ NamedEight index rho := by
  have ml : pickCount left (powers 15) ≤ 15 := countSelectedLeLength left (powers 15)
  have mr : pickCount right (powers 15) ≤ 15 := countSelectedLeLength right (powers 15)
  have bl := eightThreshold edgeCap ml (fastContains left (powers 15))
    (projected ordinary _ ll) safe
  have br := eightThreshold edgeCap mr (fastContains right (powers 15))
    (projected ordinary _ lr) safe
  have eq := directEqualSize ml mr (fun e => (bl e).1) (fun e => (br e).1) high
  have leftLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount left (powers 15)) := by omega
  have rightLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount right (powers 15)) := by omega
  exact matchingWithMap (bl leftLarge).2 (br rightLarge).2


theorem physicalEightMap (p : Nat → Bool) (safe : Ordinary 8 p) (noPair : Uncovered 8 p)
    (large : 34≤edgeCount 8 p) :
    ∃ (ix : Nat) (rho tar : List Nat), eightParents[ix]?=some tar ∧
      matchesFamily 8 (selectedEdges 8 p) tar rho=true ∧ validateTransport 8 rho=true ∧ NamedEight ix rho := by
  have coreSafe := physicalCoreSafe p safe
  have high := physicalCount p noPair
  obtain ⟨ix,rho,tar,listed,verified,geometry,named⟩ :=
    qualifiedRoot (omitBits 1 p) (omitBits 2 p) (coreBits p) (sixBound _ coreSafe)
      (by rw [←high]; exact large) (legal1 p safe) (legal2 p safe) coreSafe
  have iso := checkedIsomorphism verified
  have order := physicalOrder p noPair
  have sized : (fromPhysical p).length = tar.length := by
    simp [matchesFamily, and_assoc] at verified
    exact verified.2.2.1
  refine ⟨ix,rho,tar,listed,isoCertificate ?_ (order.length_eq.symm.trans sized),geometry,named⟩
  refine ⟨iso.1,?_,?_⟩
  · intro t ht
    exact iso.2.1 t (order.mem_iff.mpr ht)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := iso.2.2 t ht
    exact ⟨s,order.mem_iff.mp hs,rfl⟩

#print axioms matchingWithMap
#print axioms qualifiedRoot
#print axioms physicalEightMap
end FleetHelpers.PhysicalEightMap
