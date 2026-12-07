prelude
import FleetHelpers.ActualEightLink
import FleetHelpers.SparseTransport

namespace FleetHelpers.RebuiltNine
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedAncestor
open FleetHelpers.MarkedRelabelling
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.MarkedLinkTransport
open FleetHelpers.FamilyIsomorphism
open FleetHelpers.ActualTenRestriction
open FleetHelpers.PhysicalEightMap
open FleetHelpers.ActualEightLink
open FleetHelpers.MarkedFamilyBounds

def pairList (n : Nat) := FleetHelpers.MarkedCore.masks n 2
def tripleList (n : Nat) := FleetHelpers.MarkedCore.masks n 3

def pulledOld (v : Nat) (rho : List Nat) (t : Nat) : Nat :=
  liftMask v (moved (inverse rho) t)
def pulledLink (v : Nat) (rho : List Nat) (p : Nat) : Nat :=
  withRoot v (moved (inverse rho) p)
def rebuild (v : Nat) (rho old link : List Nat) : List Nat :=
  old.map (pulledOld v rho) ++ link.map (pulledLink v rho)
def merged (v : Nat) (rho sigma : List Nat) : List Nat :=
  (List.range 9).map (fun j =>
    let k := if j=v then 8 else rho[if j<v then j else j-1]?.getD 8
    sigma[k]?.getD 9)

def checkBack (rho : List Nat) : Bool :=
  every (fun t => moved (inverse rho) (moved rho t)==t) (tripleList 8) &&
  every (fun p => (pairList 8).contains (moved rho p) &&
    (moved (inverse rho) (moved rho p)==p)) (pairList 8)

def readyEight (w : Witness) : Bool :=
  match fullMap w with
  | none => false
  | some (_,rho) => checkBack rho

def foldCheck (v : Nat) (rho old next : List Nat) (r : R) : Bool :=
  let sigma := merged v rho r.2.2.2
  matchesFamily 9 (rebuild v rho old r.2.1) next sigma && FleetHelpers.SparseTransport.quick FleetHelpers.SparseTransport.domain9 sigma

def testRecord (ix : Nat) (rho : List Nat) (r : R) : Bool :=
  if ix != r.1 then true else
    match eightParents[ix]?, nineParents[r.2.2.1]? with
    | some old,some next => every (fun v => foldCheck v rho old next r) outside9
    | _,_ => false

def testWitness (w : Witness) : Bool :=
  match fullMap w with
  | none => false
  | some (ix,rho) => every (testRecord ix rho) eightToNine

set_option maxRecDepth 80000
set_option maxHeartbeats 1000000000

theorem allBack : every readyEight sixWitnesses=true := by decide +kernel
theorem sizes17 : every (fun r : R => r.2.1.length==17) eightToNine=true := by decide +kernel

theorem backOfNamed {ix : Nat} {rho : List Nat} (h : NamedEight ix rho) : checkBack rho=true := by
  obtain ⟨w,hw,concrete⟩ := h
  simpa [readyEight,concrete] using everyMem allBack hw

theorem fromGeometry {v t : Nat} (outside : v∈outside9) (member : t∈tripleList 9) :
    (∃ s∈tripleList 8, liftMask v s=t) ∨ (∃ q∈pairList 8, withRoot v q=t) := by
  have h := everyMem allNine outside
  simp only [geometryCheck,Bool.and_eq_true,and_assoc,beq_iff_eq] at h
  obtain ⟨kept,added,_⟩ := h
  cases state : missingRoot v t with
  | true =>
    left
    have found : t∈(tripleList 9).filter (missingRoot v) := List.mem_filter.mpr ⟨member,state⟩
    change t∈(FleetHelpers.MarkedCore.masks 9 3).filter (missingRoot v) at found
    rw [kept] at found
    exact List.mem_map.mp found
  | false =>
    right
    have found : t∈(tripleList 9).filter (fun m => !missingRoot v m) := by
      apply List.mem_filter.mpr
      exact ⟨member,by simp [state]⟩
    change t∈(FleetHelpers.MarkedCore.masks 9 3).filter (fun m => !missingRoot v m) at found
    rw [added] at found
    exact List.mem_map.mp found

theorem filterUnique {α : Type} (xs : List α) (p : α → Bool) (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have shape := List.nodup_cons.mp h
    have tail := ih shape.2
    cases z : p x with
    | false => simpa [z] using tail
    | true =>
      simp only [List.filter_cons, z, if_pos rfl]
      apply List.nodup_cons.mpr
      exact ⟨fun hin => shape.1 (List.mem_of_mem_filter hin),tail⟩

theorem actualReconstruction (p : Nat → Bool) {v : Nat} {r : R} {rho old : List Nat}
    (outside : v∈outside9) (row : r∈eightToNine) (member : eightParents[r.1]?=some old)
    (iso : matchesFamily 8 (selectedEdges 8 (restricted v p)) old rho=true)
    (named : NamedEight r.1 rho)
    (newPairs : (pairList 8).filter (carried rho (newLink v p))=r.2.1)
    (size : edgeCount 9 p=51) :
    (selectedEdges 9 p).Perm (rebuild v rho old r.2.1) := by
  have hGeom := backOfNamed named
  have combined : every (fun t => moved (inverse rho) (moved rho t)==t) (tripleList 8)=true ∧
      every (fun q => (pairList 8).contains (moved rho q) &&
        (moved (inverse rho) (moved rho q)==q)) (pairList 8)=true := by
    simpa [checkBack] using hGeom
  have namedIso := checkedIsomorphism iso
  apply permOfNodupCover
  · exact filterUnique (tripleList 9) p (by decide)
  · intro t ht
    have input : t∈tripleList 9 ∧ p t=true := List.mem_filter.mp ht
    apply List.mem_append.mpr
    rcases fromGeometry outside input.1 with ⟨s,hs,rfl⟩ | ⟨q,hq,rfl⟩
    · left
      have child : s∈selectedEdges 8 (restricted v p) := List.mem_filter.mpr ⟨hs,input.2⟩
      have back : moved (inverse rho) (moved rho s)=s := by simpa using everyMem combined.1 hs
      exact List.mem_map.mpr ⟨moved rho s,namedIso.2.1 s child,by simp [pulledOld,back]⟩
    · right
      have two : moved rho q∈pairList 8 ∧ moved (inverse rho) (moved rho q)=q := by
        simpa using everyMem combined.2 hq
      have positive : carried rho (newLink v p) (moved rho q)=true := by
        simpa [carried,two.2,newLink] using input.2
      have included : moved rho q∈r.2.1 := by
        rw [←newPairs]
        exact List.mem_filter.mpr ⟨two.1,positive⟩
      exact List.mem_map.mpr ⟨moved rho q,included,by simp [pulledLink,two.2]⟩
  · have countOld : old.length=34 := by simpa using everyMem sizes (List.mem_of_getElem? member)
    have countNew : r.2.1.length=17 := by simpa using everyMem sizes17 row
    rw [←edgeCountSelected, size]
    simp [rebuild,countOld,countNew]

#print axioms allBack
#print axioms fromGeometry
#print axioms actualReconstruction
end FleetHelpers.RebuiltNine
