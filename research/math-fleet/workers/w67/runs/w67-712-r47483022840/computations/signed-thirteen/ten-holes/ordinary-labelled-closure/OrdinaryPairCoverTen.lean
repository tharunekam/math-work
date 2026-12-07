prelude
import FleetHelpers.MarkedNineGeometryChecks
import FleetHelpers.SemanticLink

namespace FleetHelpers.OrdinaryPairCoverTen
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
open FleetHelpers.RebuiltNine
open FleetHelpers.MarkedNineGeometryChecks
open FleetHelpers.SemanticLink

theorem allNamedMerges {v : Nat} {r : R} {rho old : List Nat}
    (outside : v∈outside9) (row : r∈eightToNine) (listed : eightParents[r.1]?=some old)
    (named : NamedEight r.1 rho) :
    ∃ target : List Nat, nineParents[r.2.2.1]?=some target ∧
      matchesFamily 9 (rebuild v rho old r.2.1) target (merged v rho r.2.2.2)=true ∧
      validateTransport 9 (merged v rho r.2.2.2)=true := by
  obtain ⟨w,hw,good⟩ := named
  have records : every (testRecord r.1 rho) eightToNine=true := by
    simpa [testWitness,good] using everyMem allChecks hw
  have check := everyMem records row
  cases h : nineParents[r.2.2.1]? with
  | none => simp [testRecord,listed,h] at check
  | some target =>
    have roots : every (fun z => foldCheck z rho old target r) outside9=true := by
      simpa [testRecord,listed,h] using check
    obtain ⟨a,b⟩ : matchesFamily 9 (rebuild v rho old r.2.1) target (merged v rho r.2.2.2)=true ∧
        FleetHelpers.SparseTransport.quick FleetHelpers.SparseTransport.domain9 (merged v rho r.2.2.2)=true := by
      simpa [foldCheck] using everyMem roots outside
    exact ⟨target,rfl,a,FleetHelpers.SparseTransport.sound FleetHelpers.SparseTransport.geometry9 b⟩

theorem permuteSource {n : Nat} {a b g rho : List Nat} (order : a.Perm b)
    (cert : matchesFamily n b g rho=true) : matchesFamily n a g rho=true := by
  have sem := checkedIsomorphism cert
  have len : b.length=g.length := by
    simp [matchesFamily,and_assoc] at cert
    exact cert.2.2.1
  refine isoCertificate ?_ (order.length_eq.trans len)
  refine ⟨sem.1,?_,?_⟩
  · intro t ht
    exact sem.2.1 t (order.mem_iff.mp ht)
  · intro t ht
    obtain ⟨q,hq,z⟩ := sem.2.2 t ht
    exact ⟨q,order.mem_iff.mpr hq,z⟩

theorem physicalNineFamily (p : Nat → Bool) (safe : Ordinary 9 p)
    (missing : Uncovered 9 p) (large : 51≤edgeCount 9 p) :
    ∃ (index : Nat) (rho target : List Nat), index<3 ∧ nineParents[index]?=some target ∧
      matchesFamily 9 (selectedEdges 9 p) target rho=true ∧ validateTransport 9 rho=true := by
  obtain ⟨v,r,rho,old,hv,hr,listed,iso,named,pairs⟩ := actualNineRestriction p safe missing large
  have order := actualReconstruction p hv hr listed iso named pairs
    (Nat.le_antisymm (markedNine safe missing) large)
  obtain ⟨target,record,valid,geom⟩ := allNamedMerges hv hr listed named
  exact ⟨r.2.2.1,_,target,indexFits record,record,permuteSource order valid,geom⟩

theorem uncoveredCap (p : Nat → Bool) (safe : Ordinary 10 p) (missing : Uncovered 10 p) :
    edgeCount 10 p ≤ 72 := by
  by_cases high : 73≤edgeCount 10 p
  · obtain ⟨v,hv,oldSize,_⟩ := oldNineOfTen safe missing high
    have facts := tenExtraction p hv
    obtain ⟨index,rho,target,small,ref,iso,geom⟩ :=
      physicalNineFamily _ (facts.ordinary safe) (facts.pair missing) oldSize.ge
    have cap := markedTen safe missing
    have impossible := actualTen hv small p (by omega) safe missing rho target ref iso geom
    exact False.elim impossible
  · omega

theorem markedPairCovered (p : Nat → Bool) (safe : Ordinary 10 p)
    (high : 73 ≤ edgeCount 10 p) :
    ∃ t∈tripleList 10, onPair t=true ∧ p t=true := by
  by_cases hit : ∃ t∈tripleList 10, onPair t=true ∧ p t=true
  · exact hit
  exfalso
  have unc : Uncovered 10 p := by
    intro t ht pair
    cases h : p t with
    | false => rfl
    | true => exact False.elim (hit ⟨t,ht,pair,h⟩)
  have cap := uncoveredCap p safe unc
  omega

#print axioms allNamedMerges
#print axioms permuteSource
#print axioms physicalNineFamily
#print axioms uncoveredCap
#print axioms markedPairCovered
end FleetHelpers.OrdinaryPairCoverTen
