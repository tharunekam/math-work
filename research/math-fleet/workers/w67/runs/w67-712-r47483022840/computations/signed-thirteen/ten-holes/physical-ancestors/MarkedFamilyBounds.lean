prelude
import FleetHelpers.PhysicalEightFamily
import FleetHelpers.ActualTenRestriction
import FleetHelpers.SevenPhysicalUpper
namespace FleetHelpers.MarkedFamilyBounds
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.OrdinaryRestriction
open FleetHelpers.PhysicalEight
open FleetHelpers.PhysicalEightFamily
open FleetHelpers.ActualTenRestriction
open FleetHelpers.MarkedRelabelling

theorem sizes : every (fun xs => xs.length == 34) eightParents = true := by decide +kernel

theorem markedEight {p : Nat → Bool} (safe : Ordinary 8 p) (missing : Uncovered 8 p) :
    edgeCount 8 p ≤ 34 := by
  by_cases h : 34 ≤ edgeCount 8 p
  · obtain ⟨ix,rho,tar,member,flag⟩ := canonicalAssembly p safe missing h
    have len : tar.length = 34 := by
      simpa using everyMem sizes (List.mem_of_getElem? member)
    have same : (fromPhysical p).length = tar.length := by
      simp [matchesFamily, and_assoc] at flag
      exact flag.2.2.1
    have order := (physicalOrder p missing).length_eq
    rw [edgeCountSelected]
    omega
  · omega

theorem markedNine {p : Nat → Bool} (safe : Ordinary 9 p) (missing : Uncovered 9 p) : edgeCount 9 p ≤ 51 := by
  apply nineUpper p (deletionCap geometry9 FleetHelpers.SevenPhysicalUpper.eight safe (by decide)) (deletionCap geometry9 FleetHelpers.SevenPhysicalUpper.eight safe (by decide))
  intro v hv
  have facts := nineExtraction p hv
  rw [←facts.oldCount]
  exact markedEight (facts.ordinary safe) (facts.pair missing)

theorem oldEightOfNine {p : Nat → Bool} (safe : Ordinary 9 p) (missing : Uncovered 9 p)
    (mass : 51 ≤ edgeCount 9 p) :
    ∃ v∈outside9, edgeCount 8 (restricted v p)=34 ∧
      sumBy (indicator (newLink v p)) (FleetHelpers.MarkedCore.masks 8 2)=17 := by
  obtain ⟨v,hv,c⟩ := nineParent p mass (deletionCap geometry9 FleetHelpers.SevenPhysicalUpper.eight safe (by decide)) (deletionCap geometry9 FleetHelpers.SevenPhysicalUpper.eight safe (by decide))
  have facts := nineExtraction p hv
  have total := markedNine safe missing
  have old := markedEight (facts.ordinary safe) (facts.pair missing)
  have reindex : edgeCount 8 (restricted v p)=deletion 9 p v := facts.oldCount
  have equation : edgeCount 9 p=edgeCount 8 (restricted v p)+sumBy (indicator (newLink v p)) (FleetHelpers.MarkedCore.masks 8 2) := facts.decomposition
  exact ⟨v,hv,by omega,by omega⟩

theorem markedTen {p : Nat → Bool} (safe : Ordinary 10 p) (missing : Uncovered 10 p) : edgeCount 10 p ≤ 73 := by
  apply tenUpper p (deletionCap geometry10 FleetHelpers.SevenPhysicalUpper.nine safe (by decide)) (deletionCap geometry10 FleetHelpers.SevenPhysicalUpper.nine safe (by decide))
  intro v hv
  have facts := tenExtraction p hv
  rw [←facts.oldCount]
  exact markedNine (facts.ordinary safe) (facts.pair missing)

theorem oldNineOfTen {p : Nat → Bool} (safe : Ordinary 10 p) (missing : Uncovered 10 p)
    (mass : 73 ≤ edgeCount 10 p) :
    ∃ v∈outside10, edgeCount 9 (restricted v p)=51 ∧
      sumBy (indicator (newLink v p)) (FleetHelpers.MarkedCore.masks 9 2)=22 := by
  obtain ⟨v,hv,c⟩ := tenParent p mass (deletionCap geometry10 FleetHelpers.SevenPhysicalUpper.nine safe (by decide)) (deletionCap geometry10 FleetHelpers.SevenPhysicalUpper.nine safe (by decide))
  have facts := tenExtraction p hv
  have total := markedTen safe missing
  have old := markedNine (facts.ordinary safe) (facts.pair missing)
  have reindex : edgeCount 9 (restricted v p)=deletion 10 p v := facts.oldCount
  have equation : edgeCount 10 p=edgeCount 9 (restricted v p)+sumBy (indicator (newLink v p)) (FleetHelpers.MarkedCore.masks 9 2) := facts.decomposition
  exact ⟨v,hv,by omega,by omega⟩

#print axioms markedEight
#print axioms markedNine
#print axioms markedTen
#print axioms oldEightOfNine
#print axioms oldNineOfTen
end FleetHelpers.MarkedFamilyBounds
