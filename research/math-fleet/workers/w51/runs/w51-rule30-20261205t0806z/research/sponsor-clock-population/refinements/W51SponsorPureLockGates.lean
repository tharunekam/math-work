import Ruliology.CellularAutomata.Rule30SidewaysLocks
import Ruliology.CellularAutomata.Rule30EtherFamilies

/-! Three of the sponsor's lock words already match their periodic tails at
time zero. This extends the tail theorems in Rule30SidewaysLocks by checking
their finite prehistories and identifies the entire western reconstructions
for the two period-seven prefix families. -/
namespace W51.SponsorPureLockGates

open Ruliology.CellularAutomata
open Rule30EtherFamilies (drv_prefix_agree)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u Psi FR1 GR u_rowOfNat_eq)
open Rule30ZeroBoundary.IntegerForm (iter rowOfNat)
open Rule30SidewaysLocks (word5 word7 word7b u_lock5_family u_lock7_family u_lock7b_family)

def five (s : Nat) : Bool := s%5==2
def seven (s : Nat) : Bool := s%7==3 || s%7==5

private theorem earlier (R : Nat → Bool) (z W s : Nat) (room : 2*s+2≤W)
    (prefixBits : ∀ i, i<W → R (i+1)=z.testBit i) :
    u R s=(FR1 (iter GR s z)).testBit 0 := by
  rw [←u_rowOfNat_eq]
  apply drv_prefix_agree altCol R (rowOfNat z) W
  · intro p pos bound
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    exact prefixBits i (by omega)
  · omega

private theorem five_family_prefix : ∀ s : Fin 7, (FR1 (iter GR s.val 28998)).testBit 0=five s.val := by decide +kernel

private theorem five_family_residues : ∀ r : Fin 5,
    word5.getD ((0+r.val)%5) false=five (7+r.val) := by decide +kernel

theorem five_family (R : Nat → Bool) (prefixBits : ∀ i, i<49 → R (i+1)=(28998 : Nat).testBit i)
    (s : Nat) : u R s=five s := by
  by_cases before : s<7
  · exact (earlier R 28998 49 s (by omega) prefixBits).trans (five_family_prefix ⟨s,before⟩)
  · obtain ⟨n,rfl⟩ : ∃ n, s=7+n := ⟨s-7,by omega⟩
    have known := (u_lock5_family prefixBits n).1
    have residues := five_family_residues ⟨n%5,Nat.mod_lt _ (by decide)⟩
    change word5.getD ((0+n%5)%5) false=five (7+n%5) at residues
    rw [Nat.zero_add,Nat.mod_mod] at residues
    have phase : five (7+n%5)=five (7+n) := by
      unfold five
      rw [Nat.add_mod_mod]
    exact known.trans (residues.trans phase)

private theorem seven_family_prefix : ∀ s : Fin 13, (FR1 (iter GR s.val 1891)).testBit 0=seven s.val := by decide +kernel

private theorem seven_family_residues : ∀ r : Fin 7,
    word7.getD ((4+r.val)%7) false=seven (13+r.val) := by decide +kernel

theorem seven_family (R : Nat → Bool) (prefixBits : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i)
    (s : Nat) : u R s=seven s := by
  by_cases before : s<13
  · exact (earlier R 1891 57 s (by omega) prefixBits).trans (seven_family_prefix ⟨s,before⟩)
  · obtain ⟨n,rfl⟩ : ∃ n, s=13+n := ⟨s-13,by omega⟩
    have known := (u_lock7_family prefixBits n).1
    have residues := seven_family_residues ⟨n%7,Nat.mod_lt _ (by decide)⟩
    change word7.getD ((4+n%7)%7) false=seven (13+n%7) at residues
    rw [Nat.add_mod_mod 4 n 7] at residues
    have phase : seven (13+n%7)=seven (13+n) := by
      unfold seven
      rw [Nat.add_mod_mod]
    exact known.trans (residues.trans phase)

private theorem seven_b_family_prefix : ∀ s : Fin 14, (FR1 (iter GR s.val 3793493)).testBit 0=seven s.val := by decide +kernel

private theorem seven_b_family_residues : ∀ r : Fin 7,
    word7b.getD ((6+r.val)%7) false=seven (14+r.val) := by decide +kernel

theorem seven_b_family (R : Nat → Bool) (prefixBits : ∀ i, i<74 → R (i+1)=(3793493 : Nat).testBit i)
    (s : Nat) : u R s=seven s := by
  by_cases before : s<14
  · exact (earlier R 3793493 74 s (by omega) prefixBits).trans (seven_b_family_prefix ⟨s,before⟩)
  · obtain ⟨n,rfl⟩ : ∃ n, s=14+n := ⟨s-14,by omega⟩
    have known := (u_lock7b_family prefixBits n).1
    have residues := seven_b_family_residues ⟨n%7,Nat.mod_lt _ (by decide)⟩
    change word7b.getD ((6+n%7)%7) false=seven (14+n%7) at residues
    rw [Nat.add_mod_mod 6 n 7] at residues
    have phase : seven (14+n%7)=seven (14+n) := by
      unfold seven
      rw [Nat.add_mod_mod]
    exact known.trans (residues.trans phase)

theorem identical_west (R S : Nat → Bool)
    (left : ∀ i, i<57 → R (i+1)=(1891 : Nat).testBit i)
    (right : ∀ i, i<74 → S (i+1)=(3793493 : Nat).testBit i) : Psi R=Psi S := by
  have same : u R=u S := funext fun s => (seven_family R left s).trans (seven_b_family S right s).symm
  simp only [Psi,same]

#print axioms five_family
#print axioms seven_family
#print axioms seven_b_family
#print axioms identical_west
end W51.SponsorPureLockGates
