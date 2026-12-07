import W51SponsorEtherCost
import Ruliology.CellularAutomata.Rule30EtherFamilies
import Ruliology.CellularAutomata.Rule30SidewaysLocks

/-! The sponsor's exact gate law for the known three-black-cell seed 112
forces the phase-one ether on the west. Its first ten western cells already
require at least three eastern black cells within ten. The zero-preperiod
112 law is Rule30SidewaysLocks.u_112_and_31 in the Prize Kit. -/
namespace W51.SponsorEtherOptimum

open Ruliology.CellularAutomata
open Rule30Ether (drv)
open Rule30EtherFamilies (R31 ofCells cells31 u_R31 drv_prefix_agree)
open Rule30PeriodTwoCoupled (altCol etherLeft ether_free_bits etherLeft_eq_Theta)
open Rule30PeriodTwoSideways (u Psi R2 GR FR1 u_R2 R2_rowOfNat u_rowOfNat_eq)
open Rule30ZeroBoundary (Theta zrow zrow_light_cone zrow_zero_of_pos)
open Rule30ZeroBoundary.IntegerForm (rowOfNat iter)
open Rule30PeriodTwoWidth13 (enc enc_lt testBit_enc wtH)
open W51.SponsorEtherCost (pop)
open W51.SponsorSidewaysMass (pairedMass)
open W51.SponsorMinimumMass (minimum)

theorem gate112 (s : Nat) : u (rowOfNat 112) s=(s%2==0) := by
  have h := (Rule30SidewaysLocks.u_112_and_31 s).1
  change u (rowOfNat 112) s=decide (s%2=0) at h
  rcases Nat.mod_two_eq_zero_or_one s with e|e <;> rw [e] at h ⊢ <;> exact h

theorem west112 (j : Nat) (pos : 1≤j) : Psi (rowOfNat 112) j=etherLeft 1 j := by
  have equal : (fun s => !u (rowOfNat 112) s)=(fun s : Nat => s%2==1) := by
    funext s
    rw [gate112]
    rcases Nat.mod_two_eq_zero_or_one s with e|e <;> rw [e] <;> rfl
  change Theta _ j=_
  rw [equal,←etherLeft_eq_Theta]
  exact zrow_zero_of_pos _ pos

theorem right_pop (y h : Nat) : pop (rowOfNat y) h=wtH h y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change pop _ h+(y.testBit h).toNat=wtH h y+(if y.testBit h=true then 1 else 0)
    rw [ih]
    cases y.testBit h <;> rfl

theorem three_suffice (h : Nat) : pairedMass (rowOfNat 112) h =
    3*(h/7)+min (h%7) 2+wtH h 112 := by
  have total : pairedMass (rowOfNat 112) h=pop (etherLeft 1) h+pop (rowOfNat 112) h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [W51.SponsorMinimumMass.increment,ih,west112 _ (by omega),pop,pop]
      omega
  rw [total,W51.SponsorEtherCost.west_count,right_pop]

theorem improved_upper (h : Nat) : minimum h≤3*(h/7)+min (h%7) 2+3 := by
  have bound := W51.SponsorMinimumMass.optimal h (rowOfNat 112)
  have half := Rule30PeriodTwoWidth13.wtH_mono 112 (show h≤2*h by omega)
  have whole := Rule30PeriodTwoWidth13.wtH_le_total 112 h
  have cost : wtH h 112≤3 := Nat.le_trans half (Nat.le_trans whole (by decide))
  rw [three_suffice] at bound
  omega

private def gate (z s : Nat) := (FR1 (iter GR s z)).testBit 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem ten_table : ∀ z : Fin 1024,
    (∀ s : Fin 5, gate z.val s.val=(s.val%2==0)) → 3≤wtH 10 z.val := by decide +kernel

theorem five_gates_force_three (R : Nat → Bool)
    (gates : ∀ s : Fin 5, u R s.val=(s.val%2==0)) :
    3≤wtH 10 (enc (fun i => R (i+1)) 10) := by
  let z := enc (fun i => R (i+1)) 10
  have initialPrefix (p : Nat) (one : 1≤p) (le : p≤10) : rowOfNat z p=R p := by
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    change z.testBit i=R (i+1)
    simp [z,testBit_enc,show i<10 by omega]
  apply ten_table ⟨z,enc_lt _ _⟩
  intro s
  change (FR1 (iter GR s.val z)).testBit 0=_
  rw [←u_rowOfNat_eq]
  exact (drv_prefix_agree altCol _ _ 10 initialPrefix _ _ (by have := s.isLt; omega)).trans (gates s)

theorem five_gates_of_ten_west (R : Nat → Bool)
    (west : ∀ j, 1≤j → j≤10 → Psi R j=etherLeft 1 j) :
    ∀ s : Fin 5, u R s.val=(s.val%2==0) := by
  intro s
  have q := zrow_light_cone (L:=Psi R) (L':=etherLeft 1) (2*s.val+1) 1
    (fun j pos hi => west j pos (by have := s.isLt; omega))
  rw [Rule30PeriodTwoSideways.Psi_free,ether_free_bits] at q
  change (!u R s.val)=(s.val%2==1) at q
  by_cases e : s.val%2=0
  · have o : s.val%2≠1 := by omega
    simpa [e,o] using q
  · have o : s.val%2=1 := by omega
    simpa [e,o] using q

theorem ten_west_force_three (R : Nat → Bool)
    (west : ∀ j, 1≤j → j≤10 → Psi R j=etherLeft 1 j) :
    3≤wtH 10 (enc (fun i => R (i+1)) 10) :=
  five_gates_force_three R (five_gates_of_ten_west R west)

#print axioms five_gates_of_ten_west
#print axioms gate112
#print axioms west112
#print axioms right_pop
#print axioms three_suffice
#print axioms improved_upper
#print axioms five_gates_force_three
#print axioms ten_west_force_three
end W51.SponsorEtherOptimum
