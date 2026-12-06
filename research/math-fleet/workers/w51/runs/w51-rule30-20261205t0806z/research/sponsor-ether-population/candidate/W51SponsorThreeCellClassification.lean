import W51SponsorEtherOptimum
import W51SponsorGateRecognition

/-! Both population-three eastern configurations compatible with the initial
ten cells of the phase-one western ether in fact realize the entire ether.
The trap used for the second is the sponsor's ether-and-wall invariant. -/
namespace W51.SponsorThreeCellClassification

open Ruliology.CellularAutomata
open Rule30Ether (ether ether_congr drv drv_isR30 drv_col0 rowOf wallStates trap_invariant)
open Rule30PeriodTwoCoupled (altCol etherLeft etherLeft_eq_Theta altCol_eq_B4)
open Rule30PeriodTwoSideways (u Psi FR1 GR u_rowOfNat_eq)
open Rule30ZeroBoundary (Theta zrow_zero_of_pos)
open Rule30ZeroBoundary.IntegerForm (rowOfNat iter)
open Rule30PeriodTwoWidth13 (wtH wtH_mono wtH_mod wtH_le_total)
open W51.SponsorEtherOptimum (west112 five_gates_of_ten_west)

private def other := rowOfNat 176
private theorem entry_left (p : Nat) (lo : 1≤p) (hi : p≤6) :
    drv altCol other 6 p=ether (3+p) (6+1) := by
  rcases (by omega : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem entry_wall : ((6+1)%4,rowOf (drv altCol other) 6 6 13) ∈ wallStates := by decide +kernel

private theorem trapped (t : Nat) (late : 6≤t) : drv altCol other t 1=ether 4 (t+1) := by
  have inv := trap_invariant (drv_isR30 altCol other) 3 1 6 6 (by decide)
    (fun t _ => by rw [drv_col0]; exact altCol_eq_B4 t) entry_left entry_wall
  have v := (inv (t-6)).1 1 (by decide)
  rw [show 6+(t-6)=t by omega] at v
  exact v

theorem gate176 (s : Nat) : u (rowOfNat 176) s=(s%2==0) := by
  by_cases early : s<3
  · rcases (by omega : s=0 ∨ s=1 ∨ s=2) with rfl|rfl|rfl <;> decide +kernel
  · change drv altCol other (2*s+1) 1=_
    rw [trapped _ (by omega),show 2*s+1+1=2*s+2 by omega]
    have v : ether 4 (2*s+2)=ether 4 (2*(s%2)+2) := ether_congr rfl (by omega)
    rw [v]
    rcases Nat.mod_two_eq_zero_or_one s with h|h <;> rw [h] <;> decide

theorem west176 (j : Nat) (pos : 1≤j) : Psi (rowOfNat 176) j=etherLeft 1 j := by
  have sig : u (rowOfNat 176)=u (rowOfNat 112) := funext fun s =>
    (gate176 s).trans (W51.SponsorEtherOptimum.gate112 s).symm
  simpa only [Psi,sig] using west112 j pos

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ z : Fin 1024, wtH 10 z.val≤3 →
    (∀ s : Fin 5, W51.SponsorGateRecognition.gate z.val s.val=(s.val%2==0)) →
    wtH 10 z.val=3 ∧ z.val∈[112,176] := by decide +kernel

theorem classify (z : Nat) (budget : wtH z z≤3) :
    (∀ j, 1≤j → j≤10 → Psi (rowOfNat z) j=etherLeft 1 j) ↔ z=112 ∨ z=176 := by
  constructor
  · intro west
    have choices := W51.SponsorGateRecognition.recognize 10 5 3 (by decide)
      (fun s => s%2==0) [112,176] table z budget (five_gates_of_ten_west _ west)
    simpa using choices
  · rintro (rfl|rfl) j one _
    · exact west112 _ one
    · exact west176 _ one

theorem full_iff (z : Nat) (budget : wtH z z≤3) :
    (∀ j, 1≤j → Psi (rowOfNat z) j=etherLeft 1 j) ↔ z=112 ∨ z=176 :=
  ⟨fun all => (classify z budget).mp (fun j pos _ => all j pos),by
    rintro (rfl|rfl)
    · exact west112
    · exact west176⟩

theorem gate_classification (z : Nat) (budget : wtH z z≤3) :
    (∀ s : Fin 5, u (rowOfNat z) s.val=(s.val%2==0)) ↔ z=112 ∨ z=176 := by
  constructor
  · intro finite
    apply (classify z budget).mp
    intro j one le
    have left := Rule30ZeroBoundary.Theta_dep (fun s => !u (rowOfNat z) s)
      (fun s => !u (rowOfNat 112) s) j (fun s inside => by
        rw [finite ⟨s,by omega⟩,W51.SponsorEtherOptimum.gate112])
    exact left.trans (west112 j one)
  · rintro (rfl|rfl) s
    · exact W51.SponsorEtherOptimum.gate112 s.val
    · exact gate176 s.val

theorem lock_after_five (z : Nat) (budget : wtH z z≤3)
    (finite : ∀ s : Fin 5, u (rowOfNat z) s.val=(s.val%2==0)) :
    (∀ s, u (rowOfNat z) s=(s%2==0)) ∧ ¬Rule30ZeroBoundary.FinSupp (Psi (rowOfNat z)) := by
  have whole : ∀ s, u (rowOfNat z) s=(s%2==0) := by
    rcases (gate_classification z budget).mp finite with rfl|rfl
    · exact W51.SponsorEtherOptimum.gate112
    · exact gate176
  refine ⟨whole,Rule30PeriodTwoSideways.not_finSupp_Psi_of_eventuallyPeriodic _ ?_⟩
  exact ⟨0,2,by decide,fun t _ => by rw [whole,whole,show (t+2)%2=t%2 by omega]⟩

#print axioms gate_classification
#print axioms lock_after_five
#print axioms gate176
#print axioms west176
#print axioms classify
#print axioms full_iff
end W51.SponsorThreeCellClassification
