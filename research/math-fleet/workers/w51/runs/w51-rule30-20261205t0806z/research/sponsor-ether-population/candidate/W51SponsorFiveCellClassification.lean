import W51SponsorThreeCellClassification

/-! Opposite phase of the same physical period-two gate. Four gate samples
classify all finite eastern rows of at most five black cells. The transitions
31 → 112 and 47 → 176 occur after the same two ticks. -/
namespace W51.SponsorFiveCellClassification

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u R2 GR u_R2 R2_rowOfNat drv_congr)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30PeriodTwoWidth13 (wtH)

theorem gate31 (s : Nat) : u (rowOfNat 31) s=(s%2==1) := by
  have v := (Rule30SidewaysLocks.u_112_and_31 s).2
  change u (rowOfNat 31) s=decide (s%2=1) at v
  rcases Nat.mod_two_eq_zero_or_one s with e|e <;> rw [e] at v ⊢ <;> exact v

theorem gate47 (s : Nat) : u (rowOfNat 47) s=(s%2==1) := by
  cases s with
  | zero => decide +kernel
  | succ s =>
    rw [←u_R2]
    have same (p : Nat) (one : 1≤p) : R2 (rowOfNat 47) p=rowOfNat 176 p :=
      (R2_rowOfNat 47 p one).trans (congrArg (fun z => rowOfNat z p) (show GR 47=176 by decide))
    have gate : u (R2 (rowOfNat 47)) s=u (rowOfNat 176) s := drv_congr same _ _
    rw [gate,W51.SponsorThreeCellClassification.gate176]
    rcases Nat.mod_two_eq_zero_or_one s with e|e
    · rw [e,show (s+1)%2=1 by omega]; rfl
    · rw [e,show (s+1)%2=0 by omega]; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ z : Fin 256, wtH 8 z.val≤5 →
    (∀ s : Fin 4, W51.SponsorGateRecognition.gate z.val s.val=(s.val%2==1)) →
    wtH 8 z.val=5 ∧ z.val∈[31,47] := by decide +kernel

theorem gate_classification (z : Nat) (budget : wtH z z≤5) :
    (∀ s : Fin 4, u (rowOfNat z) s.val=(s.val%2==1)) ↔ z=31 ∨ z=47 := by
  constructor
  · intro start
    have choices := W51.SponsorGateRecognition.recognize 8 4 5 (by decide)
      (fun s => s%2==1) [31,47] table z budget start
    simpa using choices
  · rintro (rfl|rfl) s
    · exact gate31 s.val
    · exact gate47 s.val

theorem lock_after_four (z : Nat) (budget : wtH z z≤5)
    (finite : ∀ s : Fin 4, u (rowOfNat z) s.val=(s.val%2==1)) :
    (∀ s, u (rowOfNat z) s=(s%2==1)) ∧ ¬Rule30ZeroBoundary.FinSupp (Rule30PeriodTwoSideways.Psi (rowOfNat z)) := by
  have whole : ∀ s, u (rowOfNat z) s=(s%2==1) := by
    rcases (gate_classification z budget).mp finite with rfl|rfl
    · exact gate31
    · exact gate47
  refine ⟨whole,Rule30PeriodTwoSideways.not_finSupp_Psi_of_eventuallyPeriodic _ ?_⟩
  exact ⟨0,2,by decide,fun t _ => by rw [whole,whole,show (t+2)%2=t%2 by omega]⟩

#print axioms gate31
#print axioms gate47
#print axioms gate_classification
#print axioms lock_after_four
end W51.SponsorFiveCellClassification
