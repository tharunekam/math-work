import W51DenseTrigger
import W51Word13Physical

namespace W51.DenseReset

open W51.DenseGate W51.Word13

private def frame (s : Nat → Int → Bool) (N t : Nat) : Nat :=
  encode (s (N+t) 1) (s (N+t) 2) (s (N+t) 3) (s (N+t) 4) (s (N+t) 5) (s (N+t) 6)

private theorem legal_rows (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t)) (t : Nat) :
    ∃ w z, phase (t+1)=nextPhase (phase t) w ∧
      frame s N (t+1)=step (centerBit (phase t)) z (frame s N t) := by
  obtain ⟨w,h⟩ := route t
  refine ⟨w,s (N+t) 7,h,?_⟩
  unfold frame
  rw [show N+(t+1)=N+t+1 by omega,update (N+t) 1,update (N+t) 2,update (N+t) 3,
    update (N+t) 4,update (N+t) 5,update (N+t) 6,←center t]
  exact encode_step _ _ _ _ _ _ _ _

private theorem observed (s : Nat → Int → Bool) (N : Nat) (phase : Nat → Nat)
    (center : ∀ t, s (N+t) 0=centerBit (phase t)) (t : Nat) :
    gate (phase t) (frame s N t)=(s (N+t) 0 || s (N+t) 1) := by
  unfold gate frame
  rw [first_bit,center t]

/-- For each of the 57 permanent starting rows, one eastern observation
at the start of a block determines every future physical gate. -/
theorem physical_reset (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (bound : ∀ t, phase t<15) (begins : phase 0=0)
    (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t))
    (reset : blockMark (encode (s N 1) (s N 2) (s N 3) (s N 4) (s N 5) (s N 6))=0) :
    ∀ t, (s (N+t) 0 || s (N+t) 1)=prediction false (phase t) := by
  have fits (t : Nat) : frame s N t<64 := encode_bound _ _ _ _ _ _
  have zero : mark false (phase 0) (frame s N 0)=0 := by
    rw [begins]
    apply (characterization false 0 (frame s N 0) (by decide) (fits 0)).1.mpr
    exact (block_profile (frame s N 0) (fits 0)).1.mp reset
  intro t
  exact (observed s N phase center t).symm.trans
    (permanent false phase (frame s N) bound fits (legal_rows s update N phase route center) zero t)

/-- Eight consecutive black observations at the center determine the
physical gate from tick A+9 onward for an arbitrary dense clock. -/
theorem physical_trigger (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (bound : ∀ t, phase t<15)
    (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t))
    (A : Nat) (black : ∀ j, j<8 → s (N+(A+j)) 0=true) :
    ∀ t, (s (N+(A+9+t)) 0 || s (N+(A+9+t)) 1)=prediction false (phase (A+9+t)) := by
  have h (j : Nat) (hj : j<8) : centerBit (phase (A+j))=true := (center (A+j)).symm.trans (black j hj)
  intro t
  exact (observed s N phase center (A+9+t)).symm.trans
    (W51.DenseTrigger.eight_black phase (frame s N) bound (fun _ => encode_bound _ _ _ _ _ _)
      (legal_rows s update N phase route center) A h t)

#print axioms physical_reset
#print axioms physical_trigger
end W51.DenseReset
