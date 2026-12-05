import W51DenseReset
import W51Word13Physical

namespace W51.DenseReset

open W51.DenseGate W51.Word13

/-- For each of the 57 permanent starting rows, a single observation at the
start of a block determines the effective gate forever on the physical
lattice. Future block choices and cells further east are unrestricted. -/
theorem physical_reset (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (bound : ∀ t, phase t<15) (begins : phase 0=0)
    (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t))
    (reset : blockMark (encode (s N 1) (s N 2) (s N 3) (s N 4) (s N 5) (s N 6))=0) :
    ∀ t, (s (N+t) 0 || s (N+t) 1)=prediction false (phase t) := by
  let row (t : Nat) := encode (s (N+t) 1) (s (N+t) 2) (s (N+t) 3)
    (s (N+t) 4) (s (N+t) 5) (s (N+t) 6)
  have fits (t : Nat) : row t<64 := encode_bound _ _ _ _ _ _
  have actual (t : Nat) : ∃ w z, phase (t+1)=nextPhase (phase t) w ∧
      row (t+1)=step (centerBit (phase t)) z (row t) := by
    obtain ⟨w,h⟩ := route t
    refine ⟨w,s (N+t) 7,h,?_⟩
    unfold row
    rw [show N+(t+1)=N+t+1 by omega,update (N+t) 1,update (N+t) 2,update (N+t) 3,
      update (N+t) 4,update (N+t) 5,update (N+t) 6,←center t]
    exact encode_step _ _ _ _ _ _ _ _
  have zero : mark false (phase 0) (row 0)=0 := by
    rw [begins]
    apply (characterization false 0 (row 0) (by decide) (fits 0)).1.mpr
    exact (block_profile (row 0) (fits 0)).1.mp reset
  intro t
  have h := permanent false phase row bound fits actual zero t
  unfold gate row at h
  rwa [first_bit,←center t] at h

#print axioms physical_reset
end W51.DenseReset
