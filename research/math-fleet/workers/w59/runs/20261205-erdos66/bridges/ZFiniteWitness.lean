import XPackedSquare
import Numerical4096
import DyadicEnvelope

/-! Interpret the digits of the independently checked square as the registered row counts. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.ArchivedWitness

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem square_exact : packedSupport support (2 ^ 9) ^ 2 = packedSquare := by
  decide +kernel

private theorem room : support.card < 2 ^ 9 := by decide +kernel

/-- The registered ordered representation function satisfies the integer envelope
for every row from 64 through 4095. -/
theorem valid (n : ℕ) (hl : 64 ≤ n) (hu : n < 4096) :
    dyadicRow n (sumRep (support : Set ℕ) n) := by
  have hr : packedRow n = sumRep (support : Set ℕ) n := by
    have h := packed_square_bits support 9 n room
    rw [square_exact] at h
    exact h
  let j : Fin 4032 := ⟨n-64, by omega⟩
  have hj : j.val + 64 = n := by dsimp [j]; omega
  have hrow := counts_checked j
  rw [hj] at hrow
  rw [← hr]
  simpa only [numericalRow, dyadicRow, Nat.log2_eq_log_two] using hrow

end Erdos66Certificates.ArchivedWitness

#print axioms Erdos66Certificates.ArchivedWitness.valid
