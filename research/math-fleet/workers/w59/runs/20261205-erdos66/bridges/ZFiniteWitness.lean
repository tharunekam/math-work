import WitnessRows
import Numerical4096
import DyadicEnvelope

/-! Interpret the exact numerical certificate as the registered ordered-pair count. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.ArchivedWitness

/-- The registered ordered-pair representation function lies in the search band
on every row from 64 up to the exclusive endpoint 4096. -/
theorem valid (n : ℕ) (hl : 64 ≤ n) (hu : n < 4096) :
    dyadicRow n (sumRep (support : Set ℕ) n) := by
  have hmask (i : ℕ) (hi : i ≤ n) : i ∈ support ↔ bits.testBit i = true :=
    bitmap_exact ⟨i, lt_of_le_of_lt hi hu⟩
  rw [sumRep_finset_row_mask support n bits hmask]
  let j : Fin 4032 := ⟨n-64, by omega⟩
  have hj : j.val + 64 = n := by dsimp [j]; omega
  have hrow := counts_checked j
  rw [hj] at hrow
  simpa only [numericalRow, dyadicRow, Nat.log2_eq_log_two, row] using hrow

end Erdos66Certificates.ArchivedWitness

#print axioms Erdos66Certificates.ArchivedWitness.valid
