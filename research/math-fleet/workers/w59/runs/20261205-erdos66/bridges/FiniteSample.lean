import DyadicEnvelope

/-! A kernel-checked finite witness for 65 consecutive ordered-sum rows. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.FiniteSample

/-- Coordinates through 128 from the horizon-512 search certificate. -/
def sample : Finset ℕ :=
  ([0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 15, 20, 21, 23, 24, 25, 26,
    35, 40, 41, 42, 43, 50, 51, 56, 59, 60, 67, 69, 78, 83, 86, 94,
    96, 99, 101, 102, 107, 110, 128] : List ℕ).toFinset

/-- Uses decidable membership in the displayed finite set. -/
def rowCount (n : ℕ) : ℕ :=
  ((Finset.HasAntidiagonal.antidiagonal n).filter
    fun p => p.1 ∈ sample ∧ p.2 ∈ sample).card

private theorem rowCount_eq (n : ℕ) : sumRep (sample : Set ℕ) n = rowCount n := by
  classical
  rw [sumRep_def, rowCount]
  all_goals exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ j : Fin 65,
    let n := j.val + 64
    let k := Nat.log 2 (n+1)
    let radius := 2 * (Nat.sqrt (k-1) + 1)
    2*k ≤ rowCount n + radius ∧ rowCount n ≤ 2*k + radius := by decide

/-- The actual registered ordered representation function meets the integer
dyadic envelope on each of the 65 consecutive rows from 64 through 128. -/
theorem valid (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 128) :
    dyadicRow n (sumRep (sample : Set ℕ) n) := by
  let j : Fin 65 := ⟨n-64, by omega⟩
  have hj : j.val + 64 = n := by dsimp [j]; omega
  have hc := checked j
  change dyadicRow (j.val + 64) (rowCount (j.val + 64)) at hc
  rw [hj] at hc
  rw [rowCount_eq]
  exact hc

end Erdos66Certificates.FiniteSample

#print axioms Erdos66Certificates.FiniteSample.valid
