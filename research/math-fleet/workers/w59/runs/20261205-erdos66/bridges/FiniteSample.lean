import DyadicEnvelope

/-! A finite witness for 65 consecutive rows of the Erdős 66 dyadic envelope. -/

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
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_coe]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checkedLo : ∀ j : Fin 63,
    6 ≤ rowCount (j.val+64) ∧ rowCount (j.val+64) ≤ 18 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem checkedHi : ∀ j : Fin 2,
    8 ≤ rowCount (j.val+127) ∧ rowCount (j.val+127) ≤ 20 := by decide +kernel

/-- The actual registered ordered representation function meets the integer
dyadic envelope on each of the 65 consecutive rows from 64 through 128. -/
theorem valid (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 128) :
    dyadicRow n (sumRep (sample : Set ℕ) n) := by
  rw [rowCount_eq]
  dsimp only [dyadicRow]
  by_cases hs : n < 127
  · have hl : Nat.log 2 (n+1) = 6 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by change 64 ≤ n+1; omega) (by change n+1 < 128; omega)
    have hr : Nat.sqrt (6-1) = 2 := by decide +kernel
    rw [hl, hr]
    let j : Fin 63 := ⟨n-64, by omega⟩
    have hj : j.val + 64 = n := by dsimp [j]; omega
    have hc := checkedLo j
    rw [hj] at hc
    omega
  · have hl : Nat.log 2 (n+1) = 7 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by change 128 ≤ n+1; omega) (by change n+1 < 256; omega)
    have hr : Nat.sqrt (7-1) = 2 := by decide +kernel
    rw [hl, hr]
    let j : Fin 2 := ⟨n-127, by omega⟩
    have hj : j.val + 127 = n := by dsimp [j]; omega
    have hc := checkedHi j
    rw [hj] at hc
    omega

end Erdos66Certificates.FiniteSample

#print axioms Erdos66Certificates.FiniteSample.valid
