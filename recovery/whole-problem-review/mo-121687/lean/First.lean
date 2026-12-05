import Prefix
import Polar
import Scalar

namespace MO121687Supplement

/-- Shifting every cumulative sum by one distinguishes two inputs that differ
only in the first coordinate. -/
theorem separates_first {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.val = 0) :
    ∃ s t : Fin n → ℝ, (∀ i, i ≠ j → s i = t i) ∧
      form (prefixSums s) ≠ form (prefixSums t) := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  have htop (i : Fin n) : last ≤ i ↔ i = last := by
    constructor
    · intro hi
      apply Fin.ext
      have hlo : n - 1 ≤ i.val := hi
      have hhi := i.isLt
      change i.val = n - 1
      omega
    · rintro rfl
      exact le_rfl
  have hfirst (i : Fin n) : j ≤ i := by
    change j.val ≤ i.val
    rw [hj]
    exact Nat.zero_le _
  have hsingle : form (prefixSums (pulse last)) =
      (1 / (n : ℝ)) ^ (2 * n - 2) := by
    have h := form_binary hn ({last} : Finset (Fin n))
      (by simpa using (show 1 < n by omega)) (prefixSums (pulse last))
      (fun i => by simp [htop])
    simpa [show 2 ≠ n by omega] using h
  let t := pulse last - pulse j
  have ht (i : Fin n) : (-prefixSums t) i =
      if i ∈ Finset.univ.erase last then 1 else 0 := by
    by_cases hi : i = last <;> simp [t, prefix_sub, htop, hfirst, hi]
  have hcard : (Finset.univ.erase last).card = n - 1 := by simp
  have hmany : form (prefixSums t) =
      (((n : ℝ) - 1) / n) ^ (2 * n - 2) - (1 / 2 : ℝ) ^ n := by
    calc
      form (prefixSums t) = form (-prefixSums t) := (form_neg _).symm
      _ = _ := by
        have h := form_binary hn (Finset.univ.erase last)
          (by rw [hcard]; omega) (-prefixSums t) ht
        have h1 : 1 ≤ n := by omega
        simpa [hcard, show n - 1 + 1 = n by omega, Nat.cast_sub h1] using h
  refine ⟨pulse last, t, ?_, ?_⟩
  · intro i hi
    simp [t, pulse, Ne.symm hi]
  · rw [hsingle, hmany]
    exact ne_of_lt (scalar_gap n hn)

end MO121687Supplement
