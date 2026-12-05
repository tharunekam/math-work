import Prefix
import Polar
import Scalar

namespace MO121687Supplement

/-- Along every later coordinate axis the polynomial takes a positive value
at the corresponding unit vector, whereas it vanishes at the origin. -/
theorem separates_other {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : j.val ≠ 0) :
    ∃ s t : Fin n → ℝ, (∀ i, i ≠ j → s i = t i) ∧
      form (prefixSums s) ≠ form (prefixSums t) := by
  classical
  let S := Finset.Ici j
  have hcard : S.card = n - j.val := Fin.card_Ici j
  have hjlt := j.isLt
  have hlt : S.card < n := by rw [hcard]; omega
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by rw [hcard]; omega)
  have hbin := form_binary hn S hlt (prefixSums (pulse j)) (fun i => by simp [S])
  have hzero : form (prefixSums (0 : Fin n → ℝ)) = 0 := by
    have h := form_binary hn (∅ : Finset (Fin n)) (by simpa using (show 0 < n by omega))
      (prefixSums (0 : Fin n → ℝ)) (fun i => by simp [prefixSums])
    simpa [show 1 ≠ n by omega, show 2 * n - 2 ≠ 0 by omega] using h
  refine ⟨pulse j, 0, ?_, ?_⟩
  · intro i hi
    simp [pulse, Ne.symm hi]
  · rw [hbin, hzero]
    apply ne_of_gt
    by_cases h : S.card + 1 = n
    · rw [if_pos h]
      have hc : (S.card : ℝ) = (n : ℝ) - 1 := by
        have hc' : (S.card : ℝ) + 1 = n := by exact_mod_cast h
        linarith
      rw [hc]
      exact lt_trans (by positivity) (scalar_gap n hn)
    · rw [if_neg h, sub_zero]
      positivity

end MO121687Supplement
