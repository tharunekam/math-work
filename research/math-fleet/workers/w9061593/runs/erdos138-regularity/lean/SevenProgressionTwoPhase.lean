import SevenProgressionDictionary

open scoped goldenRatio

namespace A154258.SevenProgression

/-- Range of the observed normalized progression step, for the two-phase integer checker. -/
theorem observed_normalized_step {n : ℕ} {d : ℝ} (lo : φ^n ≤ d) (hi : d < φ^(n+1)) :
    5 ≤ 5*d/φ^n ∧ 5*d/φ^n < 81/10 := by
  have sharp : φ < (81:ℝ)/50 := by
    have root : Real.sqrt 5 < (56:ℝ)/25 := by
      by_contra! bad
      have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 56/25) bad 2
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at sq
      norm_num at sq
    change (1+Real.sqrt 5)/2 < 81/50
    linarith only [root]
  have positive := pow_pos Real.goldenRatio_pos n
  constructor
  · apply (le_div_iff₀ positive).2
    linarith only [lo]
  · apply (div_lt_iff₀ positive).2
    rw [pow_succ] at hi
    have h := mul_lt_mul_of_pos_left sharp positive
    linarith only [h,hi]

/-- Unfiltered two-phase endpoint. The ordinary and squared labels coincide with the actual
original indices whenever present; an absent label contributes zero, with no imposed parity. -/
theorem seven_two_phase_dictionary (s t : Fin 7 → ℕ) (n : ℕ) (x d : ℝ)
    (large : 35 ≤ n) (lo : φ^n ≤ d) (hi : d < φ^(n+1))
    (ap : ∀ i : Fin 7, (Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2 =
      x + (i.val : ℝ)*d) :
    (5 ≤ 5*d/φ^n ∧ 5*d/φ^n < 81/10) ∧
    ∃ j < 15, ∃ base : ℝ, ∃ A B : Fin 7 → Option ℤ,
      (∀ i, A i = retainedIndex n (n+36+16*j) (s i) ∧
        B i = retainedIndex n (n+36+16*j) (2*t i)) ∧
      (∀ i z, A i = some z → -38 ≤ z ∧ z ≤ 260 ∧ z + (n:ℤ) = (s i:ℤ)) ∧
      (∀ i z, B i = some z → -38 ≤ z ∧ z ≤ 260 ∧
        z + (n:ℤ) = (2:ℤ)*(t i:ℤ) ∧ Even (z+(n:ℤ))) ∧
      ∀ i : Fin 7, |base + (i.val : ℝ)*(5*d/φ^n) -
        (Real.sqrt 5 * relativePower (A i) + relativePower (B i))| < 1 / 1000000 := by
  refine ⟨observed_normalized_step lo hi,?_⟩
  obtain ⟨j,jlt,base,near⟩ := seven_original_dictionary_reduction s t n x d large
    ((pow_pos Real.goldenRatio_pos n).le.trans lo) hi ap
  let m := n+36+16*j
  let A := fun i : Fin 7 => retainedIndex n m (s i)
  let B := fun i : Fin 7 => retainedIndex n m (2*t i)
  have top : m ≤ n+261 := by dsimp [m]; omega
  refine ⟨j,jlt,base,A,B,(fun _ => ⟨rfl,rfl⟩),?_,?_,?_⟩
  · intro i z present
    exact retained_relative_bounds top present
  · intro i z present
    obtain ⟨left,right,same⟩ := retained_relative_bounds top (show retainedIndex n m (2*t i) = some z from present)
    have coord : z + (n:ℤ) = (2:ℤ)*(t i:ℤ) := by exact_mod_cast same
    exact ⟨left,right,coord,⟨(t i : ℤ), by linarith only [coord]⟩⟩
  · intro i
    exact near i

end A154258.SevenProgression
