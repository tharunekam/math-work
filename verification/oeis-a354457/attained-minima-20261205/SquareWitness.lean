import Mathlib

namespace A354457Attainment

private def squareSucc (i : ℕ) : ℕ := (i + 1) ^ 2

private theorem squareSucc_injective : Function.Injective squareSucc := by
  intro a b hab
  apply Nat.succ.inj
  apply Nat.mul_self_inj.mp
  simpa only [squareSucc, pow_two] using hab

private theorem rangeSquareProduct (k : ℕ) :
    (Finset.range k).prod squareSucc = k.factorial ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    unfold squareSucc
    ring

/-- The positive squares from `1²` through `(2n)²` witness the factorial
square in the square-product candidate set for OEIS A354457. -/
theorem factorial_square_witness (n : ℕ) :
    ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = (2 * n).factorial ^ 2 := by
  refine ⟨(Finset.range (2 * n)).image squareSucc, ?_, ?_, ?_⟩
  · intro hzero
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzero
    have positive : 0 < squareSucc i := by
      unfold squareSucc
      positivity
    exact (ne_of_gt positive) hi
  · rw [Finset.card_image_of_injective _ squareSucc_injective, Finset.card_range]
  · rw [Finset.prod_image squareSucc_injective.injOn]
    exact rangeSquareProduct (2 * n)

end A354457Attainment
