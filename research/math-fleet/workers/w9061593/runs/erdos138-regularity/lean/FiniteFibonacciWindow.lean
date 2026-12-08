import SevenProgressionTwoPhase

open scoped goldenRatio

namespace A154258.SevenProgression

/-- The band is common for an arbitrary set of up to seven original physical rows in
a single observed window. The rows need only lie within six d of a named row. -/
theorem finite_window_common_high {I : Type*} [Fintype I] (card : Fintype.card I ≤ 7)
    (anchor : I) (s t : I → ℕ) (n : ℕ) (d : ℝ) (hi : d < φ^(n+1))
    (window : ∀ i, |((Nat.fib (s i) : ℝ)+(Nat.fib (t i) : ℝ)^2) -
      ((Nat.fib (s anchor) : ℝ)+(Nat.fib (t anchor) : ℝ)^2)| ≤ 6*d) :
    ∃ j < 15, ∀ i,
      originalHigh (n+36+16*j) (s i) (t i) = originalHigh (n+36+16*j) (s anchor) (t anchor) := by
  let e (u : I × Bool) := if u.2 then s u.1 else 2*t u.1
  have slots : Fintype.card (I × Bool) < 15 := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨j,jlt,empty⟩ := exists_empty_band slots n e
  have ordinary (i : I) : s i < n+20+16*j ∨ n+36+16*j ≤ s i := by
    simpa only [e,if_true] using empty (i,true)
  have squared (i : I) : 2*t i < n+20+16*j ∨ n+36+16*j ≤ 2*t i := by
    simpa only [e,Bool.false_eq_true,if_false] using empty (i,false)
  refine ⟨j,jlt,?_⟩
  intro i
  exact original_high_equal_on_band (n := n) (k := n+20+16*j) (d := d) (by omega) (by omega)
    hi ((ordinary i).imp Nat.le_of_lt id) ((squared i).imp Nat.le_of_lt id)
    ((ordinary anchor).imp Nat.le_of_lt id) ((squared anchor).imp Nat.le_of_lt id) (window i)

/-- The complete two-phase reduction also applies to five and six original positions,
and to an arbitrary specified subset of slots zero through six with a genuine zero anchor. -/
theorem finite_two_phase_dictionary {I : Type*} [Fintype I] (card : Fintype.card I ≤ 7)
    (anchor : I) (slot s t : I → ℕ) (first : slot anchor = 0) (last : ∀ i, slot i ≤ 6)
    (n : ℕ) (x d : ℝ) (large : 35 ≤ n) (lo : φ^n ≤ d) (hi : d < φ^(n+1))
    (ap : ∀ i, (Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2 = x + (slot i : ℝ)*d) :
    (5 ≤ 5*d/φ^n ∧ 5*d/φ^n < 81/10) ∧
    ∃ j < 15, ∃ base : ℝ, ∃ A B : I → Option ℤ,
      (∀ i, A i = retainedIndex n (n+36+16*j) (s i) ∧
        B i = retainedIndex n (n+36+16*j) (2*t i)) ∧
      (∀ i z, A i = some z → -38 ≤ z ∧ z ≤ 260 ∧ z + (n:ℤ) = (s i:ℤ)) ∧
      (∀ i z, B i = some z → -38 ≤ z ∧ z ≤ 260 ∧
        z + (n:ℤ) = (2:ℤ)*(t i:ℤ) ∧ Even (z+(n:ℤ))) ∧
      ∀ i, |base + (slot i : ℝ)*(5*d/φ^n) -
        (Real.sqrt 5 * relativePower (A i) + relativePower (B i))| < 1 / 1000000 := by
  have dn := (pow_pos Real.goldenRatio_pos n).le.trans lo
  have window (i : I) : |((Nat.fib (s i) : ℝ)+(Nat.fib (t i) : ℝ)^2) -
      ((Nat.fib (s anchor) : ℝ)+(Nat.fib (t anchor) : ℝ)^2)| ≤ 6*d := by
    rw [ap i, ap anchor, first, Nat.cast_zero, zero_mul, add_zero,
      add_sub_cancel_left, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) dn)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast last i) dn
  obtain ⟨j,jlt,high⟩ := finite_window_common_high card anchor s t n d hi window
  let m := n+36+16*j
  let A := fun i => retainedIndex n m (s i)
  let B := fun i => retainedIndex n m (2*t i)
  have top : m ≤ n+261 := by dsimp [m]; omega
  refine ⟨observed_normalized_step lo hi,j,jlt,(5*x-originalHigh m (s anchor) (t anchor))/φ^n,
    A,B,(fun _ => ⟨rfl,rfl⟩),?_,?_,?_⟩
  · intro i z present
    exact retained_relative_bounds top present
  · intro i z present
    obtain ⟨left,right,same⟩ := retained_relative_bounds top (show retainedIndex n m (2*t i) = some z from present)
    have coord : z + (n:ℤ) = (2:ℤ)*(t i:ℤ) := by exact_mod_cast same
    exact ⟨left,right,coord,⟨(t i : ℤ), by linarith only [coord]⟩⟩
  · intro i
    have near := true_row_near_truncated_center (n := n) (m := m) (s := s i) (t := t i) large
    have eq : originalHigh m (s i) (t i) = originalHigh m (s anchor) (t anchor) := high i
    rw [ap i,eq] at near
    have reorder : (5*x - originalHigh m (s anchor) (t anchor))/φ^n + (slot i : ℝ)*(5*d/φ^n) =
        (5*(x+(slot i:ℝ)*d) - originalHigh m (s anchor) (t anchor))/φ^n := by ring
    rw [reorder]
    exact near

end A154258.SevenProgression
