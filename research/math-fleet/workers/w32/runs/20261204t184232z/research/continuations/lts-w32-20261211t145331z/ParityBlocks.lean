import Mathlib

namespace Fleet661

/-- Counts of even and odd numbers of unequal rows, with two equal choices per row. -/
def parityBlockCounts : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
      let p := parityBlockCounts n
      (2*p.1+p.2, p.1+2*p.2)

theorem parityBlock_counts (n : ℕ) :
    (parityBlockCounts n).1 = (parityBlockCounts n).2 + 1 ∧
    (parityBlockCounts n).1 + (parityBlockCounts n).2 = 3^n := by
  induction n with
  | zero => simp [parityBlockCounts]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [parityBlockCounts, pow_succ]
    constructor <;> omega

theorem parityBlock_odd_count (n : ℕ) :
    2*(parityBlockCounts n).2+1 = 3^n := by
  obtain ⟨h₁,h₂⟩ := parityBlock_counts n
  omega

/-- Disjoint type families resolve the unordered type-pair ambiguity. -/
theorem parityBlock_ordered_type_decode {T : Type*} (A B : Set T)
    (hd : Disjoint A B) {a b c d : T}
    (ha : a ∈ A) (he : d ∈ B)
    (h : (a=c ∧ b=d) ∨ (a=d ∧ b=c)) : a=c ∧ b=d := by
  rcases h with h | h
  · exact h
  · have hbad : a ∈ B := h.1.symm ▸ he
    exact (Set.disjoint_left.mp hd ha hbad).elim

end Fleet661
