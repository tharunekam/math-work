module
public import Init

@[expose] public section

namespace Erdos28.Frequencies

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h

/-- For weights at 2, 4, 6, a variance at least the mean constrains the
frequency of 4 and both endpoint frequencies. All quantities are expressed
after clearing denominators. -/
theorem capSix {a b c N S Q : Int} (hN : 0 < N)
    (n : N = a+b+c) (s : S = 2*a+4*b+6*c) (q : Q = 4*a+16*b+36*c)
    (dispersion : N*S ≤ N*Q-S*S) :
    16*b*N+(2*S-7*N)*(2*S-7*N) ≤ N*N ∧ N+2*b ≤ 4*c ∧ N+b ≤ 2*a := by
  let V := N*Q-S*S-N*S
  have hv : 0 ≤ V := by dsimp [V]; omega
  have e : N*N-(16*b*N+(2*S-7*N)*(2*S-7*N)) = 4*V := by
    dsimp [V]
    subst N; subst S; subst Q; grind
  have e3 : N*(4*c-N-2*b) = V+(S-3*N)*(S-3*N) := by
    dsimp [V]
    subst N; subst S; subst Q; grind
  have e4 : 2*(N*(2*a-N-b)) = V+(S-4*N)*(S-4*N) := by
    dsimp [V]
    subst N; subst S; subst Q; grind
  have sq3 := square_nonneg (S-3*N)
  have sq4 := square_nonneg (S-4*N)
  refine ⟨by omega, ?_, ?_⟩
  · by_cases h : N+2*b ≤ 4*c
    · exact h
    · have hn : 4*c-N-2*b < 0 := by omega
      have bad := Int.mul_neg_of_pos_of_neg hN hn
      omega
  · by_cases h : N+b ≤ 2*a
    · exact h
    · have hn : 2*a-N-b < 0 := by omega
      have bad := Int.mul_neg_of_pos_of_neg hN hn
      omega

#print axioms capSix
end Erdos28.Frequencies
