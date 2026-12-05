module
prelude
public import Init.Data.Int.Lemmas
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.PrescribedFiveWitness

/-- An actual signed base-R digit, known to have magnitude less than R,
cannot be cancelled by a nonzero integer multiple of R. -/
theorem digit_zero {R c n : Int} (pos : 0 < R) (low : -R < c) (high : c < R)
    (eqn : c + R * n = 0) : c = 0 ∧ n = 0 := by
  by_cases zero : n = 0
  · subst n
    exact ⟨by simpa using eqn, rfl⟩
  · by_cases plus : 0 < n
    · have h : 1 ≤ n := by omega
      have order := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)
      simp only [Int.mul_one] at order
      omega
    · have h : n ≤ -1 := by omega
      have order := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)
      simp only [Int.mul_neg, Int.mul_one] at order
      omega

/-- Separating the constant and four free coordinates of a prescribed
five-vertex obstruction, with the leading coefficient unrestricted. -/
theorem rank_four {R z a b c d : Int} (pos : 0 < R)
    (lz : -R < z) (uz : z < R) (la : -R < a) (ua : a < R)
    (lb : -R < b) (ub : b < R) (lc : -R < c) (uc : c < R)
    (eqn : z + R * (a + R * (b + R * (c + R*d))) = 0) :
    z = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨hz, e1⟩ := digit_zero pos lz uz eqn
  obtain ⟨ha, e2⟩ := digit_zero pos la ua e1
  obtain ⟨hb, e3⟩ := digit_zero pos lb ub e2
  obtain ⟨hc, hd⟩ := digit_zero pos lc uc e3
  exact ⟨hz, ha, hb, hc, hd⟩

/-- A triple has exactly one spare old slot in the orientation where
two new vertices occur. Variable counts are integral and nonnegative. -/
theorem unique_orientation
    {p₁ p₂ p₃ p₄ p₅ n₁ n₂ n₃ n₄ n₅ k : Int}
    (a₁ : 0 ≤ p₁) (a₂ : 0 ≤ p₂) (a₃ : 0 ≤ p₃) (a₄ : 0 ≤ p₄) (a₅ : 0 ≤ p₅)
    (b₁ : 0 ≤ n₁) (b₂ : 0 ≤ n₂) (b₃ : 0 ≤ n₃) (b₄ : 0 ≤ n₄) (b₅ : 0 ≤ n₅)
    (pmax : p₁+p₂+p₃+p₄+p₅ ≤ 3) (nmax : n₁+n₂+n₃+n₄+n₅ ≤ 3)
    (e₁ : p₁-n₁ = k) (e₂ : p₂-n₂ = k) (e₃ : p₃-n₃ = k)
    (e₄ : p₄-n₄ = -k) (e₅ : p₅-n₅ = -k) :
    k = 0 ∨
      (k = 1 ∧ p₁ = 1 ∧ p₂ = 1 ∧ p₃ = 1 ∧ p₄ = 0 ∧ p₅ = 0 ∧
        n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0 ∧ n₄ = 1 ∧ n₅ = 1) ∨
      (k = -1 ∧ n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 ∧ n₄ = 0 ∧ n₅ = 0 ∧
        p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0 ∧ p₄ = 1 ∧ p₅ = 1) := by
  by_cases zero : k = 0
  · exact Or.inl zero
  by_cases pos : 0 < k
  · right; left; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

end Erdos41.PrescribedFiveWitness
#print axioms Erdos41.PrescribedFiveWitness.digit_zero
#print axioms Erdos41.PrescribedFiveWitness.rank_four
#print axioms Erdos41.PrescribedFiveWitness.unique_orientation
