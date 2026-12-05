import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import ScaleBalance
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega

/-! Restore the three primes removed from the exponent-seven unitary-perfect
balance.  The next-prime hypothesis selects the W43 branch 5, 7, 13. -/

namespace MathFleet.W99

open scoped BigOperators

def restore (P : Finset ℕ) : Finset ℕ := insert 23 (insert 137 (insert 547 P))

theorem restored_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    (2^a+1)*2188*(∏ p ∈ restore P, (p+1)) =
      2^(a+1)*2187*(∏ p ∈ restore P, p) := by
  have h23 : 23 ∉ P := fun h => (hP 23 h).2.2 (by decide)
  have h137 : 137 ∉ P := fun h => (hP 137 h).2.2 (by decide)
  have h547 : 547 ∉ P := fun h => (hP 547 h).2.2 (by decide)
  have h23' : (23 : ℕ) ∉ insert 137 (insert 547 P) := by simpa using h23
  have h137' : (137 : ℕ) ∉ insert 547 P := by simpa using h137
  simp only [restore, Finset.prod_insert h23', Finset.prod_insert h137', Finset.prod_insert h547]
  exact scale_balance _ _ _ _ E


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem prime_547 : Nat.Prime 547 := by norm_num

theorem restored_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) :
    (∀ p ∈ restore P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ restore P := by
  constructor
  · intro p hp
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · decide
    · decide
    · exact ⟨prime_547, by decide⟩
    · exact ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  · simpa [restore] using (show 3 ∉ P from fun h => (lt_irrefl 3) (hP 3 h).2.1)

theorem restored_next {P : Finset ℕ}
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    (∀ x ∈ ([13,7,5,23,137,547] : List ℕ), x ∈ restore P) ∧
      ∀ p ∈ restore P, p < 14 → p ∈ ([13,7,5,23,137,547] : List ℕ) := by
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [restore, Finset.mem_insert]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro p hp hlt
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · omega
    · omega
    · omega
    · have hx := hnext p hp hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide

end MathFleet.W99

#print axioms MathFleet.W99.restored_balance
#print axioms MathFleet.W99.restored_primes
#print axioms MathFleet.W99.restored_next
