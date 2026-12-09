import Mathlib.Tactic.NormNum.Prime

/-! Repaired primality case splits from the registered single-base packet. -/

namespace Registered5849Repaired

def tags : List ℕ := [31,223,607]

private theorem tag_facts {q : ℕ} (h : q ∈ tags) : q.Prime ∧ 31 ≤ q ∧ q ≤ 607 := by
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide, by decide⟩

theorem ordinary_prime {q : ℕ}
    (vals : q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) : q.Prime := by
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

#print axioms tag_facts
#print axioms ordinary_prime

end Registered5849Repaired
