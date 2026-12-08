import Init

namespace Erickson.BalancedBounds

/-- The number of edges on n vertices. -/
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

theorem double_tri (n : Nat) : 2 * tri n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      change 2 * (tri (n+1) + (n+1)) = (n+1+1) * (n+1)
      have prev : 2 * tri (n+1) = (n+1) * n := ih
      rw [Nat.mul_add, prev]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- The least order of the prescribed parity needs at most 6q−1 supports,
where q is the number of complete groups of four vertices. -/
theorem support_budget {n v : Nat} (hn : 4 ≤ n) (parity : tri n % 2 = v % 2)
    (least : ∀ j, j < n → tri j % 2 = v % 2 → tri j < v) :
    (tri n-v)/2 ≤ 6*(n/4)-1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  have last : tri (k+3) = tri (k+2)+(k+2) := rfl
  have third : tri (k+3) = tri k+k+(k+1)+(k+2) := rfl
  by_cases even : (k+3)%2 = 0
  · have same : tri k % 2 = v % 2 := by omega
    have prev := least k (by omega) same
    omega
  · have same : tri (k+2) % 2 = v % 2 := by omega
    have prev := least (k+2) (by omega) same
    omega

end Erickson.BalancedBounds
#print axioms Erickson.BalancedBounds.double_tri
#print axioms Erickson.BalancedBounds.support_budget
