import Init.Omega

namespace CyclicFieldOrders

/-- No extension of F₃ of degree from one through seven has multiplicative
order divisible by 32. -/
theorem low_degrees : ∀ d : Fin 7, 3^(d.val+1)%32 ≠ 1 := by decide +kernel

theorem minimal_degree (d : Nat) (positive : 0 < d) (root : 3^d % 32 = 1) :
    8 ≤ d := by
  by_cases h : 8 ≤ d
  · exact h
  have small : d-1 < 7 := by omega
  have hm := low_degrees ⟨d-1,small⟩
  change 3^(d-1+1)%32 ≠ 1 at hm
  have equal : d-1+1 = d := by omega
  rw [equal] at hm
  exact False.elim (hm root)

end CyclicFieldOrders
