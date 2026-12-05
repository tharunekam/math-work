module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega

@[expose] public section
namespace FibonacciCover.TraceIncidence

/-- A common interior trace has four preimages in the product. A shared
boundary-interior trace has two, and a shared pair of endpoints has one. -/
theorem count_from_common_roots {q d j v : Nat}
    (roots : 3 * d + j ≤ q + 1) (crossings : j ≤ 2) (endpoints : v ≤ 1)
    (separate : j = 0 ∨ v = 0) :
    4 * d + 2 * j + v ≤ (4 * q + 8) / 3 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  cases separate with
  | inl h => omega
  | inr h => omega

/-- If at most k hits-sets of the indicated size cover q² cells, then
the prime-layer size satisfies a strict linear bound. -/
theorem period_bound {q k : Nat} (cover : q * q ≤ k * ((4 * q + 8) / 3)) :
    3 * q < 4 * k + 6 := by
  have byCap := Nat.mul_le_mul_left 3 cover
  have trunc : 3 * ((4 * q + 8) / 3) ≤ 4 * q + 8 := by omega
  have bySum := Nat.mul_le_mul_left k trunc
  have scaled : 3 * (q * q) ≤ k * (4 * q + 8) := by
    rw [Nat.mul_left_comm 3 k] at byCap
    exact Nat.le_trans byCap bySum
  apply Nat.lt_of_not_ge
  intro reverse
  have contra := Nat.mul_le_mul_right (q+2) reverse
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at contra scaled
  simp only [Nat.mul_left_comm k 4 q, Nat.mul_comm k 8, Nat.mul_comm q 2] at scaled contra
  omega

/-- The incidence minima used for the individual order constraints. -/
theorem needed29 {k : Nat} (h : 29 * 29 ≤ k * ((4 * 29 + 8) / 3)) : 21 ≤ k := by omega
theorem needed31 {k : Nat} (h : 31 * 31 ≤ k * ((4 * 31 + 8) / 3)) : 22 ≤ k := by omega
theorem needed37 {k : Nat} (h : 37 * 37 ≤ k * ((4 * 37 + 8) / 3)) : 27 ≤ k := by omega
theorem needed41 {k : Nat} (h : 41 * 41 ≤ k * ((4 * 41 + 8) / 3)) : 30 ≤ k := by omega
theorem needed43 {k : Nat} (h : 43 * 43 ≤ k * ((4 * 43 + 8) / 3)) : 31 ≤ k := by omega
theorem needed47 {k : Nat} (h : 47 * 47 ≤ k * ((4 * 47 + 8) / 3)) : 34 ≤ k := by omega
theorem needed53 {k : Nat} (h : 53 * 53 ≤ k * ((4 * 53 + 8) / 3)) : 39 ≤ k := by omega

end FibonacciCover.TraceIncidence
