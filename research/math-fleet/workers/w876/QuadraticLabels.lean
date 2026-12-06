import Init

/-! Recovering the underlying parameter from a quadratic ruler difference.
The unit hypothesis is a Bézout identity for the nonzero step modulo an
odd prime. -/

namespace SidonRows

theorem multiple_in_open_interval {q z k : Int} (hq : 0 < q)
    (lo : -q < z) (hi : z < q) (eqn : z = q*k) : z = 0 := by
  by_cases pos : 1 ≤ k
  · have h := Int.mul_le_mul_of_nonneg_left pos (by omega : 0 ≤ q)
    rw [Int.mul_one] at h
    omega
  by_cases neg : k ≤ -1
  · have h := Int.mul_le_mul_of_nonneg_left neg (by omega : 0 ≤ q)
    simp at h
    omega
  have zero : k = 0 := by omega
  simpa [zero] using eqn

/-- Equality of differences recovers the signed digit and the high part. -/
theorem same_digit {s a b h t : Int} (hs : 0 < s)
    (hlo : -s < h) (hhi : h < s) (tlo : -s < t) (thi : t < s)
    (eqn : 2*s*a + h = 2*s*b + t) : h = t ∧ a = b := by
  have hmul : t-h = (2*s)*(a-b) := by rw [Int.mul_sub]; omega
  have hz := multiple_in_open_interval (q := 2*s) (z := t-h) (k := a-b)
    (by omega) (by omega) (by omega) hmul
  have heq : h = t := by omega
  have hzero : (2*s)*(a-b) = 0 := by omega
  by_cases lt : a < b
  · have hneg := Int.mul_neg_of_pos_of_neg (by omega : (0 : Int) < 2*s) (by omega : a-b < 0)
    omega
  by_cases gt : b < a
  · have hpos := Int.mul_pos (by omega : (0 : Int) < 2*s) (by omega : 0 < a-b)
    omega
  exact ⟨heq, by omega⟩

/-- Equal differences of square residues at a common invertible step
recover the bases in the canonical residue range. -/
theorem quadratic_base {p h z w r₀ r₁ s₀ s₁ k₀ k₁ l₀ l₁ : Int}
    (hp : 0 < p) (hz : 0 ≤ z ∧ z < p) (hw : 0 ≤ w ∧ w < p)
    (unit : ∃ u v : Int, u*(2*h) + v*p = 1)
    (z₀ : z*z = p*k₀+r₀) (z₁ : (z+h)*(z+h) = p*k₁+r₁)
    (w₀ : w*w = p*l₀+s₀) (w₁ : (w+h)*(w+h) = p*l₁+s₁)
    (same : r₁-r₀ = s₁-s₀) : z = w := by
  obtain ⟨u, v, huv⟩ := unit
  let c := k₁-k₀-l₁+l₀
  have diff : (2*h)*(z-w) = p*c := by dsimp [c]; grind
  have mult : z-w = p*(u*c+v*(z-w)) := calc
    z-w = (u*(2*h)+v*p)*(z-w) := by rw [huv, Int.one_mul]
    _ = u*((2*h)*(z-w)) + v*p*(z-w) := by grind
    _ = p*(u*c+v*(z-w)) := by rw [diff]; grind
  have := multiple_in_open_interval hp (by omega : -p < z-w) (by omega : z-w < p) mult
  omega

end SidonRows
