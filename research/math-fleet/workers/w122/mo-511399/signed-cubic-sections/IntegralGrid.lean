import Init

namespace PellIntegralGrid

/-- The numerator of m^i/g^k is homogeneous after clearing the power of v. -/
theorem homogeneous_term {u v : Int} {i k : Nat} (hi : i ≤ 2*k) :
    (u^i * v^(2*k-i)) * v^i = u^i * v^(2*k) := by
  rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel hi]

/-- A single scale clears every allowed power of the quadratic norm. -/
theorem norm_power_divides {delta : Int} {k d : Nat}
    (hd : delta ∣ (32 : Int)) (hk : k ≤ d) : delta^k ∣ (32 : Int)^d := by
  obtain ⟨q, hq⟩ := hd
  refine ⟨q^k * (32 : Int)^(d-k), ?_⟩
  have hs : d = k+(d-k) := by omega
  calc
    (32 : Int)^d = (32 : Int)^(k+(d-k)) := congrArg (fun j : Nat => (32 : Int)^j) hs
    _ = (32 : Int)^k * (32 : Int)^(d-k) := Int.pow_add ..
    _ = (delta*q)^k * (32 : Int)^(d-k) := by rw [← hq]
    _ = delta^k * (q^k * (32 : Int)^(d-k)) := by rw [Int.mul_pow, Int.mul_assoc]

/-- If an integer grid point lies strictly between the neighboring grid points, it is zero. -/
theorem integer_gap {x c D : Int} (hD : 0 < D) (hC : D ≤ c)
    (lo : -D < c*x) (hi : c*x < D) : x = 0 := by
  have hc : 0 ≤ c := Int.le_trans (Int.le_of_lt hD) hC
  by_cases hp : 1 ≤ x
  · have hh := Int.mul_le_mul_of_nonneg_left hp hc
    simp only [Int.mul_one] at hh
    omega
  by_cases hn : x ≤ -1
  · have hh := Int.mul_le_mul_of_nonneg_left hn hc
    simp at hh
    omega
  omega

#print axioms homogeneous_term
#print axioms norm_power_divides
#print axioms integer_gap
end PellIntegralGrid
