import SplitForestDyadic

namespace Erdos1052.SplitForestDyadic

/-- A factor (p+1)/p in an Euler product bounds that product below by
(A+1)/A whenever p ≤ A. The denominators here are positive integers. -/
theorem leastPrimeFactorBound {p A u v : Nat} (hp : 0 < p) (h : p ≤ A)
    (factorBound : (p + 1) * v ≤ p * u) : (A + 1) * v ≤ A * u := by
  have v_le : v ≤ u := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ hp
    rw [Nat.add_mul, Nat.one_mul] at factorBound
    omega
  have more := Nat.mul_le_mul_left (A - p) v_le
  have eqA : A = (A - p) + p := by omega
  calc
    (A + 1) * v = (A - p) * v + (p + 1) * v := by
      rw [← Nat.add_mul]
      congr 1
      omega
    _ ≤ (A - p) * u + p * u := Nat.add_le_add more factorBound
    _ = A * u := by rw [← Nat.add_mul, ← eqA]

/-- If the two normalized ratios equal the two forest Euler products
times their cyclotomic coefficients, the strict bounds needed by the
finite theorem follow. All inputs and conclusions use integer products. -/
theorem normalizedBounds {A C u v w z x y m n : Nat}
    (hv : 0 < v) (hz : 0 < z) (hm : 0 < m) (hn : 0 < n)
    (big : 53 ^ 10 ≤ A ^ 3)
    (cycl : (A + 1) * C = A ^ 3 + 1)
    (ratioU : x * (A * v) = m * ((A + 1) * u))
    (ratioW : y * (A ^ 2 * z) = n * (C * w))
    (unitU : v ≤ u) (leastW : (A + 1) * z ≤ A * w)
    (anchor : 64 * (u * w) < 65 * (v * z)) :
    m < x ∧ n < y ∧ (64 * 53 ^ 10) * (x * y) <
      (65 * (53 ^ 10 + 1)) * (m * n) := by
  have lU : A * v < (A + 1) * u := calc
    A * v < (A + 1) * v := Nat.mul_lt_mul_of_pos_right (by omega) hv
    _ ≤ (A + 1) * u := Nat.mul_le_mul_left _ unitU
  have mx : m < x := Nat.lt_of_mul_lt_mul_right
    (ratioU ▸ Nat.mul_lt_mul_of_pos_left lU hm)
  have lW : A ^ 2 * z < C * w := by
    apply Nat.lt_of_mul_lt_mul_left (a := A)
    calc
      A * (A ^ 2 * z) = A ^ 3 * z := by rw [Nat.pow_succ A 2]; ac_rfl
      _ < (A ^ 3 + 1) * z := Nat.mul_lt_mul_of_pos_right (by omega) hz
      _ = C * ((A + 1) * z) := by rw [← cycl]; ac_rfl
      _ ≤ C * (A * w) := Nat.mul_le_mul_left _ leastW
      _ = A * (C * w) := by ac_rfl
  have ny : n < y := Nat.lt_of_mul_lt_mul_right
    (ratioW ▸ Nat.mul_lt_mul_of_pos_left lW hn)
  refine ⟨mx, ny, ?_⟩
  have id : (x * y) * (A ^ 3 * (v * z)) =
      (m * n) * ((A ^ 3 + 1) * (u * w)) := calc
    _ = (x * (A * v)) * (y * (A ^ 2 * z)) := by rw [Nat.pow_succ A 2]; ac_rfl
    _ = (m * ((A + 1) * u)) * (n * (C * w)) := by rw [ratioU, ratioW]
    _ = _ := by rw [← cycl]; ac_rfl
  have near : 53 ^ 10 * (A ^ 3 + 1) ≤ (53 ^ 10 + 1) * A ^ 3 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    exact Nat.add_le_add_left big _
  have an := Nat.mul_lt_mul_of_pos_left anchor
      (Nat.mul_pos (Nat.pow_pos (n := 10) (by decide : 0 < 53)) (Nat.zero_lt_succ (A ^ 3)))
  have nc := Nat.mul_le_mul_right (65 * (v * z)) near
  apply Nat.lt_of_mul_lt_mul_right (a := A ^ 3 * (v * z))
  calc
    _ = (64 * 53 ^ 10) * ((x * y) * (A ^ 3 * (v * z))) := by ac_rfl
    _ = (64 * 53 ^ 10) * ((m * n) * ((A ^ 3 + 1) * (u * w))) := by rw [id]
    _ = (m * n) * ((53 ^ 10 * (A ^ 3 + 1)) * (64 * (u * w))) := by ac_rfl
    _ < (m * n) * ((53 ^ 10 * (A ^ 3 + 1)) * (65 * (v * z))) :=
      Nat.mul_lt_mul_of_pos_left an (Nat.mul_pos hm hn)
    _ ≤ (m * n) * (((53 ^ 10 + 1) * A ^ 3) * (65 * (v * z))) :=
      Nat.mul_le_mul_left _ nc
    _ = _ := by ac_rfl

end Erdos1052.SplitForestDyadic
