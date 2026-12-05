import Init

namespace OMA.A093811Tail

/-- Multiply by the denominator of the mantissa interval before cancelling; all
quantities remain natural numbers, including the two bounds on the digit head. -/
theorem scaled_divisor_limits {n v q y l u L U N Q A B P S : Nat}
    (_hl : 0 < l) (hu : 0 < u) (hQ : 0 < Q) (hB : 0 < B)
    (hnlo : y*N ≤ n) (hnhi : n < (y+1)*N)
    (hqlo : l*Q ≤ q) (hqhi : q ≤ u*Q) (hprod : v*q = n)
    (hscale : N*B = Q*A*P*S) (hL : L*u ≤ y*S) (hU : (y+1)*S ≤ U*l) :
    L*P*A ≤ v*B ∧ v*B < U*P*A := by
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := u*Q) _ (Nat.mul_pos hu hQ)
    calc
      L*P*A*(u*Q) = (L*u)*(Q*A*P) := by ac_rfl
      _ ≤ (y*S)*(Q*A*P) := Nat.mul_le_mul_right _ hL
      _ = y*(Q*A*P*S) := by ac_rfl
      _ = y*(N*B) := by rw [hscale]
      _ = (y*N)*B := (Nat.mul_assoc _ _ _).symm
      _ ≤ n*B := Nat.mul_le_mul_right _ hnlo
      _ = (v*B)*q := by rw [← hprod]; ac_rfl
      _ ≤ (v*B)*(u*Q) := Nat.mul_le_mul_left _ hqhi
  · have cmp : (v*B)*(l*Q) < (U*P*A)*(l*Q) := calc
      _ ≤ (v*B)*q := Nat.mul_le_mul_left _ hqlo
      _ = n*B := by rw [← hprod]; ac_rfl
      _ < ((y+1)*N)*B := Nat.mul_lt_mul_of_pos_right hnhi hB
      _ = ((y+1)*S)*(Q*A*P) := by rw [Nat.mul_assoc (y+1), hscale]; ac_rfl
      _ ≤ (U*l)*(Q*A*P) := Nat.mul_le_mul_right _ hU
      _ = _ := by ac_rfl
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (l*Q) bad)) cmp

theorem decimal_scale {K d c t e : Nat} (hK : 2 ≤ K) (hd : 2 ≤ d)
    (heq : K+e=2*d+c+t) :
    10^(K-2)*10^e = 10^(d-1)*10^t*10^(d-2)*10^(c+1) := by
  simp only [← Nat.pow_add]
  congr 1
  omega

/-- If removal of trailing digits is used, consecutive distinct divisors in
this cofactor interval are separated by at least one full prefix block. -/
theorem gap_scale {K d c t y u n : Nat} (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hscale : K=2*d+c+t) (hy : y*10^(K-2) ≤ n) (hu : u*u ≤ 10^c*y) :
    10^t * ((u*10^(d-1)) * (u*10^(d-1))) ≤ n := by
  calc
    _ = (u*u)*(10^t*10^(d-1)*10^(d-1)) := by ac_rfl
    _ ≤ (10^c*y)*(10^t*10^(d-1)*10^(d-1)) := Nat.mul_le_mul_right _ hu
    _ = y*(10^c*10^t*10^(d-1)*10^(d-1)) := by ac_rfl
    _ = y*10^(K-2) := by
      congr 1
      simp only [← Nat.pow_add]
      congr 1
      omega
    _ ≤ n := hy

end OMA.A093811Tail
