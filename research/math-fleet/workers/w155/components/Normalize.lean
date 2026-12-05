import Init

namespace OMA.A093811Tail

theorem normalize_group {K d c e t band heads : Nat}
    (hd : 2 ≤ d) (hc : c ≤ 3) (heq : K+e = 2*d+c+t)
    (bound : 9^e*band ≤ 9^t*45^(d-2)*heads) :
    45^2*9^3*9^d*band ≤ 9^K*5^d*9^(3-c)*heads := by
  have p45 : (45:Nat)^2 * 45^(d-2) = 45^d := by rw [← Nat.pow_add,show 2+(d-2)=d by omega]
  have p93 : (9:Nat)^c * 9^(3-c) = 9^3 := by rw [← Nat.pow_add,show c+(3-c)=3 by omega]
  have p459 : (45:Nat)^d = 5^d*9^d := Nat.mul_pow 5 9 d
  have exp : (9:Nat)^K*9^e = 9^d*9^d*9^c*9^t := by
    simp only [← Nat.pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_right (c:=9^e) _ (Nat.pow_pos (by decide : 0<9))
  calc
    _ = (45^2*9^3*9^d)*(9^e*band) := by ac_rfl
    _ ≤ (45^2*9^3*9^d)*(9^t*45^(d-2)*heads) := Nat.mul_le_mul_left _ bound
    _ = (45^2*45^(d-2))*9^3*9^d*9^t*heads := by ac_rfl
    _ = (9^d*9^d*9^c*9^t)*5^d*9^(3-c)*heads := by rw [p45,p459,← p93]; ac_rfl
    _ = _ := by rw [← exp]; ac_rfl

end OMA.A093811Tail
