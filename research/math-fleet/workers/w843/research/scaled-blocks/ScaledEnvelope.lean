import VariableScale

/-! Exact integer exponents for an adaptive logarithmic cutoff in the factorial block sieve. -/

namespace Fleet687.VariableScale

theorem scaled_modulus_envelope (x B F k : Nat) (cutoff : B^k ≤ x^(k+1)) :
    (8*F*x^8*B^11)^k ≤ (8*F)^k*x^(19*k+11) := by
  have grow : (B^11)^k ≤ (x^(k+1))^11 := by
    rw [← Nat.pow_mul, Nat.mul_comm 11 k, Nat.pow_mul]
    exact Nat.pow_le_pow_left cutoff _
  rw [Nat.mul_pow (8*F*x^8) (B^11) k, Nat.mul_pow (8*F) (x^8) k]
  calc
    _ ≤ ((8*F)^k*(x^8)^k) * (x^(k+1))^11 := Nat.mul_le_mul_left _ grow
    _ = _ := by
      have exponents : 8*k+(k+1)*11=19*k+11 := by omega
      rw [Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, exponents]

theorem scaled_modulus_degree_twenty (x B F : Nat) (positive : 0 < x)
    (cutoff : B^16 ≤ x^17) :
    4*x*(2*(x^7*B^11)*F) ≤ 8*F*x^20 := by
  have grow := eleven_le_twelve (x := x) (B := B) positive cutoff
  calc
    _ ≤ 4*x*(2*(x^7*x^12)*F) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ grow)))
    _ = _ := by
      have powers : x^20 = x*(x^7*x^12) := by
        rw [← Nat.pow_add, Nat.mul_comm x, ← Nat.pow_succ]
      rw [powers, show (8 : Nat) = 4*2 from rfl]
      ac_rfl

end Fleet687.VariableScale

#print axioms Fleet687.VariableScale.scaled_modulus_envelope
#print axioms Fleet687.VariableScale.scaled_modulus_degree_twenty
