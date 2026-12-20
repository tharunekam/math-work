import Init.Omega
import Init.Data.Nat.Lemmas

namespace OMA.EricksonBoundary

/-- The primorial cutoff forces enough large-side vertices to carry the
triangle markers, and forces every potential forbidden palette to see every
marker. The assumptions are the integer equations of the construction. -/
theorem triangle_sizes {c m g p N d b L e : Nat}
    (hp : 3 ≤ p) (large : 4*p^2*(N+1) ≤ g) (hd : d < p*N)
    (g_to_c : 2*g ≤ c) (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m)
    (palette : c = p*b+d+1) (division : b = 3*L+e) (extra : e ≤ 5) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have ppos : 0 < p := by omega
  have large' : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have hN := Nat.mul_le_mul_right (p*N) hp
  have hp3 := Nat.mul_le_mul_right p hp
  have pd := Nat.mul_lt_mul_of_pos_left hd ppos
  have room : 2*d+2+10*p < m := by omega
  have bd : 3*d+3 ≤ b := by
    apply Nat.le_of_not_lt
    intro hb
    have hle := Nat.mul_le_mul_left p (show b ≤ 3*d+2 by omega)
    have er : p*(3*d+2) = 3*(p*d)+2*p := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    omega
  have b3 := Nat.mul_le_mul_right b hp
  have pe := Nat.mul_le_mul_left p extra
  have per : p*5=5*p := Nat.mul_comm _ _
  have total : 3*(p*(L+e)) = p*b+2*(p*e) := by
    rw [division,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have re : 3*(p*L) = p*(3*L) := by ac_rfl
    omega
  omega

#print axioms triangle_sizes
end OMA.EricksonBoundary
