import Init

namespace BinaryResidualFactors

def A (t : Nat) : Nat := 2^t - 2^((t+1)/2) + 1
def Braw (t : Nat) : Nat := 2^t + 2^((t+1)/2) + 1
def B (t : Nat) : Nat := Braw t / 5

private theorem diff_square (x y : Nat) (h : y ≤ x) :
    (x-y)*(x+y) + y*y = x*x := by
  have hsq : y*y ≤ x*x := Nat.mul_le_mul h h
  have hleft : y*y ≤ x*y := Nat.mul_le_mul_right y h
  have hright : x*y ≤ x*x := Nat.mul_le_mul_left x h
  simp only [Nat.sub_mul, Nat.mul_add, Nat.mul_comm y x] <;> omega

/-- Aurifeuillian factorization at every odd exponent. -/
theorem split_odd (j : Nat) : A (2*j+1) * Braw (2*j+1) = 4^(2*j+1)+1 := by
  let x := 2^(2*j+1)
  let y := 2^(j+1)
  have h : y ≤ x := Nat.pow_le_pow_right (by decide) (by omega : j+1 ≤ 2*j+1)
  have hyy : y*y = x+x := by
    dsimp [x, y]
    rw [← Nat.pow_add, show j+1+(j+1) = (2*j+1)+1 by omega, Nat.pow_succ] <;> omega
  have hxx : x*x = 4^(2*j+1) := by
    dsimp [x]
    rw [← Nat.pow_add, show (2*j+1)+(2*j+1) = 2*(2*j+1) by omega, Nat.pow_mul]
  have hexpand : (x+1)*(x+1) = x*x+x+x+1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] <;> omega
  have H := diff_square (x+1) y (by omega)
  rw [hexpand, hxx, hyy, show x+1-y = x-y+1 by omega,
    show x+1+y = x+y+1 by omega] at H
  simp only [A, Braw, show (2*j+1+1)/2 = j+1 by omega]
  change (x-y+1)*(x+y+1) = 4^(2*j+1)+1
  omega

private theorem cycle35 (k : Nat) : 2^(12*k)%35 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 12*(k+1) = 12*k+12 by omega, Nat.pow_add, Nat.mul_mod, ih] <;> decide

private theorem shift35 (k e : Nat) : 2^(12*k+e)%35 = 2^e%35 := by
  rw [Nat.pow_add, Nat.mul_mod, cycle35, Nat.one_mul, Nat.mod_mod]

/-- Both normalized factors are 1 modulo 7 for an exponent 1 modulo 24. -/
theorem residue_one (k : Nat) :
    A (24*k+1)%7 = 1 ∧ B (24*k+1)%7 = 1 ∧ 5 ∣ Braw (24*k+1) := by
  have hx : 2^(24*k+1)%35 = 2 := by
    rw [show 24*k+1 = 12*(2*k)+1 by omega, shift35]
  have hh : (24*k+1+1)/2 = 12*k+1 := by omega
  have hy : 2^(12*k+1)%35 = 2 := by rw [shift35]
  have hle : 2^(12*k+1) ≤ 2^(24*k+1) :=
    Nat.pow_le_pow_right (by decide) (by omega : 12*k+1 ≤ 24*k+1)
  simp only [A, B, Braw, hh]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Both normalized factors are 4 modulo 7 for an exponent 17 modulo 24. -/
theorem residue_seventeen (k : Nat) :
    A (24*k+17)%7 = 4 ∧ B (24*k+17)%7 = 4 ∧ 5 ∣ Braw (24*k+17) := by
  have hx : 2^(24*k+17)%35 = 32 := by
    rw [show 24*k+17 = 12*(2*k)+17 by omega, shift35]
  have hh : (24*k+17+1)/2 = 12*k+9 := by omega
  have hy : 2^(12*k+9)%35 = 22 := by rw [shift35]
  have hle : 2^(12*k+9) ≤ 2^(24*k+17) :=
    Nat.pow_le_pow_right (by decide) (by omega : 12*k+9 ≤ 24*k+17)
  simp only [A, B, Braw, hh]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem split_coprime (j : Nat) : Nat.gcd (A (2*j+1)) (Braw (2*j+1)) = 1 := by
  let x := 2^(2*j+1)
  let y := 2^(j+1)
  have hle : y ≤ x := Nat.pow_le_pow_right (by decide) (by omega : j+1 ≤ 2*j+1)
  have hx : x = 2^(2*j)*2 := Nat.pow_succ _ _
  have hy : y = 2^j*2 := Nat.pow_succ _ _
  have oddA : (x-y+1)%2 = 1 := by omega
  have g2 : Nat.gcd (x-y+1) 2 = 1 := by
    calc Nat.gcd (x-y+1) 2 = Nat.gcd 2 (x-y+1) := Nat.gcd_comm _ _
         _ = Nat.gcd ((x-y+1)%2) 2 := Nat.gcd_rec _ _
         _ = 1 := by rw [oddA] <;> decide
  have gp := Nat.gcd_pow_right_of_gcd_eq_one (k := j+2) g2
  have diff : (x+y+1)-(x-y+1) = 2^(j+2) := by
    rw [show j+2 = (j+1)+1 by omega, Nat.pow_succ]
    change (x+y+1)-(x-y+1) = y*2
    omega
  simp only [A, Braw, show (2*j+1+1)/2 = j+1 by omega]
  change Nat.gcd (x-y+1) (x+y+1) = 1
  apply Nat.gcd_eq_one_iff.mpr
  intro d da db
  have dd := Nat.dvd_sub db da
  rw [diff] at dd
  exact (Nat.gcd_eq_one_iff.mp gp) d da dd

theorem normalized_coprime (j : Nat) (h5 : 5 ∣ Braw (2*j+1)) :
    Nat.gcd (A (2*j+1)) (B (2*j+1)) = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d da db
  exact (Nat.gcd_eq_one_iff.mp (split_coprime j)) d da
    (Nat.dvd_trans db (Nat.div_dvd_of_dvd h5))

end BinaryResidualFactors
