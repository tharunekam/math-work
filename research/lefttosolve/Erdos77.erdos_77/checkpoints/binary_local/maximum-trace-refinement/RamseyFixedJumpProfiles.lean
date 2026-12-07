import RamseyExplicitPins

namespace Erdos77Traces

open SimpleGraph

/-- A finite index and explicit genuine off-diagonal thresholds for a 4-fold diagonal step. -/
theorem fourfold_fixed_profile (k : ℕ) (hk : 2432≤k)
    (jump : 4*diagonalRamsey k≤diagonalRamsey (k+1)) :
    49*(diagonalRamsey k-1)≤100*(classicalRamsey (k-2) (k+1)-1) ∧
    6*(diagonalRamsey k-1)≤25*(classicalRamsey (k-3) (k+1)-1) := by
  have power := Erdos77FirstMoment.two_pow_lt_diagonalRamsey 18 k (by omega) (by omega)
  change 262144<diagonalRamsey k at power
  have z2 := forced_off_diagonal_from_jump k 77 38 1 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have z3 := forced_off_diagonal_from_jump k 77 38 2 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have c38_1 : (38:ℕ).choose 1=38 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 1≤38)]
    decide
  have c38_2 : (38:ℕ).choose 2=703 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2≤38)]
    decide
  have c38_3 : (38:ℕ).choose 3=8436 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 3≤38)]
    decide
  have c77_2 : (77:ℕ).choose 2=2926 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2≤77)]
    decide
  have c77_3 : (77:ℕ).choose 3=73150 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 3≤77)]
    decide
  change ((diagonalRamsey (k+1)-2)/2-77)*((38:ℕ).choose 2+39*(38:ℕ).choose 1)≤
    (77:ℕ).choose 2*(classicalRamsey (k-2) (k+1)-1)+(77*(diagonalRamsey k-1))*(38:ℕ).choose 1 at z2
  rw [c38_2,c38_1,c77_2] at z2
  change ((diagonalRamsey (k+1)-2)/2-77)*((38:ℕ).choose 3+39*(38:ℕ).choose 2)≤
    (77:ℕ).choose 3*(classicalRamsey (k-3) (k+1)-1)+(77*(diagonalRamsey k-1))*(38:ℕ).choose 2 at z3
  rw [c38_3,c38_2,c77_3] at z3
  constructor <;> omega

/-- A finite index and explicit genuine off-diagonal thresholds for a 3-fold diagonal step. -/
theorem threefold_fixed_profile (k : ℕ) (hk : 1920≤k)
    (jump : 3*diagonalRamsey k≤diagonalRamsey (k+1)) :
    4*(diagonalRamsey k-1)≤25*(classicalRamsey (k-2) (k+1)-1) ∧
    (diagonalRamsey k-1)≤20*(classicalRamsey (k-3) (k+1)-1) := by
  have power := Erdos77FirstMoment.two_pow_lt_diagonalRamsey 18 k (by omega) (by omega)
  change 262144<diagonalRamsey k at power
  have z2 := forced_off_diagonal_from_jump k 61 20 1 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have z3 := forced_off_diagonal_from_jump k 61 20 2 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have c20_1 : (20:ℕ).choose 1=20 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 1≤20)]
    decide
  have c20_2 : (20:ℕ).choose 2=190 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2≤20)]
    decide
  have c20_3 : (20:ℕ).choose 3=1140 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 3≤20)]
    decide
  have c61_2 : (61:ℕ).choose 2=1830 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2≤61)]
    decide
  have c61_3 : (61:ℕ).choose 3=35990 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 3≤61)]
    decide
  change ((diagonalRamsey (k+1)-2)/2-61)*((20:ℕ).choose 2+41*(20:ℕ).choose 1)≤
    (61:ℕ).choose 2*(classicalRamsey (k-2) (k+1)-1)+(61*(diagonalRamsey k-1))*(20:ℕ).choose 1 at z2
  rw [c20_2,c20_1,c61_2] at z2
  change ((diagonalRamsey (k+1)-2)/2-61)*((20:ℕ).choose 3+41*(20:ℕ).choose 2)≤
    (61:ℕ).choose 3*(classicalRamsey (k-3) (k+1)-1)+(61*(diagonalRamsey k-1))*(20:ℕ).choose 2 at z3
  rw [c20_3,c20_2,c61_3] at z3
  constructor <;> omega

end Erdos77Traces

#print axioms Erdos77Traces.fourfold_fixed_profile
#print axioms Erdos77Traces.threefold_fixed_profile
