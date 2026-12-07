import RamseyForcedOffDiagonal

namespace Erdos77Traces

open SimpleGraph

/-- The already-verified first-moment estimate provides linearly many
available pins in a neighborhood of diagonal size. -/
theorem explicit_pin_budget (k m : ℕ) (hk : 256≤k) (pos : 0<m) (size : m≤k/32+1) :
    classicalRamsey m (k+1)≤diagonalRamsey k-1 := by
  let q := k/32
  have positive : 0<k.choose q := Nat.choose_pos (Nat.div_le_self _ _)
  have cost := small_cost hk
  change k.choose q*(k+q).choose q<diagonalRamsey k at cost
  have mult : (k+q).choose q≤k.choose q*(k+q).choose q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((k+q).choose q)
      (show 1≤k.choose q by omega)
  have bound := Erdos77Rules.classicalRamsey_choose (m-1) k
  rw [show m-1+1=m by omega] at bound
  have rows : (m-1+k).choose (m-1)≤(k+q).choose q := by
    calc
      _ = (m-1+k).choose k := Nat.choose_symm_add
      _ ≤ (k+q).choose k := Nat.choose_le_choose _ (by dsimp [q]; omega)
      _ = _ := Nat.choose_symm_add
  have finish := (bound.trans rows).trans mult
  omega

/-- A canonical cross-scale inequality with only diagonal growth and
integer pin parameters as hypotheses. -/
theorem forced_off_diagonal_from_jump (k m d s : ℕ) (hk : 256≤k)
    (pm : 0<m) (wide : m≤k/32+1) (dm : d≤m) (sr : s+1≤k)
    (jump : 2*diagonalRamsey k≤diagonalRamsey (k+1)) :
    ((diagonalRamsey (k+1)-2)/2-m)*(d.choose (s+1)+(m-d)*d.choose s)≤
      m.choose (s+1)*(classicalRamsey (k-(s+1)) (k+1)-1)+(m*(diagonalRamsey k-1))*d.choose s := by
  apply actual_jump_forces_off_diagonal k m d s (by omega) dm sr
  have pins := explicit_pin_budget k m hk pm wide
  omega

/-- On every genuine fourfold step beyond 992, both the two- and the
three-step off-diagonal numbers must remain quantitatively large. -/
theorem fourfold_forces_second_third (k : ℕ) (hk : 992≤k)
    (jump : 4*diagonalRamsey k≤diagonalRamsey (k+1)) :
    15*(diagonalRamsey k-1)≤31*(classicalRamsey (k-2) (k+1)-1)+752 ∧
    7*(diagonalRamsey k-1)≤31*(classicalRamsey (k-3) (k+1)-1)+496 := by
  have second := forced_off_diagonal_from_jump k 32 16 1 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have third := forced_off_diagonal_from_jump k 32 16 2 (by omega) (by decide)
    (by omega) (by decide) (by omega) (by omega)
  have c16_1 : (16:ℕ).choose 1=16 := by decide
  have c16_2 : (16:ℕ).choose 2=120 := by decide
  have c16_3 : (16:ℕ).choose 3=560 := by decide
  have c32_2 : (32:ℕ).choose 2=496 := by decide
  have c32_3 : (32:ℕ).choose 3=4960 := by decide
  change ((diagonalRamsey (k+1)-2)/2-32)*((16:ℕ).choose 2+16*(16:ℕ).choose 1)≤
    (32:ℕ).choose 2*(classicalRamsey (k-2) (k+1)-1)+(32*(diagonalRamsey k-1))*(16:ℕ).choose 1 at second
  change ((diagonalRamsey (k+1)-2)/2-32)*((16:ℕ).choose 3+16*(16:ℕ).choose 2)≤
    (32:ℕ).choose 3*(classicalRamsey (k-3) (k+1)-1)+(32*(diagonalRamsey k-1))*(16:ℕ).choose 2 at third
  rw [c16_2,c16_1,c32_2] at second
  rw [c16_3,c16_2,c32_3] at third
  constructor <;> omega

end Erdos77Traces

#print axioms Erdos77Traces.explicit_pin_budget
#print axioms Erdos77Traces.forced_off_diagonal_from_jump
#print axioms Erdos77Traces.fourfold_forces_second_third
