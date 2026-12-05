module
prelude
public import ThreeHalvesZero

@[expose] public section
namespace Erdos41.ThreeHalvesGrowth
open ThreeHalvesZero

theorem even_exponent (k : Nat) : 2^k≤floorValue (2*k) := by
  unfold floorValue
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<2))).mpr
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private theorem large (j : Nat) : 4*(8+j)+6<2^(8+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 4*(8+j+1)+6<2^((8+j)+1)
    rw [Nat.pow_succ]
    omega

/-- No cubic bound on the enumeration of this explicit infinite B₃ set
can hold even after an arbitrary finite starting offset. -/
theorem escapes (C start : Nat) :
    ∃ n, start≤n ∧ C*(n+1)^3<floorValue n := by
  let m := 8+(C+start)
  have grow : 4*m+6<2^m := large (C+start)
  have cm : C≤m := by dsimp [m]; omega
  have sm : start≤m := by dsimp [m]; omega
  let n := 2*2^m
  have rank : n+1≤2^(m+2) := by
    dsimp [n]
    rw [Nat.pow_add (2:Nat) m 2]
    omega
  have upper : C*(n+1)^3≤2^(4*m+6) := by
    calc
      _ ≤ 2^m*(2^(m+2))^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left rank 3)
      _ = 2^(m+(m+2)*3) := by rw [Nat.pow_add (2:Nat) m ((m+2)*3),Nat.pow_mul (2:Nat) (m+2) 3]
      _ = _ := by congr 1 <;> omega
  have strict : 2^(4*m+6)<2^(2^m) := Nat.pow_lt_pow_right (by decide : 1<2) grow
  refine ⟨n,by dsimp [n]; omega,?_⟩
  exact Nat.lt_of_le_of_lt upper (Nat.lt_of_lt_of_le strict (even_exponent (2^m)))

end Erdos41.ThreeHalvesGrowth
#print axioms Erdos41.ThreeHalvesGrowth.escapes
