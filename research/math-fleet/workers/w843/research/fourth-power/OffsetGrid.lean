import Mathlib

/-! Choose an offset dyadic lattice whose final exponent is tightly pinned. -/
namespace Fleet687.Bonferroni

theorem choose_offset_grid (T : ℕ) (large : 2^21≤T) :
    ∃ m c : ℕ, 14≤m ∧ 162≤c ∧ c≤326 ∧
      19*T≤15*(c*2^m) ∧ 7*(c*2^m)≤9*T := by
  let m := T.log2-7
  let d := 2^m
  let c := (19*T)/(15*d)+1
  have hp : 0<d := by dsimp [d]; positivity
  have enough : 21≤T.log2 := by
    by_contra! bad
    have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : T.log2+1≤21)
    exact (not_lt_of_ge large) (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=T)) upper)
  have depth : 14≤m := by dsimp [m]; omega
  have low : 128*d≤T := by
    calc 128*d = 2^(7+m) := by rw [pow_add]; rfl
         _ = 2^T.log2 := congrArg (fun n : ℕ => 2^n) (by dsimp [m]; omega)
         _ ≤ T := Nat.log2_self_le (by omega)
  have high : T<256*d := by
    calc T < 2^(T.log2+1) := Nat.lt_log2_self
         _ = 2^(8+m) := congrArg (fun n : ℕ => 2^n) (by dsimp [m]; omega)
         _ = 256*d := by rw [pow_add]; rfl
  have div := Nat.mod_add_div (19*T) (15*d)
  have rem := Nat.mod_lt (19*T) (show 0<15*d by omega)
  have packed : 15*(c*d) = (15*d)*((19*T)/(15*d))+15*d := by
    dsimp [c]
    ring
  have floor : 19*T ≤ 15*(c*d) := by omega
  have ceiling : 15*(c*d) ≤ 19*T+15*d := by omega
  have smallest : 162≤c := by
    by_contra! small
    have h := Nat.mul_le_mul_right d (show c≤161 by omega)
    omega
  have biggest : c≤326 := by
    by_contra! big
    have h := Nat.mul_le_mul_right d (show 327≤c by omega)
    omega
  exact ⟨m,c,depth,smallest,biggest,floor,by change 7*(c*d)≤9*T; omega⟩

/-- Translate the lattice inequalities into exact natural power comparisons. -/
theorem offset_grid_scale (x m c : ℕ) (hx : 2≤x)
    (lo : 19*(x.log2+1)≤15*(c*2^m)) (hi : 7*(c*2^m)≤9*(x.log2+1)) :
    x^19 ≤ (2^(c*2^m))^15 ∧ (2^(c*2^m))^7 ≤ (2*x)^9 := by
  have low : x≤2^(x.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have high : 2^(x.log2+1)≤2*x := by
    rw [pow_succ]
    have h := Nat.log2_self_le (n:=x) (by omega)
    omega
  constructor
  · calc x^19 ≤ (2^(x.log2+1))^19 := Nat.pow_le_pow_left low 19
         _ = 2^(19*(x.log2+1)) := by rw [←pow_mul,Nat.mul_comm]
         _ ≤ 2^(15*(c*2^m)) := Nat.pow_le_pow_right (by decide) lo
         _ = _ := by rw [←pow_mul,Nat.mul_comm (c*2^m)]
  · calc (2^(c*2^m))^7 = 2^(7*(c*2^m)) := by rw [←pow_mul,Nat.mul_comm]
         _ ≤ 2^(9*(x.log2+1)) := Nat.pow_le_pow_right (by decide) hi
         _ = (2^(x.log2+1))^9 := by rw [←pow_mul,Nat.mul_comm (x.log2+1)]
         _ ≤ _ := Nat.pow_le_pow_left high 9

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.choose_offset_grid
#print axioms Fleet687.Bonferroni.offset_grid_scale
