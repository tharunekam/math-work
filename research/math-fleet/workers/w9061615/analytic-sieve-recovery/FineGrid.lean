import Mathlib

/-! Approximate a dyadic scale by a fine offset grid and raise the bounds to powers. -/

namespace Fleet687.Bonferroni

theorem fine_offset_grid (T : ℕ) (large : 2^40≤T) :
    ∃ m c : ℕ, 14 ≤ m ∧ 1024≤c ∧ c≤2048 ∧
      T≤65536*(c*2^m) ∧ 1024*(65536*(c*2^m))≤1025*T := by
  let m := T.log2-26
  let d := 2^m
  let c := T/(65536*d)+1
  have hp : 0<d := by dsimp [d]; positivity
  have enough : 40≤T.log2 := by
    by_contra! bad
    have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : T.log2+1≤40)
    exact (not_lt_of_ge large) (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=T)) upper)
  have depth : 14 ≤ m := by dsimp [m]; omega
  have low : 67108864*d≤T := by
    calc 67108864*d = 2^(26+m) := (pow_add (2 : ℕ) 26 m).symm
         _ = 2^T.log2 := congrArg (fun n : ℕ => 2^n) (by dsimp [m]; omega)
         _ ≤ T := Nat.log2_self_le (by omega)
  have high : T<134217728*d := by
    calc T < 2^(T.log2+1) := Nat.lt_log2_self
         _ = 2^(27+m) := congrArg (fun n : ℕ => 2^n) (by dsimp [m]; omega)
         _ = 134217728*d := pow_add (2 : ℕ) 27 m
  have div := Nat.mod_add_div T (65536*d)
  have rem := Nat.mod_lt T (show 0<65536*d by omega)
  have packed : 65536*(c*d) = (65536*d)*(T/(65536*d))+65536*d := by dsimp only [c]; ring
  have lo : T≤65536*(c*d) := by omega
  have hi : 65536*(c*d)≤T+65536*d := by omega
  have lower : 1024≤c := by
    by_contra! small
    have t := Nat.mul_le_mul_right d (show c≤1023 by omega)
    omega
  have upper : c≤2048 := by
    by_contra! big
    have t := Nat.mul_le_mul_right d (show 2049≤c by omega)
    omega
  exact ⟨m,c,depth,lower,upper,lo,by change 1024*(65536*(c*d))≤1025*T; omega⟩

set_option exponentiation.threshold 1025 in
theorem fine_grid_scale {x c m : ℕ} (hx : 0<x)
    (lo : x.log2+1≤65536*(c*2^m)) (hi : 1024*(65536*(c*2^m))≤1025*(x.log2+1)) :
    x≤2^(65536*(c*2^m)) ∧ ((2:ℕ)^(65536*(c*2^m)))^1024 ≤ (2*x)^1025 := by
  have lower := Nat.le_of_lt (Nat.lt_log2_self (n:=x))
  have upper : 2^(x.log2+1) ≤ 2*x := by
    rw [pow_succ]
    have h := Nat.log2_self_le (n:=x) (Nat.ne_of_gt hx)
    omega
  refine ⟨lower.trans (Nat.pow_le_pow_right (by decide) lo),?_⟩
  calc ((2:ℕ)^(65536*(c*2^m)))^1024 = 2^(1024*(65536*(c*2^m))) := by rw [←pow_mul,Nat.mul_comm _ 1024]
       _ ≤ 2^(1025*(x.log2+1)) := Nat.pow_le_pow_right (by decide) hi
       _ = (2^(x.log2+1))^1025 := by rw [←pow_mul,Nat.mul_comm (x.log2+1)]
       _ ≤ _ := Nat.pow_le_pow_left upper 1025

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fine_offset_grid
#print axioms Fleet687.Bonferroni.fine_grid_scale
