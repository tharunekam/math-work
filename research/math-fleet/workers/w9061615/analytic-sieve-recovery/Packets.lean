import ChebyshevRatio
import Mathlib.Data.Nat.Choose.Vandermonde

/-! A fixed transfer of 32 selections sharpens the five-factor Chebyshev ratio. -/
namespace Fleet687.ChebyshevStep

open Finset Finset.Nat

private theorem choose_separate (n m k l : ℕ) :
    n.choose k * m.choose l ≤ (n+m).choose (k+l) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => n.choose ij.1 * m.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (k,l) ∈ antidiagonal (k+l) by simp)

theorem choose_32_packets (m : ℕ) : (Nat.choose 192 32)^m ≤ (192*m).choose (32*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (choose_separate (192*m) 192 (32*m) 32)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1280 in
private theorem packet_cost : (2:ℕ)^640*3^480 ≤ (Nat.choose 192 32)*2^1280 := by
  let c : ℕ := 2861517736436550142707282052072092546
  have integer : Nat.choose 192 32 = c := by
    apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos 32) (Nat.factorial_pos 160))
    rw [←Nat.mul_assoc, ←Nat.mul_assoc]
    have ratio := Nat.choose_mul_factorial_mul_factorial (by decide : 32≤192)
    calc
      _ = Nat.factorial 192 := ratio
      _ = _ := by decide
  rw [integer]
  decide

theorem ratio_32_packets (m : ℕ) :
    (30*(32*m)).choose (15*(32*m)) * (15*(32*m)).choose (10*(32*m)) ≤
      (6*(32*m)).choose (32*m)*2^(1280*m) := by
  let N := 32*m
  let A := (30*N).choose (15*N)
  let B := (15*N).choose (10*N)
  let C := (6*N).choose N
  have first : A ≤ 2^(30*N) := by
    simpa only [one_pow,mul_one] using choose_weight (30*N) (15*N) 1 (by omega)
  have second : B*2^(10*N) ≤ 3^(15*N) := choose_weight _ _ _ (by omega)
  have lower : (Nat.choose 192 32)^m ≤ C := by
    dsimp only [C,N]
    rw [show 6*(32*m)=192*m by omega]
    exact choose_32_packets m
  have pack : (2^640*3^480)^m ≤ C*2^(1280*m) := by
    calc
      _ ≤ ((Nat.choose 192 32)*2^1280)^m := Nat.pow_le_pow_left packet_cost m
      _ = (Nat.choose 192 32)^m * 2^(1280*m) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ lower
  change A*B ≤ C*2^(1280*m)
  apply (Nat.mul_le_mul_right_iff (by positivity : 0<2^(10*N))).mp
  calc
    _ = A*(B*2^(10*N)) := Nat.mul_assoc ..
    _ ≤ 2^(30*N)*3^(15*N) := Nat.mul_le_mul first second
    _ = (2^(640*m)*3^(480*m))*2^(10*N) := by
      rw [show 30*N=640*m+10*N by dsimp only [N]; omega,
          show 15*N=480*m by dsimp only [N]; omega, pow_add]
      ring
    _ = (2^640*3^480)^m*2^(10*N) := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ pack

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.choose_32_packets
#print axioms Fleet687.ChebyshevStep.ratio_32_packets
