import Mathlib

namespace W9061577.UniformFlex

open Polynomial

def slope {R : Type*} [CommRing R] (A t : R) : R :=
  (t-A)*(t^4+4*t+2*A*(t^3+1))^2 - 54*210768^2*t^3*(t^3+2)

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

private def mark5 (x : ZMod 5) : Bool := ([1, 4] : List Nat).contains x.val
private theorem local5 : ∀ a : ZMod 5, mark5 a = true → ∀ t : ZMod 5, slope (6*a^2-2) t ≠ 0 := by decide

private def mark7 (x : ZMod 7) : Bool := ([0, 3, 4] : List Nat).contains x.val
private theorem local7 : ∀ a : ZMod 7, mark7 a = true → ∀ t : ZMod 7, slope (6*a^2-2) t ≠ 0 := by decide

private def mark11 (x : ZMod 11) : Bool := ([3, 4, 5, 6, 7, 8] : List Nat).contains x.val
private theorem local11 : ∀ a : ZMod 11, mark11 a = true → ∀ t : ZMod 11, slope (6*a^2-2) t ≠ 0 := by decide

private def mark17 (x : ZMod 17) : Bool := ([1, 3, 7, 10, 14, 16] : List Nat).contains x.val
private theorem local17 : ∀ a : ZMod 17, mark17 a = true → ∀ t : ZMod 17, slope (6*a^2-2) t ≠ 0 := by decide

private def mark19 (x : ZMod 19) : Bool := ([2, 3, 7, 8, 11, 12, 16, 17] : List Nat).contains x.val
private theorem local19 : ∀ a : ZMod 19, mark19 a = true → ∀ t : ZMod 19, slope (6*a^2-2) t ≠ 0 := by decide

private def mark23 (x : ZMod 23) : Bool := ([0] : List Nat).contains x.val
private theorem local23 : ∀ a : ZMod 23, mark23 a = true → ∀ t : ZMod 23, slope (6*a^2-2) t ≠ 0 := by decide

private def mark29 (x : ZMod 29) : Bool := ([0, 3, 4, 11, 23, 26] : List Nat).contains x.val
private theorem local29 : ∀ a : ZMod 29, mark29 a = true → ∀ t : ZMod 29, slope (6*a^2-2) t ≠ 0 := by decide

private def mark31 (x : ZMod 31) : Bool := ([29] : List Nat).contains x.val
private theorem local31 : ∀ a : ZMod 31, mark31 a = true → ∀ t : ZMod 31, slope (6*a^2-2) t ≠ 0 := by decide

private def mark37 (x : ZMod 37) : Bool := ([6] : List Nat).contains x.val
private theorem local37 : ∀ a : ZMod 37, mark37 a = true → ∀ t : ZMod 37, slope (6*a^2-2) t ≠ 0 := by decide

private def mark41 (x : ZMod 41) : Bool := ([0, 3, 30, 34] : List Nat).contains x.val
private theorem local41 : ∀ a : ZMod 41, mark41 a = true → ∀ t : ZMod 41, slope (6*a^2-2) t ≠ 0 := by decide

private def mark43 (x : ZMod 43) : Bool := ([5, 11, 12, 21, 22, 27] : List Nat).contains x.val
private theorem local43 : ∀ a : ZMod 43, mark43 a = true → ∀ t : ZMod 43, slope (6*a^2-2) t ≠ 0 := by decide

private def mark47 (x : ZMod 47) : Bool := ([45] : List Nat).contains x.val
private theorem local47 : ∀ a : ZMod 47, mark47 a = true → ∀ t : ZMod 47, slope (6*a^2-2) t ≠ 0 := by decide

private def mark53 (x : ZMod 53) : Bool := ([30, 45] : List Nat).contains x.val
private theorem local53 : ∀ a : ZMod 53, mark53 a = true → ∀ t : ZMod 53, slope (6*a^2-2) t ≠ 0 := by decide

private def mark59 (x : ZMod 59) : Bool := ([13, 41] : List Nat).contains x.val
private theorem local59 : ∀ a : ZMod 59, mark59 a = true → ∀ t : ZMod 59, slope (6*a^2-2) t ≠ 0 := by decide

private def mark61 (x : ZMod 61) : Bool := ([10] : List Nat).contains x.val
private theorem local61 : ∀ a : ZMod 61, mark61 a = true → ∀ t : ZMod 61, slope (6*a^2-2) t ≠ 0 := by decide

private def mark67 (x : ZMod 67) : Bool := ([14] : List Nat).contains x.val
private theorem local67 : ∀ a : ZMod 67, mark67 a = true → ∀ t : ZMod 67, slope (6*a^2-2) t ≠ 0 := by decide

private def mark71 (x : ZMod 71) : Bool := ([25, 57] : List Nat).contains x.val
private theorem local71 : ∀ a : ZMod 71, mark71 a = true → ∀ t : ZMod 71, slope (6*a^2-2) t ≠ 0 := by decide

private theorem cover : ∀ r : Fin 701, (mark5 ((r.val : Nat) : ZMod 5) || (mark7 ((r.val : Nat) : ZMod 7) || (mark11 ((r.val : Nat) : ZMod 11) || (mark17 ((r.val : Nat) : ZMod 17) || (mark19 ((r.val : Nat) : ZMod 19) || (mark23 ((r.val : Nat) : ZMod 23) || (mark29 ((r.val : Nat) : ZMod 29) || (mark31 ((r.val : Nat) : ZMod 31) || (mark37 ((r.val : Nat) : ZMod 37) || (mark41 ((r.val : Nat) : ZMod 41) || (mark43 ((r.val : Nat) : ZMod 43) || (mark47 ((r.val : Nat) : ZMod 47) || (mark53 ((r.val : Nat) : ZMod 53) || (mark59 ((r.val : Nat) : ZMod 59) || (mark61 ((r.val : Nat) : ZMod 61) || (mark67 ((r.val : Nat) : ZMod 67) || mark71 ((r.val : Nat) : ZMod 71))))))))))))))))) = true := by decide

private theorem lift_rejection (p : Nat) [NeZero p] (r : Nat) (t : ℤ)
    (block : slope (6*(r : ZMod p)^2-2) (t : ZMod p) ≠ 0) :
    slope (6*(r : ℤ)^2-2) t ≠ 0 := by
  intro h
  apply block
  have hm := congrArg (Int.castRingHom (ZMod p)) h
  unfold slope at hm ⊢
  push_cast at hm
  norm_num at hm ⊢
  exact hm

private theorem small (r : ℕ) (hr : r ≤ 700) (t : ℤ) :
    slope (6*(r : ℤ)^2-2) t ≠ 0 := by
  have h := cover ⟨r, by omega⟩
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact lift_rejection 5 r t (local5 _ h _)
  · exact lift_rejection 7 r t (local7 _ h _)
  · exact lift_rejection 11 r t (local11 _ h _)
  · exact lift_rejection 17 r t (local17 _ h _)
  · exact lift_rejection 19 r t (local19 _ h _)
  · exact lift_rejection 23 r t (local23 _ h _)
  · exact lift_rejection 29 r t (local29 _ h _)
  · exact lift_rejection 31 r t (local31 _ h _)
  · exact lift_rejection 37 r t (local37 _ h _)
  · exact lift_rejection 41 r t (local41 _ h _)
  · exact lift_rejection 43 r t (local43 _ h _)
  · exact lift_rejection 47 r t (local47 _ h _)
  · exact lift_rejection 53 r t (local53 _ h _)
  · exact lift_rejection 59 r t (local59 _ h _)
  · exact lift_rejection 61 r t (local61 _ h _)
  · exact lift_rejection 67 r t (local67 _ h _)
  · exact lift_rejection 71 r t (local71 _ h _)

private theorem large (A t : ℤ) (hA : 2739984 ≤ A) (hA6 : A % 6 = 4) :
    slope A t ≠ 0 := by
  intro h
  let B := t^4+4*t+2*A*(t^3+1)
  have eqn : (t-A)*B^2 = 54*210768^2*t^3*(t^3+2) := by
    change (t-A)*B^2 - 54*210768^2*t^3*(t^3+2) = 0 at h
    linarith
  have ht : 1 ≤ t := by
    by_contra! bad
    by_cases hz : t = 0
    · subst t
      simp [B] at eqn
      nlinarith [sq_pos_of_pos (show (0 : ℤ) < 2*A by omega)]
    by_cases hm : t = -1
    · subst t
      norm_num [B] at eqn
      omega
    have ht2 : t ≤ -2 := by omega
    have lhs : (t-A)*B^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)
    have cube : t^3 ≤ -8 := by nlinarith [pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) (show (2:ℤ) ≤ -t by omega) 3]
    have rhs : 0 < (54*210768^2:ℤ)*t^3*(t^3+2) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by omega)) (by omega)
    omega
  have htpos : 0 < t := by omega
  have hc : 0 < t^3 := pow_pos htpos 3
  have hb : t^4 ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ t^3+1 by omega)]
  have hd : 1 ≤ t-A := by
    by_contra! bad
    have lhs : (t-A)*B^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)
    have rhs : 0 < (54*210768^2:ℤ)*t^3*(t^3+2) := by positivity
    omega
  have h8 : t^8 ≤ 162*210768^2*t^6 := calc
    t^8 = (t^4)^2 := by ring
    _ ≤ B^2 := pow_le_pow_left₀ (by positivity) hb 2
    _ ≤ (t-A)*B^2 := by nlinarith [mul_nonneg (show 0 ≤ t-A-1 by omega) (sq_nonneg B)]
    _ = 54*210768^2*t^3*(t^3+2) := eqn
    _ ≤ 162*210768^2*t^6 := by nlinarith [mul_nonneg (show 0 ≤ t^3 by omega) (show 0 ≤ t^3-1 by omega)]
  have h2 : t^2 ≤ (162*210768^2:ℤ) := by
    apply (mul_le_mul_iff_left₀ (pow_pos htpos 6)).mp
    nlinarith only [h8]
  nlinarith [mul_nonneg (show 0 ≤ t-2739984 by omega) (show 0 ≤ t+2739984 by omega)]

theorem integer_slope (r t : ℤ) : slope (6*r^2-2) t ≠ 0 := by
  have hs : (r.natAbs : ℤ)^2 = r^2 := by simp [sq_abs]
  by_cases hr : r.natAbs ≤ 700
  · simpa [hs] using small r.natAbs hr t
  · apply large
    · have hd : 701 ≤ (r.natAbs : ℤ) := by omega
      nlinarith [mul_nonneg (show 0 ≤ (r.natAbs : ℤ)-701 by omega) (show 0 ≤ (r.natAbs : ℤ)+701 by omega)]
    · omega

theorem rational_slope (r : ℤ) (t : ℚ) : slope (6*(r : ℚ)^2-2) t ≠ 0 := by
  intro h
  let a : ℤ := 6*r^2-2
  let P : Polynomial ℤ := (X-C a)*(X^4+4*X+2*C a*(X^3+1))^2 -
    54*210768^2*X^3*(X^3+2)
  have hm : P.Monic := by dsimp [P]; monicity!
  have he : aeval t P = 0 := by
    norm_num [P, a, slope, map_ofNat] at h ⊢
    exact h
  obtain ⟨t', ht', _⟩ := exists_integer_of_is_root_of_monic hm he
  change t = (t' : ℚ) at ht'
  rw [ht'] at h
  apply integer_slope r t'
  apply (Int.cast_injective (α := ℚ))
  unfold slope at h ⊢
  push_cast
  norm_num at h ⊢
  exact h

theorem no_rational_triple_contact (r : ℤ) (j z t : ℚ)
    (curve : 2*j^3+z^3+(6*(r:ℚ)^2-2)*j-z=210768)
    (tangent : 6*j^2+(6*(r:ℚ)^2-2)+(3*z^2-1)*t=0)
    (contact : 6*j+3*z*t^2=0) : False := by
  let A : ℚ := 6*(r:ℚ)^2-2
  change 2*j^3+z^3+A*j-z=210768 at curve
  change 6*j^2+A+(3*z^2-1)*t=0 at tangent
  have hj : j= -(z*t^2)/2 := by linarith only [contact]
  rw [hj] at curve tangent
  have cub : (t^3+2)*(z^3*(t^3+1)-z)=2*210768 :=
    by linear_combination 2*curve + (z*t^2)*tangent
  have tan : 3*z^2*t*(t^3+2)=2*(t-A) := by linear_combination 2*tangent
  let B := t^4+4*t+2*A*(t^3+1)
  have zp : z*B= -(6*210768*t) := by
    dsimp [B]
    linear_combination -(3*t)*cub + (z*(t^3+1))*tan
  apply rational_slope r t
  change (t-A)*B^2-54*210768^2*t^3*(t^3+2)=0
  linear_combination -(B^2/2)*tan + (3*t*(t^3+2)*(z*B-6*210768*t)/2)*zp

end W9061577.UniformFlex
