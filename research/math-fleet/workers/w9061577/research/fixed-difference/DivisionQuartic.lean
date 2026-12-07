import Mathlib

namespace W9061577.ThreeIsogeny

open Polynomial

-- The monic third-division polynomial for y²=x³+6Ax−2A³−27N²+4.
def division {R : Type*} [CommRing R] (A x : R) : R :=
  x^4+12*A*x^2+(16-8*A^3-108*210768^2)*x-12*A^2

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

private def mark5 (x : ZMod 5) : Bool := ([0,2,3] : List Nat).contains x.val
private theorem local5 : ∀ a : ZMod 5, mark5 a = true →
    ∀ x : ZMod 5, division (6*a^2-2) x ≠ 0 := by decide

private def mark11 (x : ZMod 11) : Bool := ([0,1,10] : List Nat).contains x.val
private theorem local11 : ∀ a : ZMod 11, mark11 a = true →
    ∀ x : ZMod 11, division (6*a^2-2) x ≠ 0 := by decide

private def mark13 (x : ZMod 13) : Bool := ([1,2,4,5,6,7,8,9,11,12] : List Nat).contains x.val
private theorem local13 : ∀ a : ZMod 13, mark13 a = true →
    ∀ x : ZMod 13, division (6*a^2-2) x ≠ 0 := by decide

private def mark17 (x : ZMod 17) : Bool := ([0,4,5,6,9,12,13] : List Nat).contains x.val
private theorem local17 : ∀ a : ZMod 17, mark17 a = true →
    ∀ x : ZMod 17, division (6*a^2-2) x ≠ 0 := by decide

private def mark19 (x : ZMod 19) : Bool := ([4,14,15] : List Nat).contains x.val
private theorem local19 : ∀ a : ZMod 19, mark19 a = true →
    ∀ x : ZMod 19, division (6*a^2-2) x ≠ 0 := by decide

private def mark23 (x : ZMod 23) : Bool := ([3,4,8,9,12,16] : List Nat).contains x.val
private theorem local23 : ∀ a : ZMod 23, mark23 a = true →
    ∀ x : ZMod 23, division (6*a^2-2) x ≠ 0 := by decide

private def mark41 (x : ZMod 41) : Bool := ([36] : List Nat).contains x.val
private theorem local41 : ∀ a : ZMod 41, mark41 a = true →
    ∀ x : ZMod 41, division (6*a^2-2) x ≠ 0 := by decide

private theorem cover : ∀ r : Fin 401, (mark5 (r.val : ZMod 5) || (mark11 (r.val : ZMod 11) || (mark13 (r.val : ZMod 13) || (mark17 (r.val : ZMod 17) || (mark19 (r.val : ZMod 19) || (mark23 (r.val : ZMod 23) || mark41 (r.val : ZMod 41))))))) = true := by decide

private theorem lift_rejection (p : Nat) [NeZero p] (r : Nat) (x : ℤ)
    (block : division (6*(r : ZMod p)^2-2) (x : ZMod p) ≠ 0) :
    division (6*(r : ℤ)^2-2) x ≠ 0 := by
  intro h
  apply block
  have hm := congrArg (Int.castRingHom (ZMod p)) h
  norm_num [division] at hm ⊢
  exact hm

private theorem small (r : ℕ) (hr : r ≤ 400) (x : ℤ) :
    division (6*(r : ℤ)^2-2) x ≠ 0 := by
  have h := cover ⟨r, by omega⟩
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · exact lift_rejection 5 r x (local5 _ h _)
  · exact lift_rejection 11 r x (local11 _ h _)
  · exact lift_rejection 13 r x (local13 _ h _)
  · exact lift_rejection 17 r x (local17 _ h _)
  · exact lift_rejection 19 r x (local19 _ h _)
  · exact lift_rejection 23 r x (local23 _ h _)
  · exact lift_rejection 41 r x (local41 _ h _)

private theorem large (A x : ℤ) (hA : 843076 ≤ A) : division A x ≠ 0 := by
  intro root
  let g := fun u : ℤ => u^3+12*A*u+16-8*A^3-108*210768^2
  have evalg (u : ℤ) : division A u = u*g u-12*A^2 := by unfold division g; ring
  have hG : x*g x = 12*A^2 := by rw [evalg] at root; linarith
  have hApos : 0 < A := by omega
  have hAsq : 0 < A^2 := sq_pos_of_pos hApos
  have hA3 : 12*A^2 ≤ 8*A^3 := by nlinarith [mul_nonneg (sq_nonneg A) (show 0 ≤ 8*A-12 by omega)]
  have hx : 0 < x := by
    by_contra! h
    by_cases h0 : x = 0
    · subst x
      simp at hG
      nlinarith
    have coeff : 0 ≤ 8*A^3+108*210768^2-16 := by nlinarith
    have above := mul_nonneg (show 0 ≤ -x-1 by omega) coeff
    have square := mul_nonneg (show 0 ≤ 12*A by omega) (sq_nonneg x)
    unfold division at root
    nlinarith only [above,square,hA3,sq_nonneg (x^2),root]
  have gx : 0 < g x := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hn]
  have monotone (u v : ℤ) (hu : 0 ≤ u) (huv : u ≤ v) : g u ≤ g v := by
    dsimp [g]
    nlinarith [pow_le_pow_left₀ hu huv 3, mul_nonneg hApos.le (show 0 ≤ v-u by omega)]
  have lower : division A (2*A-2) < 0 := by
    have eq : division A (2*A-2) = -12*A^2-(216*210768^2-16)*(A-1) := by unfold division; ring
    rw [eq]
    nlinarith
  have upper : 0 < division A (2*A-1) := by
    have eq : division A (2*A-1) = 24*A^3-36*A^2+(36-216*210768^2)*A+108*210768^2-15 := by unfold division; ring
    rw [eq]
    have cubic := mul_nonneg (sq_nonneg A) (show 0 ≤ 9*A-36 by omega)
    have sqbound : 216*210768^2 ≤ 15*A^2 := by
      nlinarith [mul_nonneg (show 0 ≤ A-4*210768 by omega) (show 0 ≤ A+4*210768 by omega)]
    nlinarith [mul_nonneg hApos.le (show 0 ≤ 15*A^2-216*210768^2 by omega)]
  by_cases low : x ≤ 2*A-2
  · have m := mul_le_mul low (monotone x (2*A-2) hx.le low) gx.le (by omega : 0 ≤ 2*A-2)
    rw [evalg] at lower
    linarith
  · have high : 2*A-1 ≤ x := by omega
    have gpositive : 0 < g (2*A-1) := by
      by_contra! hn
      rw [evalg] at upper
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*A-1 by omega) hn]
    have m := mul_le_mul high (monotone (2*A-1) x (by omega) high) gpositive.le hx.le
    rw [evalg] at upper
    linarith

theorem division_integer_nonroot (r x : ℤ) : division (6*r^2-2) x ≠ 0 := by
  have hs : (r.natAbs : ℤ)^2 = r^2 := by simp [sq_abs]
  by_cases hr : r.natAbs ≤ 400
  · simpa [hs] using small r.natAbs hr x
  · apply large
    have hd : 401 ≤ (r.natAbs : ℤ) := by omega
    nlinarith [mul_nonneg (show 0 ≤ (r.natAbs : ℤ)-401 by omega) (show 0 ≤ (r.natAbs : ℤ)+401 by omega)]

theorem division_rational_nonroot (r : ℤ) (x : ℚ) : division (6*(r : ℚ)^2-2) x ≠ 0 := by
  intro h
  let A : ℤ := 6*r^2-2
  let P : Polynomial ℤ := X^4+12*C A*X^2+(16-8*(C A)^3-108*210768^2)*X-12*(C A)^2
  have hm : P.Monic := by dsimp [P]; monicity!
  have he : aeval x P = 0 := by
    norm_num [P, A, division, map_ofNat] at h ⊢
    exact h
  obtain ⟨x', hx', _⟩ := exists_integer_of_is_root_of_monic hm he
  change x = (x' : ℚ) at hx'
  rw [hx'] at h
  apply division_integer_nonroot r x'
  apply (Int.cast_injective (α := ℚ))
  unfold division at h ⊢
  push_cast
  norm_num at h ⊢
  exact h

end W9061577.ThreeIsogeny
