prelude
import WitegFractionRat
import WitegBaseValue
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Mod

namespace WitegForest
open Fraction

private theorem nonnegative (x : Fraction) : 0 ≤ value x := by
  unfold value
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem factor_antitone {a b : Nat} (pa : 0 < a) (ord : a ≤ b) :
    value (factor b) ≤ value (factor a) := by
  apply Rat.not_lt.mp
  intro bad
  have lib := (value_lt (x:=factor a) (y:=factor b) pa (Nat.lt_of_lt_of_le pa ord)).mpr bad
  change decide ((a+1)*b < (b+1)*a) = true at lib
  simp only [decide_eq_true_eq,Nat.add_mul,Nat.one_mul,Nat.mul_comm b a] at lib
  omega

private theorem product_mono {a b A B : Rat} (l : a ≤ A) (r : b ≤ B) (b0 : 0 ≤ b) (A0 : 0 ≤ A) :
    a*b ≤ A*B :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right l b0) (Rat.mul_le_mul_of_nonneg_left r A0)

/-- The actual repeated-prime Euler factors are bounded by the base used in
the executable, at arbitrary true exponents satisfying the registered lower
bounds. This also covers equality at the endpoints of all three intervals. -/
theorem actual_repeated_le_base {w z e a f g : Nat} (mode : Mode)
    (hw : 0<w) (hz : 2^e ≤ z) (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    let u := 2^a
    let v := w^f
    let t := z^g
    value (⟨(u+1)*(v+1)*(t+1),u*v*t⟩ : Fraction) ≤ value (makeConfig w e mode).base := by
  have z0 := Nat.two_pow_pos e
  have x := factor_antitone (Nat.two_pow_pos 128) (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have y := factor_antitone (Nat.pow_pos hw) (Nat.pow_le_pow_right hw hf)
  have zz : (2^e)^2 ≤ z^g := Nat.le_trans (Nat.pow_le_pow_left hz 2)
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le z0 hz) hg)
  have t := factor_antitone (Nat.pow_pos z0) zz
  have xy := product_mono x y (nonnegative _) (nonnegative _)
  have xyz := product_mono xy t (nonnegative _)
    (Rat.mul_nonneg (nonnegative _) (nonnegative _))
  rw [base_value _ _ _ hw]
  simpa only [factor,value,Rat.mkRat_mul_mkRat,Int.natCast_mul] using xyz

end WitegForest
