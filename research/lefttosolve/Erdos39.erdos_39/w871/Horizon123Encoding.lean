module
prelude
public import BoundedSidonAssembly
public import Init.ByCases
public import Init.Omega
public import Init.Data.Int.Pow

public section

namespace Erdos39.Horizon123Encoding

open BoundedDyadicCodec

theorem parameters : base 123 = 491 ∧ shift 123 = 123 := by decide

/-- The bounded coding preserves cardinality on its positive source domain. -/
theorem encode_injective {J x y : Nat} (hJ : 0<J) (hx : 0<x) (hy : 0<y)
    (hX : x.log2≤J) (hY : y.log2≤J) (he : encode J x=encode J y) : x=y := by
  have h := decode hJ hx hx hy hy hX hX hY hY (by rw [he])
  omega

/-- Every encoded dyadic block lies in the corresponding block dilated by 491. -/
theorem coded_band {x : Nat} (hx : 0<x) (hX : x.log2≤123) :
    491*2^x.log2 ≤ encode 123 x ∧ encode 123 x < 491*2^(x.log2+1) := by
  have h₁ := Nat.log2_self_le (show x≠0 by omega)
  have h₂ := Nat.lt_log2_self (n:=x)
  have hlow := Nat.mul_le_mul_left 491 h₁
  have hhigh := Nat.mul_le_mul_left 491 (show x+1 ≤ 2^(x.log2+1) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hhigh
  have hbound : digit 123 x.log2 ≤ 245 := by
    unfold digit
    rw [parameters.2]
    by_cases h : x.log2%2=0 <;> simp only [h, if_true, if_false] <;> omega
  unfold encode
  rw [parameters.1]
  omega

end Erdos39.Horizon123Encoding
