module
prelude
public import WitegFractionRat
public import Init.Data.Int.Lemmas
public import Init.ByCases
public import Init.Omega

@[expose] public section
namespace WitegForest.Fraction

/-- The denominator and numerator stored for the unresolved terminal product
in makeConfig. -/
def tailMultiplier (tail : Fraction) : Fraction := ⟨tail.den, tail.den - tail.num⟩

theorem tailMultiplier_value {tail : Fraction} (small : tail.lt one = true) :
    0 < (tailMultiplier tail).den ∧
      value (tailMultiplier tail) = (1 - value tail)⁻¹ := by
  have h : tail.num < tail.den := by simpa [lt,one] using small
  have hd : (tail.den : Int) ≠ 0 := by omega
  have diff : ((tail.den-tail.num : Nat) : Int) = (tail.den : Int) - tail.num :=
    Int.ofNat_sub (Nat.le_of_lt h)
  have unit : (1 : Rat) = Rat.divInt 1 1 := by decide +kernel
  have rem : (1 : Rat) - value tail = Rat.divInt (tail.den-tail.num : Int) tail.den := by
    rw [unit,value,← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ (by decide) hd]
    simp only [Int.one_mul, Int.mul_one]
  refine ⟨by change 0 < tail.den-tail.num; omega, ?_⟩
  rw [rem, Rat.inv_divInt]
  change mkRat (tail.den : Int) (tail.den-tail.num) =
    Rat.divInt tail.den ((tail.den : Int)-tail.num)
  rw [← diff, Rat.divInt_ofNat]

end WitegForest.Fraction
