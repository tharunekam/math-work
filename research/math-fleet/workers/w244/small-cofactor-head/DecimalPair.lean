import PairBound
import Mathlib.Data.Nat.Digits.Defs

namespace A093811.SmallCofactor
namespace DecimalPair

private def weight (n : Nat) := (Nat.digits 10 n).prod

private theorem weight_zero : weight 0 = 1 := rfl

private theorem weight_step (n : Nat) (hn : 0 < n) :
    weight n = n%10 * weight (n/10) := by
  unfold weight
  rw [Nat.digits_of_two_le_of_pos (by decide : 2≤10) hn, List.prod_cons]

/-- Digit products of the two largest complementary divisors of an even n.
The original record endpoint n=10^(k+2)−2 is excluded. -/
theorem even_pair (k n : Nat) (he : n%2=0) (hn : n<10^(k+2)-2) :
    (Nat.digits 10 n).prod + (Nat.digits 10 (n/2)).prod ≤ 88 * 9^k := by
  have e : 2*(n/2)=n := by omega
  have b := DominantPair.pair_decimal weight weight_zero weight_step k (n/2) (by simpa only [e] using hn)
  rw [e] at b
  exact b

/-- If 4 divides n, the loss in the last digit improves the coefficient. -/
theorem multiple_four_pair (k n : Nat) (he : n%4=0) (hn : n<10^(k+2)) :
    (Nat.digits 10 n).prod + (Nat.digits 10 (n/2)).prod ≤ 86 * 9^k := by
  have e : 4*(n/4)=n := by omega
  have half : 2*(n/4)=n/2 := by omega
  have b := DominantPair.pair_four_decimal weight weight_zero weight_step k (n/4) (by simpa only [e] using hn)
  rw [e, half] at b
  exact b

#print axioms even_pair
#print axioms multiple_four_pair

end DecimalPair
end A093811.SmallCofactor
