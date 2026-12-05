module
prelude
public import SquarePrimeBounds
public import SquarePrimeSubset
public import BitFactors
import Init.ByCases
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem marks_factorization {p : Nat} (h : primes.testBit p = true) :
    ∀ a b : Nat, a*b=p → a=1 ∨ b=1 := by
  by_cases two : 2=p
  · subst p
    apply Bits.unit_factor_of_mark (P:=4) (B:=2) (qs:=2)
    all_goals decide
  · have e := congrArg (fun v : Nat => v.testBit p) contained
    have main : Bits.Cert65535.P.testBit p = true := by
      simpa only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,h,
        decide_eq_false two,Bool.or_false,Bool.true_and] using e
    exact Bits.unit_factor_of_mark (marks_small h).1 (by decide : 65535<256^2)
      Bits.Cert65535.checked_factors (Nat.le_trans (marks_small h).2 (by decide)) main


end A154258.SquareProgression
#print axioms A154258.SquareProgression.marks_factorization
