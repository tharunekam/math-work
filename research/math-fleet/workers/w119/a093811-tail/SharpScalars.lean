prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace A093811.SharpScalar

/-- The product of the decimal digits of a number occupying at most `fuel` places. -/
def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n = 0 then 1 else n % 10 * digitP fuel (n/10)

/-- Sum of the single digits strictly below the bound. -/
def digitSum : Nat → Nat
  | 0 => 0
  | r+1 => digitSum r + r

/-- Cumulative digit-product mass below `n`, including the empty digit product at zero. -/
def prefixMass : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else
      1 + 45 * prefixMass k (n/10) + digitSum (n%10) * digitP k (n/10)

/-- Integer closure of the three bounds in the large-decimal-width argument. -/
theorem large_scalar {L head middle tail total : Nat} (width : 8≤L)
    (headBound : head≤9^(L-3)*2076) (middleBound : 72*middle≤325*9^L)
    (tailBound : tail≤4193821) (split : head+(middle+tail)=total) :
    2*total<15*9^L := by
  have scale : (9:Nat)^L=729*9^(L-3) := by
    change _=9^3*9^(L-3)
    rw [←Nat.pow_add,show 3+(L-3)=L by omega]
  have grow : 9^5≤(9:Nat)^(L-3) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [scale] at middleBound ⊢
  omega

/-- Exact middle-width bounds, including the mass of short residual divisors. -/
theorem middle_scalar {L head tail total : Nat} (lo : 3≤L) (hi : L≤7)
    (headBound : head≤9^(L-3)*4007) (tailBound : tail≤prefixMass 5 (10^(L-3)))
    (split : head+tail=total) : 2*total<15*9^L := by
  have scal : 2*(9^(L-3)*4007+prefixMass 5 (10^(L-3)))<15*9^L := by
    have cases : L=3 ∨ L=4 ∨ L=5 ∨ L=6 ∨ L=7 := by omega
    rcases cases with h|h|h|h|h <;> subst L <;> decide +kernel
  omega

/-- Pass the digit-width estimate to any later power of nine. -/
theorem earlier_scalar {L K total : Nat} (gap : L+1≤K) (bound : 2*total<15*9^L) :
    6*total<5*9^K := by
  have grow : (9:Nat)^(L+1)≤9^K := Nat.pow_le_pow_right (by decide) gap
  rw [Nat.pow_succ] at grow
  omega

#print axioms large_scalar
#print axioms middle_scalar
#print axioms earlier_scalar
end A093811.SharpScalar
