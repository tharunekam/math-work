module
prelude
public import QROriginal
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Pow
public import Init.Omega
public import Init.Tactics

@[expose] public section
namespace CofactorQR

/-- Euler's criterion converts a quadratic character of -1 into an ordinary
natural-number divisibility at the half-exponent. -/
theorem power_divides {q a : Nat} (prime : Nat.Prime q)
    (sign : @legendreSym q (Fact.mk prime) (Int.ofNat a) = -1) :
    q ∣ a^(q/2)+1 :=
  let R := @CommRing.toRing (ZMod q) (ZMod.commRing q)
  let cast := @Int.cast (ZMod q) (@AddGroupWithOne.toIntCast (ZMod q) (@Ring.toAddGroupWithOne (ZMod q) R))
  Int.natCast_dvd_natCast.1
    ((ZMod.intCast_eq_intCast_iff_dvd_sub (-1) ((Int.ofNat a)^(q/2)) q).mp
      ((congrArg cast sign.symm).trans
        ((@legendreSym.eq_pow q (Fact.mk prime) (Int.ofNat a)).trans
          (@Int.cast_pow (ZMod q) R (Int.ofNat a) (q/2)).symm)))
end CofactorQR
