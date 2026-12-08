module
prelude
public import EndpointDyadicPrimes
public import ReturnPower

public section
namespace NextSeedWitnesses
open DirectReturnEndpointSieve

/-- q is prime, satisfies both return congruences, and divides the level-k seed
at the specified odd multiplier t. -/
@[expose] def Witness (k q t : Nat) : Prop :=
  PrimeDivisors q ∧ q % (3 * 2 ^ (k + 2)) = 1 ∧ 53 ^ 2 ∣ q + 1 ∧
    t % 2 = 1 ∧ q ∣ 53 ^ (2 ^ k * t) + 1

private theorem seed_of_residue {q k t : Nat}
    (h : (ReturnPower.powMod q (DirectReturnPower.squarePow q 53 k) t + 1) % q = 0) :
    q ∣ 53 ^ (2 ^ k * t) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rwa [ReturnPower.powMod_eq, DirectReturnPower.squarePow_eq, ← Nat.pow_mod,
    ← Nat.pow_mul, Nat.mod_add_mod] at h

theorem prime18 : PrimeDivisors 308017102849 :=
  DirectReturnEndpoints.prime_of_dyadic (x := 129237333862) (k := 21) (bound := 554992)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem witness18 : Witness 18 308017102849 73437 :=
  ⟨prime18, by decide, by decide, by decide,
    seed_of_residue (q := 308017102849) (k := 18) (t := 73437) (by decide +kernel)⟩

theorem prime24 : PrimeDivisors 49261395836929 :=
  DirectReturnEndpoints.prime_of_dyadic (x := 13328640958089) (k := 27) (bound := 7018646)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem witness24 : Witness 24 49261395836929 183513 :=
  ⟨prime24, by decide, by decide, by decide,
    seed_of_residue (q := 49261395836929) (k := 24) (t := 183513) (by decide +kernel)⟩

end NextSeedWitnesses
