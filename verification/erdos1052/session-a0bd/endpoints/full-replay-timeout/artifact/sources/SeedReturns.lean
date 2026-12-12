module
prelude
public import EndpointDyadicPrimes
public import OrderDivisors
public import ReturnTimes
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Omega
public section

namespace DirectReturnSeeds

private theorem seed_pow (q k t a : Nat) (seed : DirectReturnPower.squarePow q 53 k = a) :
    53^(2^k*t)%q = a^t%q := by
  rw [DirectReturnPower.squarePow_eq] at seed
  rw [Nat.pow_mul, Nat.pow_mod (53^(2^k)) t q, seed]

private theorem times {q a k P T : Nat}
    (hq : 1 < q) (hP : 0 < P) (hT : T < P)
    (seed : DirectReturnPower.squarePow q 53 k = a)
    (full : a^P%q = 1) (half : a^T%q = q-1)
    (proper : ∀ d, 0 < d → d < P → d ∣ P → a^d%q ≠ 1)
    (t : Nat) : q ∣ 53^(2^k*t)+1 ↔ t%P=T := by
  have primitive := ReturnTimes.primitive_of_proper_divisors hq hP full
    (fun d hd hlo hhi => proper d hlo hhi hd)
  calc
    _ ↔ 53^(2^k*t)%q = q-1 := ReturnTimes.negative_iff hq
    _ ↔ a^t%q = a^T%q := by rw [seed_pow q k t a seed, half]
    _ ↔ t%P = T := ReturnTimes.residue_iff hq hP hT full primitive

/-- All multipliers giving the first level-18 endpoint as a seed divisor. -/
theorem times18 (t : Nat) :
    210817253377 ∣ 53^(2^18*t)+1 ↔ t%402102 = 201051 :=
  times (a := 71234147834) (by decide) (by decide) (by decide)
    (by decide +kernel) ReturnOrderDivisors.full18 ReturnOrderDivisors.half18
    ReturnOrderDivisors.proper18 t

/-- All multipliers giving the first level-24 endpoint as a seed divisor. -/
theorem times24 (t : Nat) :
    3453757685761 ∣ 53^(2^24*t)+1 ↔ t%34310 = 17155 :=
  times (a := 949399215096) (by decide) (by decide) (by decide)
    (by decide +kernel) ReturnOrderDivisors.full24 ReturnOrderDivisors.half24
    ReturnOrderDivisors.proper24 t

def Member (k q : Nat) : Prop :=
  DirectReturnEndpoints.Member k q ∧ ∃ t, t%2=1 ∧ q ∣ 53^(2^k*t)+1

theorem least18 : Member 18 210817253377 ∧ ∀ q, Member 18 q → 210817253377 ≤ q :=
  ⟨⟨DirectReturnEndpoints.least18.1, 201051, by decide, (times18 201051).2 (by decide)⟩,
     fun q h => DirectReturnEndpoints.least18.2 q h.1⟩

theorem least24 : Member 24 3453757685761 ∧ ∀ q, Member 24 q → 3453757685761 ≤ q :=
  ⟨⟨DirectReturnEndpoints.least24.1, 17155, by decide, (times24 17155).2 (by decide)⟩,
     fun q h => DirectReturnEndpoints.least24.2 q h.1⟩

theorem first18 {t : Nat} (h : 210817253377 ∣ 53^(2^18*t)+1) : 201051 ≤ t := by
  have bound := Nat.mod_le t 402102
  rwa [(times18 t).1 h] at bound

theorem first24 {t : Nat} (h : 3453757685761 ∣ 53^(2^24*t)+1) : 17155 ≤ t := by
  have bound := Nat.mod_le t 34310
  rwa [(times24 t).1 h] at bound

end DirectReturnSeeds
