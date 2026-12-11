module
prelude
public import EndpointDyadicPrimes
public import ReturnTimes
public import ReturnPower

public section
namespace DirectReturnSecond
open DirectReturnEndpointSieve

theorem prime18 : PrimeDivisors 219653603329 :=
  DirectReturnEndpoints.prime_of_dyadic (x := 190407437373) (k := 20) (bound := 468672)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem prime24 : PrimeDivisors 15895338418177 :=
  DirectReturnEndpoints.prime_of_dyadic (x := 10419033621225) (k := 25) (bound := 3986895)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem congruences18 : PrimeDivisors 219653603329 ∧
    219653603329 % (3*2^(18+2)) = 1 ∧ 53^2 ∣ 219653603329+1 :=
  ⟨prime18, by decide, by decide⟩

theorem congruences24 : PrimeDivisors 15895338418177 ∧
    15895338418177 % (3*2^(24+2)) = 1 ∧ 53^2 ∣ 15895338418177+1 :=
  ⟨prime24, by decide, by decide⟩

private theorem commute {q a u v w z : Nat}
    (hu : a^u%q = w) (hv : a^v%q = z) : w^v%q = z^u%q := by
  calc
    _ = a^(u*v)%q := by rw [Nat.pow_mul, Nat.pow_mod (a^u), hu]
    _ = a^(v*u)%q := by rw [Nat.mul_comm u v]
    _ = _ := by rw [Nat.pow_mul, Nat.pow_mod (a^v), hv]

theorem negative_seed {q k a t : Nat} (hq : 1 < q)
    (seed : DirectReturnPower.squarePow q 53 k = a) (hit : q ∣ 53^(2^k*t)+1) :
    a^t%q = q-1 := by
  have neg := (ReturnTimes.negative_iff hq).1 hit
  rw [DirectReturnPower.squarePow_eq] at seed
  rwa [Nat.pow_mul, Nat.pow_mod (53^(2^k)), seed] at neg

private theorem minus_one_square {q : Nat} (hq : 1 < q) : (q-1)^2%q=1 := by
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => omega
    | succ n =>
      change (n+1)^2 % (n+2) = 1
      have sq : (n+1)^2 = 1 + n*(n+2) := by
        change n.succ^2 = 1+n*n.succ.succ
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_succ, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
        omega
      rw [sq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- An even power equal to minus one precludes any odd power equal to minus one. -/
theorem no_odd_negative_of_even_negative {q a e t : Nat} (hq : 2 < q) (he : e%2=0)
    (ret : a^e%q=q-1) (ht : t%2=1) : a^t%q≠q-1 := by
  intro hit
  have eq := commute ret hit
  have one : 1 < q := by omega
  have cycle := minus_one_square one
  rw [ReturnTimes.power_at_remainder one cycle t, ht, Nat.pow_one,
    ReturnTimes.power_at_remainder one cycle e, he, Nat.pow_zero,
    Nat.mod_eq_of_lt (show q-1 < q by omega), Nat.mod_eq_of_lt one] at eq
  omega

/-- An odd power equal to one precludes every power equal to minus one. -/
theorem no_negative_of_odd_return {q a e t : Nat} (hq : 2 < q) (he : e%2=1)
    (ret : a^e%q=1) : a^t%q≠q-1 := by
  intro hit
  have eq := commute ret hit
  have one : 1 < q := by omega
  rw [Nat.one_pow, Nat.mod_eq_of_lt one, ReturnTimes.power_at_remainder one
    (minus_one_square one) e, he, Nat.pow_one, Nat.mod_eq_of_lt (show q-1 < q by omega)] at eq
  omega

/-- The first new level-18 prime cannot divide a seed at an odd multiplier. -/
theorem no_odd_seed18 (t : Nat) (odd : t%2 = 1) : ¬219653603329 ∣ 53^(2^18*t)+1 := by
  intro hit
  have seed : 55369731195^t%219653603329 = 219653603328 :=
    negative_seed (by decide) (by decide +kernel) hit
  have even : 55369731195^69826%219653603329 = 219653603328 :=
    (ReturnPower.powMod_eq 219653603329 55369731195 69826).symm.trans
      (show ReturnPower.powMod 219653603329 55369731195 69826 = 219653603328 from by decide +kernel)
  exact no_odd_negative_of_even_negative (by decide) (by decide) even odd seed

/-- The first new level-24 prime cannot divide a seed at any multiplier. -/
theorem no_seed24 (t : Nat) : ¬15895338418177 ∣ 53^(2^24*t)+1 := by
  intro hit
  have seed : 3954967778111^t%15895338418177 = 15895338418176 :=
    negative_seed (by decide) (by decide +kernel) hit
  have odd : 3954967778111^33837%15895338418177 = 1 :=
    (ReturnPower.powMod_eq 15895338418177 3954967778111 33837).symm.trans
      (show ReturnPower.powMod 15895338418177 3954967778111 33837 = 1 from by decide +kernel)
  exact no_negative_of_odd_return (by decide) (by decide) odd seed

end DirectReturnSecond
