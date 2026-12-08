import Init

/-! No nontrivial divisor of the level-18 cubic unitary sum can have successor twice a power of 53. -/
namespace SeedGCD

set_option exponentiation.threshold 1600000
set_option maxRecDepth 2000

theorem sum_gcd : Nat.gcd (53^786432 + 1) (2^1572864 - 1) = 1 := by decide +kernel

theorem no_common_divisor {q : Nat} (hq : 1 < q) (seed : q ∣ 53^786432 + 1) :
    ¬ q ∣ 2^1572864 - 1 := by
  intro both
  have d := Nat.dvd_gcd seed both
  rw [sum_gcd] at d
  have := Nat.eq_one_of_dvd_one d
  omega

private theorem square_one_mod {x q : Nat} (hx : 0 < x) (hq : 1 < q) (h : q ∣ x+1) :
    x^2 % q = 1 := by
  obtain ⟨u, hu⟩ := h
  have factor : x^2 = 1 + (x-1)*(x+1) := by
    cases x with
    | zero => omega
    | succ x => simp [Nat.pow_two, Nat.add_mul, Nat.mul_add] <;> omega
  have swap : (x-1) * (q*u) = q*((x-1)*u) := by ac_rfl
  rw [factor, hu, swap, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

theorem no_power_successor {q s : Nat} (hq : 1 < q) (seed : q ∣ 53^786432 + 1) :
    q + 1 ≠ 2 * 53^s := by
  intro eqn
  have base := square_one_mod (x := 53^786432) (Nat.pow_pos (by decide)) hq seed
  rw [← Nat.pow_mul] at base
  have primePower : (53^s)^1572864 % q = 1 := by
    have swap : (53^s)^1572864 = (53^1572864)^s := by
      rw [← Nat.pow_mul, Nat.mul_comm s, Nat.pow_mul]
    rw [swap, Nat.pow_mod, base, Nat.one_pow, Nat.mod_eq_of_lt hq]
  have twice : (2*53^s) % q = 1 := by
    rw [← eqn, Nat.add_mod_left, Nat.mod_eq_of_lt hq]
  have scaled : (2*53^s)^1572864 % q = 1 := by
    rw [Nat.pow_mod, twice, Nat.one_pow, Nat.mod_eq_of_lt hq]
  rw [Nat.mul_pow, Nat.mul_mod, primePower, Nat.mul_one, Nat.mod_mod] at scaled
  have d := Nat.dvd_sub_mod (n := q) (2^1572864)
  rw [scaled] at d
  exact no_common_divisor hq seed d

end SeedGCD
