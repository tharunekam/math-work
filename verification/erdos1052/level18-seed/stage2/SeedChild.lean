import SeedExponent

/-! A pure or triple seed at dyadic level 18 has an odd successor factor other than 53. -/
namespace SeedChild

private theorem pow_one_mod {x q : Nat} (hq : 1 < q) (h : x % q = 1) (t : Nat) :
    x ^ t % q = 1 := by
  rw [Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hq]

private theorem square_one_mod {x q : Nat} (hx : 0 < x) (hq : 1 < q) (h : q ∣ x+1) :
    x^2 % q = 1 := by
  obtain ⟨u, hu⟩ := h
  have factor : x^2 = 1 + (x-1) * (x+1) := by
    cases x with
    | zero => omega
    | succ x => simp [Nat.pow_two, Nat.add_mul, Nat.mul_add] <;> omega
  have swap : (x-1) * (q*u) = q*((x-1)*u) := by ac_rfl
  rw [factor, hu, swap, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- A divisor of 2^24-1 congruent to 1 modulo 8192 must be 1.
The complementary divisor would otherwise be too small to be -1 modulo 8192. -/
theorem small_order_excluded {q : Nat} (hq : 1 < q) (res : q % 8192 = 1) :
    ¬ q ∣ 16777215 := by
  rintro ⟨u, hu⟩
  have hq' : 8193 ≤ q := by omega
  have ub : u < 8191 := by
    apply Classical.byContradiction
    intro neg
    have bound := Nat.mul_le_mul hq' (show 8191 ≤ u by omega)
    omega
  have hm : 8191 = (q*u) % 8192 := by
    rw [← hu]
  rw [Nat.mul_mod, res, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (show u < 8192 by omega)] at hm
  omega

/-- General order argument. If q divides (53^(4D))^3+1 and q+1=2·53^s
would force D to divide s, then q cannot have that form.
Taking D=2^(k-2) applies whenever q is 1 modulo 2^(k+1) and k≥12. -/
theorem no_power_successor_of_exclusion {q D : Nat} (hq : 1 < q) (exc : ¬ q ∣ 16777215)
    (seed : q ∣ (53 ^ (4*D)) ^ 3 + 1) {s : Nat} (hs : D ∣ s) :
    q+1 ≠ 2*53^s := by
  intro eqn
  obtain ⟨u, hu⟩ := hs
  have xpos : 0 < (53^(4*D))^3 := Nat.pow_pos (Nat.pow_pos (by decide))
  have base := square_one_mod xpos hq seed
  have term : (53^s)^24 % q = 1 := by
    have ex : s*24 = (((4*D)*3)*2)*u := by rw [hu]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [← Nat.pow_mul, ex, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
    exact pow_one_mod hq base u
  have twice : (2*53^s) % q = 1 := by
    rw [← eqn, Nat.add_mod_left, Nat.mod_eq_of_lt hq]
  have scaled := pow_one_mod hq twice 24
  rw [Nat.mul_pow, Nat.mul_mod, term, Nat.mul_one, Nat.mod_mod] at scaled
  have d := Nat.dvd_sub_mod (n := q) (2^24)
  rw [scaled] at d
  exact exc d

/-- For a prime divisor, the binary residue 1 modulo 32 already rules out
order dividing 24. The stated primality property is Euclid's lemma. -/
theorem prime_order_excluded {q : Nat} (hq : 1 < q) (res : q % 32 = 1)
    (prime : ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b) : ¬ q ∣ 16777215 := by
  intro h
  have lo : 33 ≤ q := by omega
  have tiny : ∀ t : Nat, 0 < t → t < 33 → ¬ q ∣ t := by
    intro t ht less div
    have := Nat.le_of_dvd ht div
    omega
  change q ∣ 3*(3*(5*(7*(13*(17*241))))) at h
  rcases prime _ _ h with d | h
  · exact tiny 3 (by decide) (by decide) d
  rcases prime _ _ h with d | h
  · exact tiny 3 (by decide) (by decide) d
  rcases prime _ _ h with d | h
  · exact tiny 5 (by decide) (by decide) d
  rcases prime _ _ h with d | h
  · exact tiny 7 (by decide) (by decide) d
  rcases prime _ _ h with d | h
  · exact tiny 13 (by decide) (by decide) d
  rcases prime _ _ h with d | h
  · exact tiny 17 (by decide) (by decide) d
  obtain ⟨u, hu⟩ := h
  have ub : u < 17 := by
    apply Classical.byContradiction
    intro neg
    have b := Nat.mul_le_mul lo (show 17 ≤ u by omega)
    omega
  have hm : 17 = (q*u) % 32 := by rw [← hu]
  rw [Nat.mul_mod, res, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (show u<32 by omega)] at hm
  omega

/-- At level 18 the odd part of q+1 cannot be a power of 53.
Every prime factor of the pure cofactor or the triple cyclotomic factor divides A^3+1. -/
theorem level18 {q s : Nat} (hq : 1 < q) (res : q % 524288 = 1)
    (seed : q ∣ (53^262144)^3+1) : q+1 ≠ 2*53^s := by
  intro eqn
  have smaller : q % 8192 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 8192 ∣ 524288), res]
  have div : 2^18 ∣ 53^s-1 := by
    change 262144 ∣ 53^s-1
    omega
  have seedD : q ∣ (53^(4*65536))^3+1 := by
    rw [show (4 : Nat)*65536 = 262144 by decide]
    exact seed
  exact no_power_successor_of_exclusion (D := 65536) hq (small_order_excluded hq smaller) seedD (SeedExponent.exponent_dvd div) eqn

end SeedChild
