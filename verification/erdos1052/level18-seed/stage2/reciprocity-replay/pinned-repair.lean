import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option warningAsError true

section

namespace SeedResidues

def base : Nat := 53^(2^18)
def pure : Nat := (base + 1) / 2
def triple : Nat := base * (base - 1) + 1

def squareMod (a m : Nat) : Nat → Nat
  | 0 => a % m
  | k + 1 => let x := squareMod a m k; x * x % m

theorem squareMod_eq (a m k : Nat) : squareMod a m k = a^(2^k) % m := by
  induction k with
  | zero => simp [squareMod]
  | succ k ih =>
    simp only [squareMod, ih, Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem base_mod_134 : base % 134 = 131 := by
  unfold base
  have small : squareMod 53 134 18 = 131 := by decide +kernel
  exact Eq.trans (squareMod_eq 53 134 18).symm small

private theorem base_mod_1747 : base % 1747 = 1193 := by
  unfold base
  have small : squareMod 53 1747 18 = 1193 := by decide +kernel
  exact Eq.trans (squareMod_eq 53 1747 18).symm small

theorem base_pos : 0 < base := by
  have h := base_mod_134
  omega

theorem pure_even : 2 * pure = base + 1 := by
  have h := base_mod_134
  unfold pure
  omega

theorem pure_next : 67 ∣ pure + 1 := by
  have h := base_mod_134
  unfold pure
  omega

theorem triple_next : 1747 ∣ triple + 1 := by
  have h := base_mod_1747
  have pred : (base - 1) % 1747 = 1192 := by omega
  have hp : (base * (base - 1)) % 1747 = 1745 := by
    rw [Nat.mul_mod, h, pred]
  unfold triple
  omega

/-- The ordinary prime divisors of a unitary perfect number satisfy these
three rules. The predicate `eligible` selects its candidate simple odd primes. -/
structure Rules (eligible occurs : Nat → Prop) : Prop where
  next {p r} : eligible p → occurs p → eligible r → r ∣ p + 1 → occurs r
  square {p r} : eligible p → occurs p → eligible r → r^2 ∣ p + 1 → False
  collision {p q r} : eligible p → occurs p → eligible q → occurs q →
    p ≠ q → eligible r → r ∣ p + 1 → r ∣ q + 1 → False

variable {eligible occurs : Nat → Prop} (rules : Rules eligible occurs)

include rules

theorem exclude67 (h67 : eligible 67) (h17 : eligible 17) (h3 : eligible 3) :
    ¬ occurs 67 := by
  intro occurs67
  have occurs17 := rules.next h67 occurs67 h17 (by decide)
  exact rules.square h17 occurs17 h3 (by decide)

theorem exclude1747 (h1747 : eligible 1747) (h19 : eligible 19) (h5 : eligible 5)
    (h23 : eligible 23) (h3 : eligible 3) : ¬ occurs 1747 := by
  intro occurs1747
  have occurs19 := rules.next h1747 occurs1747 h19 (by decide)
  have occurs5 := rules.next h19 occurs19 h5 (by decide)
  have occurs23 := rules.next h1747 occurs1747 h23 (by decide)
  exact rules.collision h5 occurs5 h23 occurs23 (by decide) h3 (by decide) (by decide)

theorem pure_not_ordinary (h67 : eligible 67) (h17 : eligible 17)
    (h3 : eligible 3) (hp : eligible pure) : ¬ occurs pure := by
  intro present
  exact exclude67 rules h67 h17 h3 (rules.next hp present h67 pure_next)

theorem triple_not_ordinary (h1747 : eligible 1747) (h19 : eligible 19)
    (h5 : eligible 5) (h23 : eligible 23) (h3 : eligible 3)
    (ht : eligible triple) : ¬ occurs triple := by
  intro present
  exact exclude1747 rules h1747 h19 h5 h23 h3 (rules.next ht present h1747 triple_next)

omit rules in
/-- A nonsingleton squarefree factorization of an integer greater than one
contains two different factors. -/
theorem two_factors {v : Nat} (hv : 1 < v) (xs : List Nat) (hn : xs.Nodup)
    (prod : xs.prod = v) (proper : ∀ p ∈ xs, p ≠ v) :
    ∃ p ∈ xs, ∃ q ∈ xs, p ≠ q := by
  cases xs with
  | nil => simp at prod; omega
  | cons p rest =>
    cases rest with
    | nil =>
      have eq := proper p (List.mem_cons_self ..)
      simp at prod
      exact False.elim (eq prod)
    | cons q tail =>
      have distinct : p ≠ q := by
        intro eq
        exact (List.nodup_cons.mp hn).1 (eq ▸ List.mem_cons_self ..)
      exact ⟨p, List.mem_cons_self .., q, List.mem_cons_of_mem _ (List.mem_cons_self ..), distinct⟩

end SeedResidues

end

section

namespace SeedExponent

private theorem power_of_one {x m : Nat} (hm : 1 < m) (hx : x % m = 1) (e : Nat) :
    x^e % m = 1 := by
  rw [Nat.pow_mod, hx, Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem odd_power {x m : Nat} (hm : 1 < m) (hx : x^2 % m = 1)
    {t : Nat} (ht : t % 2 = 1) : x^t % m = x % m := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 2*u+1 := ⟨t/2, by omega⟩
  rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, power_of_one hm hx, Nat.one_mul, Nat.mod_mod]

/-- If a half-period power is a nontrivial square root of one, every
exponent giving remainder one is divisible by the full power-of-two period. -/
theorem power_of_two_period {a m k s : Nat} (hm : 1 < m)
    (half : a^(2^k) % m ≠ 1) (square : (a^(2^k))^2 % m = 1)
    (period : a^s % m = 1) : 2^(k+1) ∣ s := by
  have step (j : Nat) (hj : j ≤ k) (prev : 2^j ∣ s) : 2^(j+1) ∣ s := by
    obtain ⟨t, ht⟩ := prev
    by_cases even : t % 2 = 0
    · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero even
      exact ⟨u, by rw [ht, hu, Nat.pow_succ, Nat.mul_assoc]⟩
    · have odd : t % 2 = 1 := by omega
      have eqexp : s * 2^(k-j) = 2^k * t := by
        rw [ht, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le hj]
      have h := power_of_one hm period (2^(k-j))
      rw [← Nat.pow_mul, eqexp, Nat.pow_mul, odd_power hm square odd] at h
      exact False.elim (half h)
  have reach (j : Nat) (hj : j ≤ k+1) : 2^j ∣ s := by
    induction j with
    | zero => simp
    | succ i ih =>
      exact step i (by omega) (ih (by omega))
  exact reach (k+1) (Nat.le_refl _)

private theorem half_residue : 53^(2^15) % 262144 = 131073 := by
  have small : SeedResidues.squareMod 53 262144 15 = 131073 := by decide +kernel
  exact Eq.trans (SeedResidues.squareMod_eq 53 262144 15).symm small

private theorem square_residue {x : Nat} (h : x % 262144 = 131073) : x^2 % 262144 = 1 := by
  rw [Nat.pow_mod, h]

/-- The base 53 has full order 65536 among its powers modulo 262144. -/
theorem exponent_dvd {s : Nat} (h : 2^18 ∣ 53^s - 1) : 65536 ∣ s := by
  change 262144 ∣ 53^s - 1 at h
  have pos : 0 < 53^s := Nat.pow_pos (by decide)
  have period : 53^s % 262144 = 1 := by omega
  have half := half_residue
  have nonone : 53^(2^15) % 262144 ≠ 1 := by omega
  have square := square_residue half
  have result := @power_of_two_period 53 262144 15 s (by decide) nonone square period
  exact result

end SeedExponent

end

section

namespace SeedOrder

private theorem minus_one_roots {x q : Nat} (hq : 2 < q) (hd : q ∣ x + 1) :
    x % q ≠ 1 ∧ x^2 % q = 1 := by
  have one : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hx
    have zero := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hx, one, Nat.mod_eq_of_lt (by omega : 1 + 1 < q)] at zero
    omega
  · cases x with
    | zero =>
      have small := Nat.le_of_dvd (by decide : 0 < 0 + 1) hd
      omega
    | succ n =>
      have ident : (n + 1)^2 = (n + 1 + 1)*n + 1 := by
        simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have mult := Nat.dvd_mul_right_of_dvd hd n
      change (n + 1)^2 % q = 1
      rw [ident, Nat.add_mod, Nat.mod_eq_zero_of_dvd mult, Nat.zero_add, Nat.mod_mod, one]

/-- A divisor greater than two of a dyadic power plus one lies one modulo
the next power of two if the base satisfies Fermat's congruence there. -/
theorem seed_residue {a k q : Nat} (hq : 2 < q) (hd : q ∣ a^(2^k) + 1)
    (fermat : a^(q-1) % q = 1) : q % 2^(k+1) = 1 := by
  obtain ⟨nonone, square⟩ := minus_one_roots hq hd
  have period := SeedExponent.power_of_two_period (by omega : 1 < q) nonone square fermat
  have pos := Nat.one_le_pow k 2 (by decide)
  have big : 1 < 2^(k+1) := by rw [Nat.pow_succ]; omega
  calc
    q % 2^(k+1) = ((q-1) + 1) % 2^(k+1) := by
      exact congrArg (fun x => x % 2^(k+1)) (by omega)
    _ = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd period, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt big]

/-- In particular, every prime seed of the pure or triple level-k factor
satisfies the same dyadic residue after applying Fermat at base 53 cubed. -/
theorem cube_seed_residue {k q : Nat} (hq : 2 < q) (hd : q ∣ (53^(2^k))^3 + 1)
    (fermat : (53^3)^(q-1) % q = 1) : q % 2^(k+1) = 1 := by
  apply seed_residue hq _ fermat
  rwa [← Nat.pow_mul, Nat.mul_comm 3 (2^k), Nat.pow_mul]

end SeedOrder

end

section

namespace NonDonorCore

/-- A square root of the seed base with Fermat period forces one further
power of two in the modulus minus one. -/
theorem square_forces_next_residue {a b p k : Nat} (large : 2 < p)
    (seed : p ∣ b^(2^k) + 1) (square : a^2 % p = b % p)
    (fermat : a^(p-1) % p = 1) : p % 2^(k+2) = 1 := by
  have eqn : a^(2^(k+1)) % p = b^(2^k) % p := by
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.pow_mul,
      Nat.pow_mod (a^2), square, ← Nat.pow_mod]
  have lifted : p ∣ a^(2^(k+1)) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, eqn, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd seed
  exact SeedOrder.seed_residue (k := k+1) large lifted fermat

/-- In the distinguished level-18 class the base 53 cannot have such a square root. -/
theorem no_fermat_square {p a : Nat} (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) (square : a^2 % p = 53 % p)
    (fermat : a^(p-1) % p = 1) : False := by
  have bound := Nat.mod_le p 1048576
  rw [res] at bound
  have large := Nat.lt_of_lt_of_le (by decide : 2 < 524289) bound
  have h := @square_forces_next_residue a 53 p 18 large seed square fermat
  change p % 1048576 = 1 at h
  exact (by decide : (524289 : Nat) ≠ 1) (res.symm.trans h)

end NonDonorCore

end

section

namespace NonDonorPrime

/-- A distinguished prime of the pure level-18 seed sees 53 as a nonsquare. -/
theorem base_nonsquare {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ IsSquare (53 : ZMod p) := by
  have hpFact : Fact p.Prime := ⟨prime⟩
  have lb := Nat.mod_le p 1048576
  rw [res] at lb
  have bound := Nat.lt_of_lt_of_le (by decide : 53 < 524289) lb
  have base_ne : (53 : ZMod p) ≠ 0 := by
    intro eqn
    have hd := (ZMod.natCast_eq_zero_iff 53 p).mp eqn
    exact (Nat.not_le_of_lt bound) (Nat.le_of_dvd (by decide) hd)
  rintro ⟨x, hx⟩
  have xs : x^2 = (53 : ZMod p) := by simpa only [pow_two] using hx.symm
  have xn : x ≠ 0 := by
    intro zero
    apply base_ne
    simpa only [zero, zero_mul] using hx
  have square : x.val^2 % p = 53 % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    exact xs
  have fermat : x.val^(p-1) % p = 1 := by
    have f : x.val^(p-1) % p = 1 % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.pow_card_sub_one_eq_one xn
    simpa only [Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 53) bound)] using f
  set_option exponentiation.threshold 262144 in
    exact NonDonorCore.no_fermat_square (p := p) (a := x.val) seed res square fermat

/-- Reciprocity at the prime 53 shows that p is a quadratic nonresidue mod 53. -/
theorem prime_nonsquare_mod53 {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ IsSquare (p : ZMod 53) := by
  have hpFact : Fact p.Prime := ⟨prime⟩
  have h53Fact : Fact (Nat.Prime 53) := ⟨by decide⟩
  have lb := Nat.mod_le p 1048576
  rw [res] at lb
  have p2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 524289) lb)
  exact fun sq => base_nonsquare prime seed res
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 53) (q := p) (by decide) p2).mp sq)

/-- The successor p+1 makes zero contribution to the 53-adic donor budget. -/
theorem successor_not_dvd {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ 53 ∣ p+1 := by
  intro divisor
  apply prime_nonsquare_mod53 prime seed res
  refine ⟨23, ?_⟩
  clear prime seed res
  calc
    (p : ZMod 53) = (52 : ZMod 53) :=
      (ZMod.natCast_eq_natCast_iff' p 52 53).mpr (by omega)
    _ = (23 : ZMod 53) * 23 := by decide

theorem valuation_zero {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : (p+1).factorization 53 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (successor_not_dvd prime seed res)

end NonDonorPrime

end

#print axioms NonDonorPrime.base_nonsquare
#print axioms NonDonorPrime.prime_nonsquare_mod53
#print axioms NonDonorPrime.successor_not_dvd
#print axioms NonDonorPrime.valuation_zero
