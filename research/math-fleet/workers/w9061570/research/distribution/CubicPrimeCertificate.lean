import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OeisA67599Research

/-- Iterated cubing keeps the size of a concrete modular certificate linear. -/
def cubeTower {G : Type*} [Monoid G] (a : G) : Nat → G
  | 0 => a
  | e+1 => (cubeTower a e)^3

theorem cubeTower_eq {G : Type*} [Monoid G] (a : G) (e : Nat) :
    cubeTower a e = a^(3^e) := by
  induction e with
  | zero => simp [cubeTower]
  | succ e ih => simp only [cubeTower, ih, Nat.pow_succ, pow_mul]

/-- A certified large power of 3 is enough to prove that n is prime.
The witness a has that full order modulo every prime factor of n. -/
theorem prime_of_cubic_certificate {n e : Nat} (hn : 2 ≤ n) (a w : ZMod n)
    (large : n < (3^(e+1))^2)
    (finish : (cubeTower a e)^3 = 1)
    (unit : (cubeTower a e - 1)*w = 1) : Nat.Prime n := by
  by_contra hcomp
  let q := n.minFac
  have hprime : Nat.Prime q := Nat.minFac_prime (by omega)
  letI : Fact (Nat.Prime q) := ⟨hprime⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f := ZMod.castHom (Nat.minFac_dvd n) (ZMod q)
  have htower : f (cubeTower a e) = (f a)^(3^e) := by
    rw [cubeTower_eq, map_pow]
  have hfin : (f a)^(3^(e+1)) = 1 := by
    rw [Nat.pow_succ, pow_mul]
    simpa only [map_pow, map_one, htower] using congrArg f finish
  have hnot : (f a)^(3^e) ≠ 1 := by
    intro he
    have hz : (0 : ZMod q) = 1 := by
      simpa only [map_mul, map_sub, map_one, htower, he, sub_self, zero_mul]
        using congrArg f unit
    exact zero_ne_one hz
  have hnz : f a ≠ 0 := by
    intro hz
    have hpower : 3^(e+1) ≠ (0 : Nat) := pow_ne_zero _ (by decide)
    rw [hz, zero_pow hpower] at hfin
    exact zero_ne_one hfin
  have horder : orderOf (f a) = 3^(e+1) := orderOf_eq_prime_pow hnot hfin
  have hdiv := ZMod.orderOf_dvd_card_sub_one hnz
  rw [horder] at hdiv
  have hq := hprime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) hdiv
  have hle' : 3^(e+1) ≤ q := by omega
  have hsqu : (3^(e+1))^2 ≤ q^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hle' hle'
  have hsmall : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  omega

end OeisA67599Research
