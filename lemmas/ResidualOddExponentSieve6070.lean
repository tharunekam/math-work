import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ModEq

/-! Arithmetic of odd exponents in the stripped Euler equation of the
R2.H2.R1.H2.R4 branch of Erdős 1052, with the residual support of its H1. -/

namespace ResidualOddExponentSieve6070

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem two_pow_period (k r : ℕ) :
    2^(6*k+r) % 9 = 2^r % 9 := by
  have step : Nat.ModEq 9 (2^6) 1 := by decide
  simpa only [pow_add, pow_mul, one_pow, one_mul, Nat.ModEq] using (step.pow k).mul_right (2^r)

/-- In the exact stripped balance, each divisor of an odd feasible exponent is
1 modulo 6. In particular, such exponents have only prime factors 1 modulo 6.
The result applies uniformly to all residual cardinalities. -/
theorem divisor_one_mod_six {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬ q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a → d % 6 = 1 := by
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    avoid (((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h).symm ▸ three)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  have single : ¬9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
    rw [bal]
    intro bad
    have repeated := cop.dvd_of_dvd_mul_left bad
    have unit := (prime_product_squarefree S pr) 3 repeated
    exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp unit)
  intro d hd
  have od := ha.of_dvd_nat hd
  have component : 2^d+1 ∣ 2^a+1 := by
    obtain ⟨k, hk⟩ := hd
    have ok := (Nat.odd_mul.mp (hk ▸ ha)).2
    rw [hk, pow_mul]
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^d) 1
  have oddmod := Nat.odd_iff.mp od
  by_contra fail
  have opts : d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases opts with d₃ | d₅
  · have e : d = 6*(d/6)+3 := by omega
    have m := two_pow_period (d/6) 3
    rw [← e] at m
    have nine : 9 ∣ 2^d+1 := by omega
    exact single (dvd_mul_of_dvd_left (nine.trans component) _)
  · have e : d = 6*(d/6)+5 := by omega
    have m := two_pow_period (d/6) 5
    rw [← e] at m
    let u := (2^d+1)/3
    have eu : 2^d+1 = 3*u := by dsimp [u]; omega
    have gu : u % 3 = 2 := by dsimp [u]; omega
    obtain ⟨p, pp, pu, pm⟩ := prime_two_mod_three gu
    have uf : u ∣ 2^d+1 := eu ▸ dvd_mul_left u 3
    have ps := pu.trans (uf.trans (component.trans supply))
    obtain ⟨v, hv, pv⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp ps
    have ev := ((pr v hv).dvd_iff_eq pp.ne_one).mp pv
    have succ : 3 ∣ 1+v := by rw [ev]; omega
    have second := succ.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hv)
    exact single (Nat.mul_dvd_mul three second)

end ResidualOddExponentSieve6070
