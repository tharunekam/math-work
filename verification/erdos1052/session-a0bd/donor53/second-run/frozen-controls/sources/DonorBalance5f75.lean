import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Associated

/-!
# The unique three-adic slot in the donor branch of Erdős 1052

For an odd exponent and exceptional prime distinct from 3, the exact Euler
balance has room for precisely one factor of 3 on each side. Consequently
every prime two modulo three dividing the Fermat-type factor must be the
exceptional prime. The support can have arbitrary cardinality. The
prime-product induction follows @lettucrisp's R4 argument, as used in
ResidualOddExponentSieve6070 for the complementary avoidance branch.
-/

namespace DonorBalance5f75

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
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

theorem odd_component_dvd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2^d+1 ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := hd
  have ok := (Nat.odd_mul.mp (hk ▸ ha)).2
  rw [hk, pow_mul]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^d) 1

theorem three_dvd_odd_component {a : ℕ} (ha : Odd a) : 3 ∣ 2^a+1 := by
  simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1

theorem nine_not_dvd_balance {a q j b : ℕ} (S : Finset ℕ)
    (hq : q.Prime) (hne : q ≠ 3) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬ 9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
  have cq := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal]
  intro bad
  have repeated := cop.dvd_of_dvd_mul_left bad
  have unit := (prime_product_squarefree S pr) 3 repeated
  exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp unit)

theorem three_not_dvd_exponent {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (hne : q ≠ 3) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬ 3 ∣ a := by
  intro hd
  have component : 9 ∣ 2^a+1 := odd_component_dvd ha hd
  exact nine_not_dvd_balance S hq hne pr bal (dvd_mul_of_dvd_left component _)

theorem no_two_mod_three_in_support {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (hne : q ≠ 3) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ p ∈ S, p % 3 ≠ 2 := by
  intro p hp hm
  have second : 3 ∣ ∏ r ∈ S, (1+r) :=
    (show 3 ∣ 1+p by omega).trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hp)
  exact nine_not_dvd_balance S hq hne pr bal
    (Nat.mul_dvd_mul (three_dvd_odd_component ha) second)

theorem exceptional_prime {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (hne : q ≠ 3) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ r : ℕ, r.Prime → r % 3 = 2 → r ∣ 2^a+1 → r=q := by
  intro r hr residue divides
  have a0 : a ≠ 0 := by obtain ⟨i, hi⟩ := ha; omega
  have evenPow := dvd_pow_self (2:ℕ) a0
  have notTwo : r ≠ 2 := by rintro rfl; omega
  have rhs := dvd_mul_of_dvd_left divides (∏ p ∈ S, (1+p))
  rw [bal] at rhs
  rcases hr.dvd_mul.mp rhs with head | tail
  · rcases hr.dvd_mul.mp head with power | power
    · exact False.elim (notTwo ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow power)))
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow power)
  · obtain ⟨v, hv, hrv⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp tail
    have eqv := (Nat.prime_dvd_prime_iff_eq hr (pr v hv)).mp hrv
    exact False.elim (no_two_mod_three_in_support S ha hq hne pr bal v hv (eqv ▸ residue))

end DonorBalance5f75
