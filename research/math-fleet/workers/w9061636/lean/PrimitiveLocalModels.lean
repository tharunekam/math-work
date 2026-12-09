import EulerLifting
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

set_option maxHeartbeats 1800000

namespace BealCM
open Finset

/-- Every finite aggregate modulus admits primitive positive models of the registered
side conditions for arbitrarily large prime exponents, with X coprime to 6. -/
theorem primitive_local_models (m B : ℕ) (hm : 0 < m) :
    ∃ p x y z : ℕ, p.Prime ∧ B < p ∧ 113 ≤ p ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧
      x.Coprime y ∧ x.Coprime z ∧ y.Coprime z ∧
      x ^ 5 + y ^ 3 ≡ z ^ p [MOD m] ∧
      5 ∣ x ∧ 3125 ∣ x ^ 5 ∧ ¬ 5 ∣ y ∧ ¬ 5 ∣ z ∧
      ¬ 3 ∣ y ∧ ¬ 3 ∣ z ∧ z % 2 = 1 ∧
      29 ∣ x * y ∧ (11 ∣ y ∨ 19 ∣ x) ∧
      (y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) ∧ x.Coprime 6 := by
  let S := m.primeFactors.filter (fun q => 3 < q)
  let D := ∏ q ∈ S, q
  let u := 2755 * D
  let x := u ^ 2
  let z := x ^ 5 + 4096
  have hD : D.Coprime 6 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨hqf, hlarge⟩ := Finset.mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors hqf
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have small := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases q <;> norm_num at *
  have hu : u.Coprime 6 := (by decide : Nat.Coprime 2755 6).mul_left hD
  have hx : x.Coprime 6 := hu.pow_left 2
  have x2 : x.Coprime 2 := hx.coprime_dvd_right (by decide : 2 ∣ 6)
  have u2 : ¬ 2 ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp
    (hu.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have u3 : ¬ 3 ∣ u := Nat.prime_three.coprime_iff_not_dvd.mp
    (hu.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have u2r := (Nat.mod_modEq u 6).dvd_iff (by decide : 2 ∣ 6)
  have u3r := (Nat.mod_modEq u 6).dvd_iff (by decide : 3 ∣ 6)
  have ur : u % 6 = 1 ∨ u % 6 = 5 := by omega
  have xm : x ≡ 1 [MOD 6] := by
    have rem : (u % 6) ^ 2 % 6 = u ^ 2 % 6 := (Nat.mod_modEq u 6).pow 2
    rcases ur with h | h <;> rw [h] at rem <;> exact rem.symm
  have zm : z ≡ 5 [MOD 6] := by
    simpa [z] using (xm.pow 5).add (by decide : 4096 ≡ 4 [MOD 6])
  have nz2 : ¬ 2 ∣ z := fun h => (by decide : ¬ 2 ∣ 5) ((zm.dvd_iff (by decide : 2 ∣ 6)).mp h)
  have nz3 : ¬ 3 ∣ z := fun h => (by decide : ¬ 3 ∣ 5) ((zm.dvd_iff (by decide : 3 ∣ 6)).mp h)
  have baseDvd {q : ℕ} (h : q ∣ 2755) : q ∣ x :=
    (dvd_mul_of_dvd_left h D).trans (dvd_pow_self u (by decide : 2 ≠ 0))
  have x5 := baseDvd (by decide : 5 ∣ 2755)
  have zm5 : z ≡ 1 [MOD 5] := by
    simpa [z] using (x5.modEq_zero_nat.pow 5).add (by decide : 4096 ≡ 1 [MOD 5])
  have nz5 : ¬ 5 ∣ z := fun h => (by decide : ¬ 5 ∣ 1) ((zm5.dvd_iff (dvd_refl 5)).mp h)
  have hzm : z.Coprime m := by
    apply Nat.coprime_of_dvd
    intro q prime hqz hqm
    by_cases two : q = 2
    · exact nz2 (two ▸ hqz)
    by_cases three : q = 3
    · exact nz3 (three ▸ hqz)
    have hmem : q ∈ S := Finset.mem_filter.mpr
      ⟨prime.mem_primeFactors hqm hm.ne', by have := prime.two_le; omega⟩
    have qD : q ∣ D := Finset.dvd_prod_of_mem (fun i : ℕ => i) hmem
    have qu : q ∣ u := dvd_mul_of_dvd_right qD 2755
    have qx : q ∣ x := qu.trans (dvd_pow_self u (by decide : 2 ≠ 0))
    have qx5 : q ∣ x ^ 5 := qx.trans (dvd_pow_self x (by decide : 5 ≠ 0))
    have qpow : q ∣ 2 ^ 12 := (Nat.dvd_add_right qx5).mp hqz
    exact two ((Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow qpow) |>.resolve_left prime.ne_one)
  have hxpos : 0 < x := by
    by_contra! bad
    have xx : x = 0 := by omega
    simp [xx] at hx
  have hxz : x.Coprime z := (Nat.coprime_add_iff_right (dvd_pow_self x (by decide : 5 ≠ 0))).2
    (show x.Coprime (2 ^ 12) from x2.pow_right 12)
  obtain ⟨p,hp,hlo,hpmod⟩ := prime_exponent_lift m z (max B 113) hm hzm
  refine ⟨p,x,16,z,hp,by omega,by omega,hxpos,by decide,by dsimp [z]; positivity,
    x2.pow_right 4,hxz,((Nat.prime_two.coprime_iff_not_dvd.mpr nz2).pow_left 4),
    hpmod.symm,x5,pow_dvd_pow_of_dvd x5 5,by decide,nz5,by decide,nz3,by omega,
    dvd_mul_of_dvd_left (baseDvd (by decide : 29 ∣ 2755)) 16,
    Or.inr (baseDvd (by decide : 19 ∣ 2755)),by decide,hx⟩

#print axioms primitive_local_models
end BealCM
