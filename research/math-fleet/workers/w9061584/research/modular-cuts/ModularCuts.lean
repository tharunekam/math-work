import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace Erdos470Work.ModularCuts

open Finset ArithmeticFunction
open scoped BigOperators

theorem sigma_prime_power_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + 1)) = sigma 1 (p ^ a) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

theorem add_one_dvd_odd_sigma {p a : ℕ} (hp : p.Prime) (ha : Odd a) :
    p + 1 ∣ sigma 1 (p ^ a) := by
  suffices all_k : ∀ k : ℕ, p+1 ∣ sigma 1 (p^(2*k+1)) by
    obtain ⟨k,hk⟩ := ha
    have ea : a = 2*k+1 := by omega
    rw [ea]
    exact all_k k
  intro k
  induction k with
  | zero =>
    change p+1 ∣ sigma 1 (p^(0+1))
    rw [sigma_prime_power_succ hp]
    have h0 : sigma 1 (p^0) = 1 := by simp
    simpa only [h0,one_mul] using (dvd_refl (p+1))
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = (2*k+1+1)+1 by omega,
      sigma_prime_power_succ hp, sigma_prime_power_succ hp]
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*p^2+1, ?_⟩
    rw [hz]
    ring

theorem sigma_prime_power_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  have hs : sigma 1 n =
      sigma 1 (p ^ n.factorization p) * sigma 1 (ordCompl[p] n) := by
    calc
      sigma 1 n = sigma 1 (p ^ n.factorization p * ordCompl[p] n) :=
        congrArg (sigma 1) (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ = _ := isMultiplicative_sigma.map_mul_of_coprime hc
  rw [hs]
  exact dvd_mul_right _ _

theorem common_dvd_excess {n q : ℕ} (hqn : q ∣ n) (hqs : q ∣ sigma 1 n) :
    q ∣ sigma 1 n - 2*n := by
  obtain ⟨k,hk⟩ := hqn
  obtain ⟨j,hj⟩ := hqs
  rw [hj,hk,show 2*(q*k)=q*(2*k) by ring,← Nat.mul_sub]
  exact dvd_mul_right _ _

theorem even_exponent_of_no_common_excess {n p q : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hqn : q ∣ n) (hstep : q ∣ p+1)
    (he : ¬ q ∣ sigma 1 n - 2*n) : Even (n.factorization p) := by
  rcases Nat.even_or_odd (n.factorization p) with h | h
  · exact h
  · exact False.elim (he (common_dvd_excess hqn
      (hstep.trans ((add_one_dvd_odd_sigma hp h).trans (sigma_prime_power_dvd hn hp)))))

theorem even_exponent_mod_three {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (h3 : 3 ∣ n) (hr : p % 3 = 2) (he : ¬ 3 ∣ sigma 1 n - 2*n) :
    Even (n.factorization p) :=
  even_exponent_of_no_common_excess hn hp h3 (by omega) he

end Erdos470Work.ModularCuts
