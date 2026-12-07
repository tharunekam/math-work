import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace MathFleet.W864

/-- A divisor of a fourth power whose common primes with its cofactor
are confined to two and three belongs to one of sixteen quartic classes. -/
theorem sixteen_fourth_power_classes (t j k : ℕ) (ht : t ≠ 0) (hj : j ≠ 0)
    (hk : t * j = k ^ 4)
    (hcommon : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ j → p = 2 ∨ p = 3) :
    ∃ a b x : ℕ, a < 4 ∧ b < 4 ∧ 0 < x ∧ t = 2 ^ a * 3 ^ b * x ^ 4 := by
  classical
  let a := t.factorization 2 % 4
  let b := t.factorization 3 % 4
  let S := insert 2 (insert 3 t.factorization.support)
  let x := ∏ p ∈ S, p ^ (t.factorization p / 4)
  have hrem (p : ℕ) (h2 : p ≠ 2) (h3 : p ≠ 3) : t.factorization p % 4 = 0 := by
    by_cases hp : p.Prime
    · by_cases hpt : p ∣ t
      · have hpn : ¬ p ∣ j := fun h => (hcommon p hp hpt h).elim h2 h3
        have hval := congrArg (fun n : ℕ => n.factorization p) hk
        change (t * j).factorization p = (k ^ 4).factorization p at hval
        rw [Nat.factorization_mul ht hj, Nat.factorization_pow] at hval
        simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hval
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpt]
    · rw [Nat.factorization_eq_zero_of_not_prime t hp]
  have hsplit (p : ℕ) : p ^ (t.factorization p % 4) =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) := by
    by_cases h2 : p = 2
    · subst p
      simp [a]
    · by_cases h3 : p = 3
      · subst p
        simp [b]
      · simp [h2, h3, hrem p h2 h3]
  have hterm (p : ℕ) : p ^ t.factorization p =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
        (p ^ (t.factorization p / 4)) ^ 4 := by
    calc
      _ = p ^ (t.factorization p % 4 + t.factorization p / 4 * 4) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_mul, hsplit]
  have hfull : (∏ p ∈ S, p ^ t.factorization p) = t := by
    calc
      _ = ∏ p ∈ t.factorization.support, p ^ t.factorization p := by
        symm
        apply Finset.prod_subset
        · intro p hp
          simp [S, hp]
        · intro p _ hp
          have hz : t.factorization p = 0 := by
            by_contra h
            exact hp (Finsupp.mem_support_iff.mpr h)
          simp [hz]
      _ = t := Nat.prod_factorization_pow_eq_self ht
  have htwo : (∏ p ∈ S, (if p = 2 then 2 ^ a else 1)) = 2 ^ a := by
    rw [Finset.prod_ite_eq' S 2 (fun _ => 2 ^ a)]
    simp [S]
  have hthree : (∏ p ∈ S, (if p = 3 then 3 ^ b else 1)) = 3 ^ b := by
    rw [Finset.prod_ite_eq' S 3 (fun _ => 3 ^ b)]
    simp [S]
  have hresult : t = 2 ^ a * 3 ^ b * x ^ 4 := by
    calc
      t = ∏ p ∈ S, p ^ t.factorization p := hfull.symm
      _ = ∏ p ∈ S, ((if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
          (p ^ (t.factorization p / 4)) ^ 4) := Finset.prod_congr rfl (fun p _ => hterm p)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, htwo, hthree, Finset.prod_pow]
  have hx : 0 < x := by
    by_contra! hz
    have hzero : x = 0 := by omega
    simp [hzero] at hresult
    exact ht hresult
  exact ⟨a, b, x, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hx, hresult⟩

end MathFleet.W864
