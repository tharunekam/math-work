import OddResidualSupport
import SevenInitialBudget
import SevenHigh

/-! The prime support of an odd-exponent residual balance lifts to the High
checker context and its fourth possible prime, after the three fixed primes
have been restored. The context exposes exactly the assumptions of W43's
validated certificate soundness theorem. -/

namespace MathFleet.W99

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

theorem odd_context {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    SevenHigh.Ctx (restore P) a := by
  have hfull := restored_balance hP E
  obtain ⟨good, hthree⟩ := restored_primes hP
  have hbal : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ restore P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ restore P, p := hfull
  obtain ⟨s1, _, s3, _, _, s6, _, s8⟩ :=
    facts good (prime_dvd_prime_pow (z := 3) (e := 7) (by decide)) hbal
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hx => h (Finset.mem_singleton.mp hx)
  have hbudget : ¬ 3 ^ 7 ∣ ∏ p ∈ restore P, (p + 1) := by
    intro hd
    apply SevenInitialBudget.budget_kernel3 good hthree hbal (Finset.Subset.rfl)
    change 3 * 3 ^ 7 ∣ (2 ^ a + 1) * ∏ p ∈ restore P, (p + 1)
    exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hodd) hd
  exact
    { hP := good
      E := hfull
      s1 := fun c hc hc2 hc3 => s1 c hc hc2 (hn3 hc3)
      s3 := fun c hc hc2 hc3 => s3 c hc hc2 (hn3 hc3)
      s6 := fun c hc hc2 hc3 => s6 c hc hc2 (hn3 hc3)
      hc61 := s8 547 (by decide) (by decide) (hn3 (by decide)) (by decide)
      led := fun hd => hbudget ((show 3 ^ 7 ∣ (3 : ℕ) ^ 8 by decide).trans hd)
      root := Or.inr hbudget
      hm := ha }

theorem odd_next_thirteen {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    SevenHigh.Ctx (restore P) a ∧ SevenHigh.St (restore P) [13,7,5,23,137,547] [3] 14 := by
  obtain ⟨hxs, hsmall⟩ := restored_next hcover hnext
  refine ⟨odd_context ha hodd hP E, hxs, by decide, ?_, hsmall⟩
  intro y hy
  have hy3 : y = 3 := by simpa using hy
  simpa only [hy3] using (restored_primes hP).2

end MathFleet.W99

#print axioms MathFleet.W99.odd_context
#print axioms MathFleet.W99.odd_next_thirteen
