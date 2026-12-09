import ResidualOddComplete6070
import ResidualNineteenOuter6070
import ResidualSevenRatio6070
import ResidualThirteenRatio6070
import SevenBudget
import DyadicSupportBudget

/-! The outer equation eliminates all three residual cases that survive the
odd-exponent arithmetic below 128 in the R4.H1 stripped problem. -/

namespace ResidualOddGap6070

/-- Every odd exponent satisfying the two exact balances in the registered
R4.H1 branch exceeds 127, uniformly in both finite sets and the core. -/
theorem registered_odd_gt_127 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) : 127 < a := by
  by_contra! hi
  have cases := ResidualOddChains6070.registered_odd_cases_through_127 T S hq ha hi eligible admissible
  have three : 3 ∉ T := fun h => eligible.2.2.2.2 3 h
    (by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1)
  have prime : ∀ p ∈ T, Nat.Prime p := fun p hp => (tp p hp).1
  have oddp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(tp p hp).1,(tp p hp).2.1⟩
  have budget := SevenBudget.dyadic_support_bound T q k j k₀ (hq.odd_of_ne_two q2) oddp outer
  rcases cases with ⟨rfl,rfl,_,rfl,rfl,_⟩ | ⟨rfl,rfl,_,rfl,rfl,_⟩ | ⟨rfl,rfl,_,rfl,rfl,_⟩
  · have b := SevenBudget.support_bound T k oddp (by simpa using outer)
    exact ResidualSevenRatio6070.eleven_core_impossible k T hk
      (fun p hp => ⟨(tp p hp).1,(tp p hp).2.1,fun e => three (e ▸ hp)⟩)
      b.1 b.2 (by simpa using outer)
  · exact ResidualThirteenRatio6070.core_683_impossible k T hk
      (ResidualOuterSupport6070.exceptional_683_support T three prime outer)
      (by omega) (fun h => by have z := budget.2 h; omega) (by simpa using outer)
  · exact ResidualNineteenOuter6070.core_43691_impossible T k hk prime three
      (by omega) (by simpa using outer)

end ResidualOddGap6070
