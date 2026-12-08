import WitegDonorFilter
import Mathlib.FieldTheory.Finite.Basic

/-! Admissibility of ordinary primes in the H3 reference program's Fermat filter. -/
namespace WitegPrimeFilter

theorem permitted_prime {w p : ℕ} (hp : p.Prime) (large : 2100 ≤ p) (ne : p ≠ w)
    (saturated : ∀ q ∈ [3,5,7,19], ¬q ∣ p+1) :
    WitegDonorFilter.permitted w p = true := by
  apply WitegDonorFilter.permitted_of_tests large ne saturated
  intro a ha
  have bounds : a ≠ 0 ∧ a ≤ 11 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  have cop := (Nat.coprime_of_lt_prime bounds.1 (by omega : a < p) hp).symm
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp cop
  change a^(p-1) % p = 1 % p at h
  simpa only [Nat.mod_eq_of_lt (by omega : 1 < p)] using h

end WitegPrimeFilter
