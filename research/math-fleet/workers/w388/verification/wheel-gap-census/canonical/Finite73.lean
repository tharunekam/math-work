prelude
import Init.Omega
import Init.Data.List.Lemmas
import OrderedCollision
import MaximalCollision
import PrimeProductCover

namespace Wheel73Cover

private def primes : List Nat := Wheel71.oldPrimes ++ [71,73]

private theorem exact_factors (p : Nat) (member : p ∈ primes) :
    p ≤ 73 ∧ WheelPrimeProduct.PrimeTrial p := by
  have all : primes.all (fun d => decide (d ≤ 73) && Wheel71.trialPrime d) = true := by decide
  have each := List.all_eq_true.mp all p member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at each
  exact ⟨each.1, (Wheel71.trial_prime_iff p).mp each.2⟩

/-- A single integer residue covers every one of the first 189 positive
    integers by a prime at most 73. This is the direct arithmetic witness
    required for Green46.IsCoveredByResidues 73 189. -/
theorem explicit_cover_189 :
    ∃ c : Nat, 189 ≤ c ∧ ∀ m, 1 ≤ m → m ≤ 189 →
      ∃ p, p ≤ 73 ∧ WheelPrimeProduct.PrimeTrial p ∧ p ∣ c-m := by
  apply WheelPrimeProduct.cover_from_nonunits primes 73 Wheel73.start 189 (by decide) exact_factors
  intro m hlo hhi unit
  have prod : primes.prod = Wheel73.oldPeriod*73 := by decide
  rw [prod, Wheel73.new_unit_offset_iff m (by omega)] at unit
  omega

#print axioms explicit_cover_189

end Wheel73Cover
