import PrimeBands
import SingerElementaryInterval
import FormalConjectures.ErdosProblems.«30»

namespace W866.PrimeBands

private theorem sidon_mono : Monotone Erdos30.h :=
  fun _ _ hab => W38.PrimePowerIntervals.max_interval_mono hab

private theorem prime_seed (p : ℕ) (hp : p.Prime) :
    p+1 ≤ Erdos30.h (p^2-p/2+1) := by
  apply W91.SingerElementaryInterval.prime_power_interval
  exact (isPrimePow_nat_iff p).2 ⟨p, 1, hp, by decide, by simp⟩

/-- Every positive surplus threshold below 5/4 is exceeded on a set
of interval lengths with divergent reciprocal sum. -/
theorem sidon_surplus_reciprocals {c : ℝ} (hc : c < 5/4) :
    ¬ Summable (fun n : ℕ =>
      if Real.sqrt n + c ≤ (Erdos30.h n : ℝ) then 1/(n : ℝ) else 0) :=
  not_summable_below_five_fourths sidon_mono prime_seed hc

/-- The finite lower bound specifies the actual contributing lengths
for any finite list of prime orders at least s. -/
theorem sidon_finite_band_mass (s : ℕ) (hs : 4 ≤ s) (P : Finset Nat.Primes)
    (large : ∀ p ∈ P, s ≤ p.val) :
    (∑ p ∈ P, 1/(p.val : ℝ)) ≤ 2*s*∑ n ∈ P.biUnion (fun p => band s p.val),
      surplusWeight Erdos30.h (5/4-1/(s : ℝ)) n :=
  finite_mass sidon_mono hs prime_seed P large

end W866.PrimeBands

#print axioms W866.PrimeBands.band_surplus
#print axioms W866.PrimeBands.one_band_mass
#print axioms W866.PrimeBands.finite_mass
#print axioms W866.PrimeBands.not_summable_below_five_fourths
#print axioms W866.PrimeBands.sidon_surplus_reciprocals
#print axioms W866.PrimeBands.sidon_finite_band_mass
