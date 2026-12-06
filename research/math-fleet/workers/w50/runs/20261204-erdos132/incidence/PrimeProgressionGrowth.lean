import PrimeNumberTheoremAnd.Consequences
import ProgressionBudget

open Finset Filter Asymptotics
namespace Erdos132.PrimeProgressionGrowth

noncomputable abbrev theta := ProgressionBudget.theta
abbrev primes := ProgressionBudget.primes

theorem eventually_linear (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, x ≤ C * theta q a x :=
  ProgressionBudget.eventually_linear q a hq (chebyshev_asymptotic_pnt hq ha hlt)

theorem of_product (q a t n H R : ℕ) (hn : 0 < n) (hh : 0 < H) (ht : t ≤ n)
    (bound : n ^ (primes q a t).card ≤ H ^ (2 * R)) :
    theta q a (t : ℝ) ≤ (2 * R : ℕ) * Real.log H :=
  ProgressionBudget.of_product q a t n H R hn hh ht bound

theorem threshold (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t n H R : ℕ, T ≤ t → t ≤ n → 0 < n → 0 < H →
      n ^ (primes q a t).card ≤ H ^ (2 * R) →
      (t : ℝ) ≤ C * ((2 * R : ℕ) * Real.log H) :=
  ProgressionBudget.threshold q a hq (chebyshev_asymptotic_pnt hq ha hlt)

theorem square_root_rate (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n H R : ℕ, N ≤ n → 0 < H →
      n ^ (primes q a (Nat.sqrt (n-1))).card ≤ H ^ (2 * R) →
      Real.sqrt n ≤ K * (R : ℝ) * Real.log H :=
  ProgressionBudget.square_root_rate q a hq (chebyshev_asymptotic_pnt hq ha hlt)

theorem divergence (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q)
    (H R : ℕ → ℕ) (posH : ∀ᶠ n in atTop, 0 < H n)
    (geometry : ∀ᶠ n in atTop, n ^ (primes q a (Nat.sqrt (n-1))).card ≤ (H n)^(2*R n))
    (slow : (fun n : ℕ => Real.log (H n)) =o[atTop] (fun n : ℕ => Real.sqrt n)) :
    Tendsto R atTop atTop :=
  ProgressionBudget.divergence q a hq (chebyshev_asymptotic_pnt hq ha hlt) H R posH geometry slow

end Erdos132.PrimeProgressionGrowth
#print axioms chebyshev_asymptotic_pnt
#print axioms Erdos132.PrimeProgressionGrowth.eventually_linear
#print axioms Erdos132.PrimeProgressionGrowth.of_product
#print axioms Erdos132.PrimeProgressionGrowth.threshold
#print axioms Erdos132.PrimeProgressionGrowth.square_root_rate
#print axioms Erdos132.PrimeProgressionGrowth.divergence
