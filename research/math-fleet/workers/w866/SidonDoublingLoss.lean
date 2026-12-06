import HarmonicDoubling
import BoseChowlaField
import CanonicalLindstrom
import FormalConjectures.ErdosProblems.«30»

namespace W866.HarmonicDoubling

/-- The nonnegative series of doubling losses of the actual Sidon extremal
function, weighted by the inverse square-root index, diverges. -/
theorem sidon_doubling_losses :
    ¬ Summable (fun n : ℕ =>
      max 0 (2 * (Erdos30.h (n ^ 2) : ℝ) - (Erdos30.h ((2*n)^2) : ℝ)) / n) := by
  apply not_summable_lossRate (F := fun n => Erdos30.h (n^2))
  · exact W91.CanonicalLindstrom.square_upper
  · intro p hp
    simpa using W38.BoseChowlaField.primePower_square_lower p 1 hp (by decide)

/-- A finite quantitative lower bound for the harmonic mass of the actual losses. -/
theorem sidon_finite_prime_mass (X : ℕ) (P : Finset Nat.Primes)
    (bounded : ∀ p ∈ P, p.val ≤ X) :
    (∑ p ∈ P, 1/(p.val : ℝ)) ≤ ∑ n ∈ Finset.range (16*X^2),
      max 0 (2*(Erdos30.h (n^2) : ℝ) - Erdos30.h ((2*n)^2)) / n := by
  apply finite_prime_mass (F := fun n => Erdos30.h (n^2)) _ _ X P bounded
  · exact W91.CanonicalLindstrom.square_upper
  · intro p hp
    simpa using W38.BoseChowlaField.primePower_square_lower p 1 hp (by decide)

end W866.HarmonicDoubling
