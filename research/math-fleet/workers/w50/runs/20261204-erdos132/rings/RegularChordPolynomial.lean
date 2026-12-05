import RegularCyclotomicCosine
import RegularChordFibers
import RegularFoldWeights

namespace Erdos132.RegularChordPolynomial

open Polynomial
open Erdos132.RegularChordOrder (angle sqChord)
open Erdos132.RegularCyclotomicCosine (theta zeta atRoot coefficient radialPolynomial)
open Erdos132.RegularFoldWeights (foldExponent foldIndex folded_exponent_eq fold_bound)

theorem folded_exponent_le {n p k : ℕ} (hp : p ≤ 1) (hk : k<n) :
    foldExponent n p k ≤ n := by
  rw [folded_exponent_eq hp hk]
  exact fold_bound hp hk

/-- Folding raw residue k into the upper semicircle preserves its cosine,
and the coefficient is evaluated at that same folded integer exponent. -/
theorem folded_coefficient {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k<n) :
    atRoot n (coefficient n (foldExponent n p k)) =
      ((2*Real.cos (angle n p k) : ℝ):ℂ) := by
  have b := folded_exponent_le hp hk
  rw [Erdos132.RegularCyclotomicCosine.evaluate_coefficient (n := n) (e := foldExponent n p k) (by omega) (by omega),
    folded_exponent_eq hp hk]
  change ((2*Real.cos (angle n p (min k (n-(k+p)))) : ℝ):ℂ) = _
  rw [(Erdos132.RegularChordOrder.folded_cosine hn hp hk).2]

/-- Integer-coefficient homogeneous quadratic evaluated at one primitive root
for the entire polygon, with no division by a radius. -/
theorem homogeneous_square {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k<n) (r s : ℝ) :
    ((sqChord n p r s k : ℝ):ℂ) = (r:ℂ)^2+(s:ℂ)^2-
      atRoot n (coefficient n (foldExponent n p k))*(r:ℂ)*(s:ℂ) := by
  rw [folded_coefficient hn hp hk]
  unfold sqChord
  push_cast
  ring

/-- A unit-ring squared chord is 2 minus the same root coefficient. -/
theorem normalized_internal {n k : ℕ} (hn : 2 ≤ n) (hk : k<n) :
    ((sqChord n 0 1 1 k : ℝ):ℂ) = 2-atRoot n (coefficient n (foldExponent n 0 k)) := by
  rw [homogeneous_square (p := 0) hn (by decide) hk]
  push_cast
  ring

/-- A normalized cross-ring chord at ratio t is the specialization of
X²-C·X+1, with C an explicitly evaluated integral polynomial in zeta. -/
theorem normalized_cross {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k<n) (t : ℝ) :
    ((sqChord n p t 1 k : ℝ):ℂ) = Polynomial.eval₂ (atRoot n) (t:ℂ)
      (radialPolynomial n (foldExponent n p k)) := by
  rw [homogeneous_square hn hp hk,Erdos132.RegularCyclotomicCosine.evaluate_radial_polynomial]
  push_cast
  ring

/-- The identical certificate polynomial at general positive scale is
multiplied by the squared reference radius. Nonzero scale is sufficient. -/
theorem scaled_relative {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k<n)
    (r s : ℝ) (hs : s ≠ 0) :
    ((sqChord n p r s k : ℝ):ℂ) = (s:ℂ)^2 * Polynomial.eval₂ (atRoot n) ((r:ℂ)/(s:ℂ))
      (radialPolynomial n (foldExponent n p k)) := by
  rw [homogeneous_square hn hp hk,Erdos132.RegularCyclotomicCosine.evaluate_radial_polynomial]
  have nz : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp [nz] <;> ring

end Erdos132.RegularChordPolynomial

#print axioms Erdos132.RegularChordPolynomial.folded_exponent_le
#print axioms Erdos132.RegularChordPolynomial.folded_coefficient
#print axioms Erdos132.RegularChordPolynomial.homogeneous_square
#print axioms Erdos132.RegularChordPolynomial.normalized_internal
#print axioms Erdos132.RegularChordPolynomial.normalized_cross
#print axioms Erdos132.RegularChordPolynomial.scaled_relative
