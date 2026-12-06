import FullPrimeSample
import QuadraticLatticeHeight

namespace Erdos132.QuadraticPrimeSample

open Finset
open Erdos132.DiameterArc (Plane)
open OMA.S_erdos_132 (rareDistances)

/-- All eligible primes p below sqrt(n) contribute to this product bound on
the maximum normalized rare squared distance H. -/
theorem product (c : ℕ) (A : Finset Plane) (site : Plane → QuadraticLatticeHeight.Site) (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y))
    (H : ℕ) (height : ∀ d ∈ rareDistances A, 0 < label d ∧ label d ≤ (H : ℤ))
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ ∃ r : ℤ, (p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬ (p:ℤ) ∣ r)
    (two : 2 ≤ A.card) (small : ∀ p ∈ P, p^2 < A.card) :
    A.card^P.card ≤ H^(2*(rareDistances A).card) := by
  apply FullPrimeSample.product (rareDistances A) label A.card H two height P
    (fun p hp => (eligible p hp).1) small
  intro p hp e bound
  obtain ⟨prime, residue, r, square, unit⟩ := eligible p hp
  exact QuadraticLatticeHeight.witness c A site label metric prime residue square unit e bound

/-- At polynomial rare height n^D, the number of eligible primes with p²<n
is at most 2D times the number of rare distances, for any height exponent D. -/
theorem count (c : ℕ) (A : Finset Plane) (site : Plane → QuadraticLatticeHeight.Site) (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y))
    (D : ℕ) (height : ∀ d ∈ rareDistances A, 0 < label d ∧ label d ≤ (A.card^D : ℕ))
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ ∃ r : ℤ, (p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬ (p:ℤ) ∣ r)
    (two : 2 ≤ A.card) (small : ∀ p ∈ P, p^2 < A.card) :
    P.card ≤ 2*D*(rareDistances A).card :=
  FullPrimeSample.count two (product c A site label metric (A.card^D) height P eligible two small)

end Erdos132.QuadraticPrimeSample
#print axioms Erdos132.QuadraticPrimeSample.product
#print axioms Erdos132.QuadraticPrimeSample.count
