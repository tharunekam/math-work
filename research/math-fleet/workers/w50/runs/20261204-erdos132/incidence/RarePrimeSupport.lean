import QuadraticLatticeHeight

namespace Erdos132.RarePrimeSupport

open Finset
open Erdos132.DiameterArc (Plane)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical BigOperators

/-- The inert primes used by the norm x² + c y². A fixed c > 0 has arbitrarily
large finite subsets of these primes. -/
def Eligible (c p : ℕ) : Prop :=
  p.Prime ∧ p % 4 = 3 ∧ ∃ r : ℤ, (p : ℤ) ∣ r^2 - (c : ℤ) ∧ ¬ (p : ℤ) ∣ r

/-- Every finite collection of eligible primes whose squares divide z has at
most K elements. The size of z and the individual prime exponents are unrestricted. -/
def Sparse (c K : ℕ) (z : ℤ) : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, Eligible c p ∧ (p : ℤ)^2 ∣ z) → T.card ≤ K

/-- Each eligible prime below the congruence collision threshold is charged
to a globally rare distance. Count the actual distinct prime divisors, allowing
several primes to select the same distance. -/
theorem incidence_bound (c : ℕ) (A : Finset Plane) (site : Plane → QuadraticLatticeHeight.Site)
    (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y))
    (P : Finset ℕ) (eligible : ∀ p ∈ P, Eligible c p) (small : ∀ p ∈ P, p^2 < A.card) :
    P.card ≤ ∑ d ∈ rareDistances A, (P.filter fun p : ℕ => (p : ℤ)^2 ∣ label d).card := by
  classical
  let F (d : ℝ) : Finset ℕ := P.filter (fun p : ℕ => (p : ℤ)^2 ∣ label d)
  have cover : P ⊆ (rareDistances A).biUnion F := by
    intro p hp
    obtain ⟨prime, residue, r, square, unit⟩ := eligible p hp
    obtain ⟨d, hd, divides⟩ := QuadraticLatticeHeight.witness c A site label metric
      prime residue square unit 1 (by simpa using small p hp)
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hp, by simpa using divides⟩⟩
  exact (card_le_card cover).trans card_biUnion_le

theorem count (c K : ℕ) (A : Finset Plane) (site : Plane → QuadraticLatticeHeight.Site)
    (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y))
    (P : Finset ℕ) (eligible : ∀ p ∈ P, Eligible c p) (small : ∀ p ∈ P, p^2 < A.card)
    (sparse : ∀ d ∈ rareDistances A, Sparse c K (label d)) :
    P.card ≤ K * (rareDistances A).card := calc
  _ ≤ ∑ d ∈ rareDistances A, (P.filter fun p : ℕ => (p : ℤ)^2 ∣ label d).card :=
    incidence_bound c A site label metric P eligible small
  _ ≤ ∑ _d ∈ rareDistances A, K := by
    apply sum_le_sum
    intro d hd
    apply sparse d hd
    intro p hp
    obtain ⟨inP, divides⟩ := mem_filter.mp hp
    exact ⟨eligible p inP, divides⟩
  _ = _ := by simp [Nat.mul_comm]

/-- Uniform divergence for a fixed quadratic norm and bounded eligible-prime
support on rare labels, with arbitrary coordinate spread and label height. -/
theorem eventually_many (c K m : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card →
      ∀ (site : Plane → QuadraticLatticeHeight.Site) (label : ℝ → ℤ),
      (∀ x ∈ A, ∀ y ∈ A, label (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y)) →
      (∀ d ∈ rareDistances A, Sparse c K (label d)) → m ≤ (rareDistances A).card := by
  obtain ⟨P, size, eligible⟩ := ImaginaryQuadraticInert.inert_list c (K*(m-1)+1) hc
  refine ⟨P.sup (fun p => p^2) + 1, ?_⟩
  intro A large site label metric sparse
  have small (p : ℕ) (hp : p ∈ P) : p^2 < A.card :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun q : ℕ => q^2) hp)) large
  have parts := count c K A site label metric P eligible small sparse
  rw [size] at parts
  by_contra! few
  have scaled := Nat.mul_le_mul_left K (show (rareDistances A).card ≤ m-1 by omega)
  omega

end Erdos132.RarePrimeSupport

#print axioms Erdos132.RarePrimeSupport.incidence_bound
#print axioms Erdos132.RarePrimeSupport.count
#print axioms Erdos132.RarePrimeSupport.eventually_many
