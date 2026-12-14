import Mathlib

namespace Erdos552

/-- Counting sides in a connected component of the paired triangle multigraph. -/
theorem cycle_parity_component (f p b r : ℕ)
    (hledger : 3*f = 2*p+b) (hconnected : f ≤ p+1)
    (hboundary : r ≤ b) :
    r ≤ f+2 ∧ r ≤ p+3 := by
  omega

/-- The component debit scaled by the girth, without division or rounding. -/
theorem cycle_parity_girth_component (g f p b r : ℕ)
    (hg : 3 ≤ g) (hr : g ≤ r)
    (hledger : 3*f = 2*p+b) (hconnected : f ≤ p+1)
    (hboundary : r ≤ b) :
    g*f+2*r ≥ g*r ∧ g*p+3*r ≥ g*r := by
  have h := cycle_parity_component f p b r hledger hconnected hboundary
  constructor
  · have h1 := Nat.mul_le_mul_left g h.1
    rw [Nat.mul_add] at h1
    omega
  · have h1 := Nat.mul_le_mul_left g h.2
    rw [Nat.mul_add] at h1
    omega

/-- Summing the girth debits over nonempty parity components. -/
theorem cycle_parity_sum {ι : Type*} (s : Finset ι)
    (g : ℕ) (f p r : ι → ℕ)
    (hf : ∀ i ∈ s, g*r i ≤ g*f i+2*r i)
    (hp : ∀ i ∈ s, g*r i ≤ g*p i+3*r i) :
    g*(∑ i ∈ s, r i) ≤ g*(∑ i ∈ s, f i)+2*(∑ i ∈ s, r i) ∧
    g*(∑ i ∈ s, r i) ≤ g*(∑ i ∈ s, p i)+3*(∑ i ∈ s, r i) := by
  constructor
  · have h := Finset.sum_le_sum (s := s) hf
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h
  · have h := Finset.sum_le_sum (s := s) hp
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- Internal edges are consumed in packets of three or one. -/
theorem triangle_internal_residue (a m r : ℕ) (ha : a=3*m+r) :
    a % 3 ≤ r := by omega

/-- The combined residue and distinct-triangle debit. -/
theorem triangle_cross_residue (cross f r a : ℕ)
    (hcross : cross=3*f+2*r) (ha : a ≤ r) :
    3*f+2*a ≤ cross := by omega

/-- The two-class residue obstruction survives ordinary divisibility. -/
theorem two_class_residue_impossible (m₁ m₂ r₁ r₂ : ℕ)
    (h₁ : 2=3*m₁+r₁) (h₂ : 2=3*m₂+r₂) (hcross : 2=2*(r₁+r₂)) :
    False := by omega

/-- The odd-cycle certificate with one doubled chord. -/
theorem cycle_doubled_chord_impossible (k f p b : ℕ)
    (hk : 5 ≤ k) (hledger : 3*f=2*p+b)
    (hconnected : f ≤ p+1) (hboundary : k ≤ b)
    (hbudget : 2*p ≤ 2) : False := by omega

end Erdos552

#print axioms Erdos552.cycle_parity_component
#print axioms Erdos552.cycle_parity_girth_component
#print axioms Erdos552.cycle_parity_sum
#print axioms Erdos552.triangle_internal_residue
#print axioms Erdos552.triangle_cross_residue
#print axioms Erdos552.two_class_residue_impossible
#print axioms Erdos552.cycle_doubled_chord_impossible
