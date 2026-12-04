import PatternCapacity

namespace Erdos77TemplateMass

open scoped BigOperators

/-- Weighted census converted into a finite bound on total mass.
The weights need not themselves be Ramsey numbers. -/
theorem weighted_template_mass {I : Type*} (T : SimpleGraph I)
    (A : Finset I) (x y w : I → ℕ) (a b r s K M : ℕ)
    (ha : ∀ i ∈ A, a ≤ x i) (hb : ∀ i ∈ A, b ≤ y i)
    (hw : ∀ i ∈ A, w i ≤ M)
    (hr : K < r*a) (hs : K < s*b)
    (hred : ∀ S : Finset I, T.IsNClique r S → (∑ i ∈ S, x i) ≤ K)
    (hblue : ∀ S : Finset I, Tᶜ.IsNClique s S → (∑ i ∈ S, y i) ≤ K) :
    (∑ i ∈ A, w i) ≤ (SimpleGraph.classicalRamsey r s - 1)*M := by
  classical
  have hc := Erdos77PatternCapacity.weighted_template_count T A x y a b r s K
    ha hb hr hs hred hblue
  calc
    (∑ i ∈ A, w i) ≤ ∑ i ∈ A, M := Finset.sum_le_sum (fun i hi => hw i hi)
    _ = A.card*M := by simp [Nat.mul_comm]
    _ ≤ (SimpleGraph.classicalRamsey r s - 1)*M := Nat.mul_le_mul_right M hc

/-- Low-weight two-sided blocks with capacities at least five. -/
theorem two_sided_five_mass {I : Type*} (T : SimpleGraph I)
    (A : Finset I) (x y w : I → ℕ) (K M : ℕ)
    (ha : ∀ i ∈ A, 5 ≤ x i) (hb : ∀ i ∈ A, 5 ≤ y i)
    (hw : ∀ i ∈ A, w i ≤ M)
    (hred : ∀ S : Finset I, T.IsNClique (K/5+1) S → (∑ i ∈ S, x i) ≤ K)
    (hblue : ∀ S : Finset I, Tᶜ.IsNClique (K/5+1) S → (∑ i ∈ S, y i) ≤ K) :
    (∑ i ∈ A, w i) ≤
      (SimpleGraph.classicalRamsey (K/5+1) (K/5+1) - 1)*M := by
  apply weighted_template_mass T A x y w 5 5 (K/5+1) (K/5+1) K M ha hb hw
  · omega
  · omega
  · exact hred
  · exact hblue

/-- High-red, positive-blue blocks; use complement for high-blue. -/
theorem high_red_sixteen_mass {I : Type*} (T : SimpleGraph I)
    (A : Finset I) (x y w : I → ℕ) (K M : ℕ)
    (ha : ∀ i ∈ A, 16 ≤ x i) (hb : ∀ i ∈ A, 1 ≤ y i)
    (hw : ∀ i ∈ A, w i ≤ M)
    (hred : ∀ S : Finset I, T.IsNClique (K/16+1) S → (∑ i ∈ S, x i) ≤ K)
    (hblue : ∀ S : Finset I, Tᶜ.IsNClique (K+1) S → (∑ i ∈ S, y i) ≤ K) :
    (∑ i ∈ A, w i) ≤
      (SimpleGraph.classicalRamsey (K/16+1) (K+1) - 1)*M := by
  apply weighted_template_mass T A x y w 16 1 (K/16+1) (K+1) K M ha hb hw
  · omega
  · omega
  · exact hred
  · exact hblue

#print axioms weighted_template_mass
#print axioms two_sided_five_mass
#print axioms high_red_sixteen_mass

end Erdos77TemplateMass
