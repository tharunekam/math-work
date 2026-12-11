import Mathlib

/-! Scalar finite-sum lemmas for the translation-invariant directional leave
difference-set argument. The graph and character arguments are separate. -/

namespace Erdos552.FiberMultiplicity

theorem even_nonneg_gap (n : ℤ) (hn : 0 ≤ n) (he : 2 ∣ n) :
    0 ≤ n * (n - 2) := by
  obtain ⟨a, ha⟩ := he
  by_cases hz : n = 0
  · simp [hz]
  · have h2 : 2 ≤ n := by omega
    exact mul_nonneg hn (sub_nonneg.mpr h2)

theorem even_multiplicity_rigidity {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (hn : ∀ i, 0 ≤ n i) (he : ∀ i, 2 ∣ n i)
    (hs : (∑ i, n i * (n i - 1)) = ∑ i, n i) :
    ∀ i, n i = 0 ∨ n i = 2 := by
  classical
  have hsum : (∑ i, n i * (n i - 2)) = 0 := by
    calc
      (∑ i, n i * (n i - 2)) = ∑ i, (n i * (n i - 1) - n i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  intro i
  have hle : n i * (n i - 2) ≤ ∑ j, n j * (n j - 2) :=
    Finset.single_le_sum (f := fun j => n j * (n j - 2))
      (fun j _ => even_nonneg_gap (n j) (hn j) (he j)) (Finset.mem_univ i)
  rw [hsum] at hle
  have hz := le_antisymm hle (even_nonneg_gap (n i) (hn i) (he i))
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem difference_mod_four (q z : ℤ) (h : q - 3 = 4 * z) :
    q % 4 = 3 := by omega

end Erdos552.FiberMultiplicity

#print axioms Erdos552.FiberMultiplicity.even_nonneg_gap
#print axioms Erdos552.FiberMultiplicity.even_multiplicity_rigidity
#print axioms Erdos552.FiberMultiplicity.difference_mod_four
