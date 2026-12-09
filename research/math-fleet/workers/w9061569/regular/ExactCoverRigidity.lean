import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Rows of a selected outside column inject into the unused columns of a block. -/
theorem exact_cover_block_injection {Row Col : Type*}
    [DecidableEq Row] [DecidableEq Col]
    (R : Finset Row) (B P : Finset Col) (sel : Row → Col)
    (hsel : ∀ r ∈ R, sel r ∈ B)
    (havoid : ∀ r ∈ R, sel r ∉ P)
    (hinj : Set.InjOn sel (↑R : Set Row)) :
    R.card + (B ∩ P).card ≤ B.card := by
  have hdisj : Disjoint (R.image sel) (B ∩ P) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact havoid r hr (Finset.mem_inter.mp hy).2
  have hsub : R.image sel ∪ (B ∩ P) ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact hsel r hr
    · exact (Finset.mem_inter.mp hx).1
  have hcard : (R.image sel).card = R.card :=
    Finset.card_image_of_injOn hinj
  calc
    R.card + (B ∩ P).card = (R.image sel ∪ (B ∩ P)).card := by
      rw [Finset.card_union_of_disjoint hdisj, hcard]
    _ ≤ B.card := Finset.card_le_card hsub

/-- Sum the unused-column bounds across the partition of a mixed exact cover. -/
theorem mixed_exact_cover_budget {ι : Type*} [Fintype ι]
    (D σ s : ℕ) (p b : ι → ℕ)
    (hp : ∀ i, p i + σ ≤ b i)
    (hcover : s ≤ D * ∑ i, p i) :
    s + D * (Fintype.card ι * σ) ≤ D * ∑ i, b i := by
  classical
  have hsum : (∑ i, (p i + σ)) ≤ ∑ i, b i :=
    Finset.sum_le_sum fun i _ => hp i
  have hsum' : (∑ i, p i) + Fintype.card ι * σ ≤ ∑ i, b i := by
    simpa [Finset.sum_add_distrib, nsmul_eq_mul, Nat.mul_comm] using hsum
  calc
    s + D * (Fintype.card ι * σ) ≤
        D * (∑ i, p i) + D * (Fintype.card ι * σ) :=
      Nat.add_le_add_right hcover _
    _ = D * ((∑ i, p i) + Fintype.card ι * σ) := by rw [Nat.mul_add]
    _ ≤ D * ∑ i, b i := Nat.mul_le_mul_left D hsum'

/-- The dense-incidence certificate rules out the block budgets of a mixed cover. -/
theorem no_mixed_cover_of_dense_incidence {ι : Type*} [Fintype ι]
    (D σ s : ℕ) (p b : ι → ℕ)
    (hcover : s ≤ D * ∑ i, p i)
    (hstrict : D * (∑ i, b i) < s + D * (Fintype.card ι * σ)) :
    ¬ (∀ i, p i + σ ≤ b i) := by
  intro hp
  exact (not_lt_of_ge (mixed_exact_cover_budget D σ s p b hp hcover)) hstrict

/-- Transfer the exact-cover obstruction back through the deleted rows and columns. -/
theorem exact_cover_threshold_transfer (D m b p a s sp σ : ℝ)
    (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hs : s-D*p ≤ sp) (hσ : D-a-p ≤ σ)
    (hbudget : sp ≤ D*(b-p-m*σ)) :
    s ≤ D*(b-m*D+m*a+m*p) := by
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hm) hD
  nlinarith only [hs, hbudget, hh]

end Erdos552

#print axioms Erdos552.exact_cover_block_injection
#print axioms Erdos552.mixed_exact_cover_budget
#print axioms Erdos552.no_mixed_cover_of_dense_incidence
#print axioms Erdos552.exact_cover_threshold_transfer
