import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A density-preserving extraction into one bin

This finite weighted argument isolates the concentration step for the
perpendicular-pin research. The bin-counting budget remains an explicit
hypothesis. It is not a geometric reduction of the unrestricted conjecture.
-/

namespace W15DensityPreservingBins

open scoped BigOperators

variable {ι : Type*}

open scoped Classical in
/-- If a bounded family has density delta, at least delta/2 of its
members have weight at least delta*N/2. -/
theorem good_filter_card_lower (A : Finset ι) (weight : ι → ℝ)
    {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hupper : ∀ i ∈ A, weight i ≤ N)
    (hdense : δ * (A.card : ℝ) * N ≤ ∑ i ∈ A, weight i) :
    δ * (A.card : ℝ) / 2 ≤
      ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ) := by
  classical
  have hbase : 0 ≤ δ * N / 2 := by positivity
  have hpoint : ∀ i ∈ A,
      weight i ≤ (if δ * N / 2 ≤ weight i then N else 0) + δ * N / 2 := by
    intro i hi
    by_cases hg : δ * N / 2 ≤ weight i
    · rw [if_pos hg]
      exact (hupper i hi).trans (le_add_of_nonneg_right hbase)
    · rw [if_neg hg, zero_add]
      exact le_of_lt (lt_of_not_ge hg)
  have hsum : (∑ i ∈ A, weight i) ≤
      ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ) * N +
        (A.card : ℝ) * (δ * N / 2) := by
    calc
      (∑ i ∈ A, weight i) ≤
          ∑ i ∈ A, ((if δ * N / 2 ≤ weight i then N else 0) + δ * N / 2) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
  exact le_of_mul_le_mul_left (by nlinarith :
    N * (δ * (A.card : ℝ) / 2) ≤
      N * ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ)) hN

open scoped Classical in
/-- Every subset of the good members retains its pointwise density. -/
theorem good_subfamily_sum_lower (A S : Finset ι) (weight : ι → ℝ)
    {N δ : ℝ}
    (hS : S ⊆ A.filter fun i => δ * N / 2 ≤ weight i) :
    (δ / 2) * (S.card : ℝ) * N ≤ ∑ i ∈ S, weight i := by
  classical
  have hs := Finset.sum_le_sum (s := S) (f := fun _ => δ * N / 2)
    (g := weight) (fun i hi => (Finset.mem_filter.mp (hS hi)).2)
  simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hs

open scoped Classical in
/-- A subfamily-wise bound by four times the largest bin yields a single
bin of size at least delta^2*|A|/16 retaining density delta/2.

The existential bin budget is an explicit combinatorial input. It is
available when a geometric 4*M*N theorem is known and M is attained. -/
theorem exists_dense_bin_subfamily (A : Finset ι) (weight : ι → ℝ)
    (bin : ι → ℕ) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hupper : ∀ i ∈ A, weight i ≤ N)
    (hdense : δ * (A.card : ℝ) * N ≤ ∑ i ∈ A, weight i)
    (hbudget : ∀ S ⊆ A, ∃ k : ℕ,
      (∑ i ∈ S, weight i) ≤
        4 * ((S.filter fun i => bin i = k).card : ℝ) * N) :
    ∃ k : ℕ, ∃ S : Finset ι, S ⊆ A ∧ (∀ i ∈ S, bin i = k) ∧
      δ ^ 2 * (A.card : ℝ) / 16 ≤ (S.card : ℝ) ∧
      (δ / 2) * (S.card : ℝ) * N ≤ ∑ i ∈ S, weight i := by
  classical
  let G := A.filter fun i => δ * N / 2 ≤ weight i
  have hGA : G ⊆ A := Finset.filter_subset _ _
  have hgcard : δ * (A.card : ℝ) / 2 ≤ (G.card : ℝ) :=
    good_filter_card_lower A weight hN hδ hupper hdense
  have hgsum : (δ / 2) * (G.card : ℝ) * N ≤ ∑ i ∈ G, weight i :=
    good_subfamily_sum_lower A G weight (Finset.Subset.refl _)
  obtain ⟨k, hk⟩ := hbudget G hGA
  let S := G.filter fun i => bin i = k
  have hSG : S ⊆ G := Finset.filter_subset _ _
  have hbin : δ * (G.card : ℝ) / 2 ≤ 4 * (S.card : ℝ) :=
    le_of_mul_le_mul_left (by nlinarith :
      N * (δ * (G.card : ℝ) / 2) ≤ N * (4 * (S.card : ℝ))) hN
  have hscaled := mul_le_mul_of_nonneg_left hgcard hδ
  refine ⟨k, S, hSG.trans hGA, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · nlinarith
  · exact good_subfamily_sum_lower A S weight hSG

end W15DensityPreservingBins

#print axioms W15DensityPreservingBins.good_filter_card_lower
#print axioms W15DensityPreservingBins.good_subfamily_sum_lower
#print axioms W15DensityPreservingBins.exists_dense_bin_subfamily
