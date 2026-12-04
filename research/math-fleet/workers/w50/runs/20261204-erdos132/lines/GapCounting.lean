import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Erdos132.ChordSpectrum

open Finset

/-- Count the consecutive matches in one semicircle. Each gap has two
positive integer coordinates. Each short pair occurs at most twice and the
sum of both coordinates over all gaps is bounded by the grid span. -/
theorem bound_gap_count {ι : Type*} (G : Finset ι) (f : ι → ℕ × ℕ) (L N : ℕ)
    (positive : ∀ i ∈ G, 0 < (f i).1 ∧ 0 < (f i).2)
    (span : ∑ i ∈ G, ((f i).1 + (f i).2) ≤ N)
    (atMostTwo : ∀ v ∈ (Icc 1 L ×ˢ Icc 1 L),
      (G.filter (fun i => f i = v)).card ≤ 2) :
    G.card ≤ 2 * L^2 + N / (L+1) := by
  classical
  let box : Finset (ℕ × ℕ) := Icc 1 L ×ˢ Icc 1 L
  let short := G.filter (fun i => f i ∈ box)
  let long := G.filter (fun i => f i ∉ box)
  have eqCard : short.card + long.card = G.card :=
    card_filter_add_card_filter_not ..
  have hs : short.card ≤ 2 * L^2 := by
    calc
      short.card = ∑ v ∈ box, (short.filter (fun i => f i = v)).card :=
        card_eq_sum_card_fiberwise (fun i hi => (mem_filter.mp hi).2)
      _ ≤ ∑ _v ∈ box, 2 := by
        apply sum_le_sum
        intro v hv
        refine (card_le_card ?_).trans (atMostTwo v hv)
        intro i hi
        obtain ⟨hi, eq⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1, eq⟩
      _ = 2 * L^2 := by simp [box, pow_two, Nat.mul_comm]
  have hl : long.card ≤ N / (L+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_succ L)).mpr
    calc
      long.card * (L+1) = ∑ _i ∈ long, (L+1) := by simp
      _ ≤ ∑ i ∈ long, ((f i).1 + (f i).2) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hg, hn⟩ := mem_filter.mp hi
        have hp := positive i hg
        change f i ∉ (Icc 1 L ×ˢ Icc 1 L) at hn
        simp only [mem_product, mem_Icc] at hn
        omega
      _ ≤ ∑ i ∈ G, ((f i).1 + (f i).2) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ N := span
  omega

end Erdos132.ChordSpectrum

#print axioms Erdos132.ChordSpectrum.bound_gap_count
