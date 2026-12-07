import DyadicRare
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.ResidueOddCycle

open Finset PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- A two-colouring of a *single* grade maximum in each parent suffices.
Other distances of the same grade need not respect the two-colouring. -/
theorem grade_max_rare {ι κ τ : Type*} (A : Finset Plane)
    (parent : Plane → ι) (child : Plane → κ) (bit : Plane → Bool)
    (grade : ℝ → τ) (k : τ) (d : ℝ)
    (hit : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = d)
    (highest : ∀ x ∈ A, ∀ y ∈ A, grade (dist x y) = k → dist x y ≤ d)
    (distinct_child : ∀ x ∈ A, ∀ y ∈ A, parent x = parent y → child x ≠ child y →
      grade (dist x y) = k)
    (constant : ∀ x ∈ A, ∀ y ∈ A, parent x = parent y → child x = child y → bit x = bit y)
    (cut : ∀ x ∈ A, ∀ y ∈ A, dist x y = d → parent x = parent y ∧ bit x ≠ bit y) :
    d ∈ rareDistances A := by
  classical
  obtain ⟨x,hx,y,hy,ne,eq⟩ := hit
  have pos : 0 < d := eq ▸ dist_pos.mpr ne
  have ub (a : Plane) (ha : a ∈ A) (b : Plane) (hb : b ∈ A)
      (same : parent a = parent b) (diff : bit a ≠ bit b) : dist a b ≤ d := by
    exact highest a ha b hb (distinct_child a ha b hb same
      (fun e => diff (constant a ha b hb same e)))
  have bound := DyadicRare.block_bound A parent bit d pos ub cut
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,eq⟩,pos,bound⟩

/-- Any cyclic residue displacement sum vanishes, before choosing an
oriented representative for each quotient edge. -/
theorem cyclic_sum {ι k : Type*} [Fintype ι] [Field k]
    (next : Equiv.Perm ι) (z : ι → k) (u : k) :
    ∑ i : ι, (z (next i)-z i)/u = 0 := by
  classical
  rw [←Finset.sum_div,Finset.sum_sub_distrib]
  have perm : ∑ i : ι, z (next i) = ∑ i : ι, z i := Equiv.sum_comp next z
  rw [perm,sub_self,zero_div]

/-- The branch surplus in a tree bounds the number of selected levels
when each forces a parent with at least L children. -/
theorem charged_parents {ι : Type*} (parents : Finset ι) (children : ι → ℕ)
    (L n : ℕ) (high : ∀ p ∈ parents, L ≤ children p)
    (total : ∑ p ∈ parents, (children p-1) ≤ n-1) :
    parents.card*(L-1) ≤ n-1 := by
  calc
    parents.card*(L-1) = ∑ _ ∈ parents, (L-1) := by simp
    _ ≤ ∑ p ∈ parents, (children p-1) := sum_le_sum (fun p hp =>
      Nat.sub_le_sub_right (high p hp) 1)
    _ ≤ n-1 := total

#print axioms grade_max_rare
#print axioms cyclic_sum
#print axioms charged_parents

end Erdos132.ResidueOddCycle
