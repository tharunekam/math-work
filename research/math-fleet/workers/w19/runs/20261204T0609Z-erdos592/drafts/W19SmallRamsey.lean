/-
SPDX-License-Identifier: Apache-2.0

Elementary positive cases for the canonical Erdős 592 predicate.
The omega case is proved directly from the neighborhood dichotomy and a
finite-avoidance greedy recursion. No infinite Ramsey theorem is invoked.
This file establishes only exponent cases zero and one; it does not settle
exponent two or the complete ClassA literature interface.
-/

import W19OrdinalCoreNarrow
import W19OrdinalFrontier
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

namespace W19SmallRamsey

open Cardinal Ordinal Set W19OrdinalCoreNarrow W19OrdinalFrontier

universe u

/-- Greedily avoid the finitely many earlier vertices and all their finite
neighborhoods. The resulting sequence is injective and has independent range. -/
theorem infinite_independent_of_finite_neighbors {V : Type u} [Infinite V]
    (G : SimpleGraph V) (hfinite : ∀ v, (G.neighborSet v).Finite) :
    ∃ S : Set V, S.Infinite ∧ G.IsIndepSet S := by
  classical
  have pick (s : Finset V) : ∃ v : V, v ∉ s ∧ ∀ w ∈ s, ¬ G.Adj w v := by
    let bad : Set V := (s : Set V) ∪ ⋃ w ∈ (s : Set V), G.neighborSet w
    have hbad : bad.Finite :=
      s.finite_toSet.union (s.finite_toSet.biUnion (fun w _ => hfinite w))
    obtain ⟨v, hv⟩ := hbad.exists_notMem
    refine ⟨v, ?_, ?_⟩
    · intro hvs
      exact hv (Or.inl hvs)
    · intro w hw hadj
      apply hv
      exact Or.inr (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, hadj⟩⟩)
  choose next hnext_notMem hnext_adj using pick
  let chosen : ℕ → Finset V := Nat.rec ∅ (fun _ s => insert (next s) s)
  let f : ℕ → V := fun n => next (chosen n)
  have chosen_succ (n : ℕ) : chosen (n + 1) = insert (f n) (chosen n) := rfl
  have hmono : Monotone chosen := by
    apply monotone_nat_of_le_succ
    intro n
    rw [chosen_succ]
    exact Finset.subset_insert _ _
  have earlier_mem (i j : ℕ) (hij : i < j) : f i ∈ chosen j := by
    apply hmono (Nat.succ_le_of_lt hij)
    rw [chosen_succ]
    exact Finset.mem_insert_self _ _
  have different (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro heq
    have hmem : f j ∈ chosen j := heq ▸ earlier_mem i j hij
    exact hnext_notMem (chosen j) hmem
  have nonadjacent (i j : ℕ) (hij : i < j) : ¬ G.Adj (f i) (f j) :=
    hnext_adj (chosen j) (f i) (earlier_mem i j hij)
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact different i j h heq
    · exact different j i h heq.symm
  refine ⟨Set.range f, Set.infinite_range_of_injective hinj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun heq => hne (congrArg f heq)
  rcases lt_or_gt_of_ne hij with h | h
  · exact nonadjacent i j h
  · exact fun hadj => nonadjacent j i h hadj.symm

/-- A triangle-free graph on an infinite carrier has an infinite independent
set: either one infinite neighborhood works, or all neighborhoods are finite. -/
theorem infinite_independent_of_triangleFree {V : Type u} [Infinite V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ S : Set V, S.Infinite ∧ G.IsIndepSet S := by
  classical
  by_cases h : ∃ v : V, (G.neighborSet v).Infinite
  · obtain ⟨v, hv⟩ := h
    exact ⟨G.neighborSet v, hv, G.isIndepSet_neighborSet_of_triangleFree hG v⟩
  · have hfinite : ∀ v, (G.neighborSet v).Finite := by
      intro v
      by_contra hv
      exact h ⟨v, hv⟩
    exact infinite_independent_of_finite_neighbors G hfinite

/-- Every infinite suborder of a carrier of exact order type omega has that
same order type. The proof retains the order, not just its cardinality. -/
theorem type_eq_omega_of_infinite_subset {V : Type u}
    [LinearOrder V] [WellFoundedLT V] (hV : typeLT V = ω)
    (S : Set V) (hS : S.Infinite) : typeLT S = ω := by
  apply le_antisymm
  · simpa only [hV] using Ordinal.type_set_le S
  · apply Ordinal.aleph0_le_card.mp
    rw [Ordinal.card_type]
    exact Cardinal.infinite_iff.mp hS.to_subtype

/-- The diagonal one-point partition relation. -/
theorem ordinalCardinalRamsey_one :
    OrdinalCardinalRamsey (1 : Ordinal.{u}) 1 3 := by
  classical
  apply (ordinalCardinalRamsey_triangle_iff 1).mpr
  intro G _
  have : Nonempty (1 : Ordinal.{u}).ToType := Cardinal.mk_ne_zero_iff.mp (by simp)
  let v : (1 : Ordinal.{u}).ToType := Classical.choice inferInstance
  refine ⟨{v}, ?_, ?_⟩
  · simp [SimpleGraph.IsIndepSet]
  · exact Ordinal.type_eq_one_of_unique _

/-- The diagonal omega partition relation, using the direct graph argument. -/
theorem ordinalCardinalRamsey_omega :
    OrdinalCardinalRamsey (ω : Ordinal.{u}) ω 3 := by
  classical
  apply (ordinalCardinalRamsey_triangle_iff ω).mpr
  intro G hG
  have : Infinite (ω : Ordinal.{u}).ToType := Cardinal.infinite_iff.mpr (by simp)
  obtain ⟨S, hS, hI⟩ := infinite_independent_of_triangleFree G hG
  exact ⟨S, hI, type_eq_omega_of_infinite_subset (Ordinal.type_toType _) S hS⟩

/-- Verified ClassA instance at exponent zero. -/
theorem Ramsey_zero : Ramsey (0 : Ordinal.{u}) := by
  simpa [Ramsey] using ordinalCardinalRamsey_one.{u}

/-- Verified ClassA instance at exponent one. Exponent two is separate. -/
theorem Ramsey_one : Ramsey (1 : Ordinal.{u}) := by
  simpa [Ramsey] using ordinalCardinalRamsey_omega.{u}

end W19SmallRamsey
