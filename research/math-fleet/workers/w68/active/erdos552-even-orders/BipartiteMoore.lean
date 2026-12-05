import W18Counting
import Mathlib

namespace W68BipartiteMoore

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem same_colour {a b c : Bool} (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Each side contains the initial vertex and all distinct nonreturning
two-step endpoints reached from it. -/
theorem fibre_bound (col : V → Bool) (proper : ∀ {v w}, G.Adj v w → col v ≠ col w)
    {k : ℕ} (regular : ∀ v, G.degree v = k)
    (free : ¬ (cycleGraph 4).IsContained G) (v : V) :
    k * (k - 1) + 1 ≤ (univ.filter (fun x : V => col x = col v)).card := by
  classical
  let side := univ.filter (fun x : V => col x = col v)
  let reached := (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)
  have hsize : reached.card = k * (k - 1) := by
    calc
      _ = ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
        Finset.card_biUnion (W18Counting.deleted_neighbor_sets_disjoint G free v)
      _ = ∑ _u ∈ G.neighborFinset v, (k - 1) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hvu := (G.mem_neighborFinset v u).mp hu
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
          G.card_neighborFinset_eq_degree, regular]
      _ = _ := by simp [G.card_neighborFinset_eq_degree, regular]
  have subset : reached ⊆ side.erase v := by
    intro x hx
    obtain ⟨u, hu, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne, hxu⟩ := Finset.mem_erase.mp hx
    have vu := (G.mem_neighborFinset v u).mp hu
    have ux := (G.mem_neighborFinset u x).mp hxu
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, (same_colour (proper vu) (proper ux)).symm⟩⟩
  have vmem : v ∈ side := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have pos := Finset.card_pos.mpr (show side.Nonempty from ⟨v, vmem⟩)
  have bound := Finset.card_le_card subset
  rw [hsize, Finset.card_erase_of_mem vmem] at bound
  change k * (k - 1) + 1 ≤ side.card
  omega

/-- The usual bipartite Moore bound, stated for the exact non-induced
four-cycle predicate used by the registered problem. -/
theorem bipartite_moore [Nonempty V] (col : V → Bool)
    (proper : ∀ {v w}, G.Adj v w → col v ≠ col w) {k : ℕ} (pos : 0 < k)
    (regular : ∀ v, G.degree v = k) (free : ¬ (cycleGraph 4).IsContained G) :
    2 * (k * (k - 1) + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [regular]; exact pos)
  let side (a : V) := univ.filter (fun x : V => col x = col a)
  have hdis : Disjoint (side v) (side w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact proper hvw ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have cap := Finset.card_le_univ (side v ∪ side w)
  rw [Finset.card_union_of_disjoint hdis] at cap
  have lhs : k * (k - 1) + 1 ≤ (side v).card := fibre_bound G col proper regular free v
  have rhs : k * (k - 1) + 1 ≤ (side w).card := fibre_bound G col proper regular free w
  omega

/-- The upper end of the registered band is strictly below the bipartite
Moore bound once the degree exceeds the stated linear threshold. -/
theorem band_lt_bipartite_order {n k c : ℕ} (large : 4 * (c + 3) + 4 ≤ k)
    (upper : n < (k + c + 3) ^ 2) : n < 2 * (k * (k - 1) + 1) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le large
  have hpred : k - 1 = 4 * (c + 3) + 3 + u := by omega
  rw [hpred, hu]
  rw [hu] at upper
  nlinarith

/-- Consequently, no high-degree counterexample in the registered band
admits a proper two-colouring. -/
theorem square_band_forces_cycle {n k c : ℕ} (large : 4 * (c + 3) + 4 ≤ k)
    (lower : (k + c + 1) ^ 2 ≤ n) (upper : n < (k + c + 3) ^ 2)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (col : Fin n → Bool) (proper : ∀ {v w}, F.Adj v w → col v ≠ col w)
    (regular : ∀ v, F.degree v = k) : (cycleGraph 4).IsContained F := by
  by_contra free
  have hn : 0 < n := by nlinarith
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have cap := bipartite_moore F col proper (by omega : 0 < k) regular free
  rw [Fintype.card_fin] at cap
  exact (Nat.not_lt_of_ge cap) (band_lt_bipartite_order large upper)

end W68BipartiteMoore
