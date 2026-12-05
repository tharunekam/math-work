import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The bipartite Moore bound for quadrilateral-free regular graphs

From either endpoint of an edge, all nonreturning two-step paths end in
the same colour class at distinct vertices. The four-cycle embedding and
the disjointness proof follow W18's two-step counting argument.

Lean formalization by @tharunekam.
-/

section

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

private theorem cycle_four_of_two_common {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective f := by
    intro i j hij
    have hax' := G.ne_of_adj hax
    have hbx' := G.ne_of_adj hbx
    have hay' := G.ne_of_adj hay
    have hby' := G.ne_of_adj hby
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact hax' hij | exact hax' hij.symm
      | exact hbx' hij | exact hbx' hij.symm
      | exact hay' hij | exact hay' hij.symm
      | exact hby' hij | exact hby' hij.symm
      | exact hab hij | exact hab hij.symm | exact hxy hij | exact hxy hij.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simpa [f] using hax
      | simpa [f] using hax.symm
      | simpa [f] using hbx
      | simpa [f] using hbx.symm
      | simpa [f] using hay
      | simpa [f] using hay.symm
      | simpa [f] using hby
      | simpa [f] using hby.symm
  exact ⟨⟨⟨f, fun {i j} hij => hmap i j hij⟩, hinj⟩⟩

/-- In a C₄-free graph a pair of distinct vertices has at most one common neighbor. -/
private theorem common_neighbor_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  exact hC4 (cycle_four_of_two_common G hab hxy hax hbx hay hby)

variable [Fintype V] [DecidableRel G.Adj]

private theorem same_colour {a b c : Bool} (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

section
variable [DecidableEq V]

private theorem deleted_neighbor_sets_disjoint (hC4 : ¬ (cycleGraph 4).IsContained G)
    (v : V) :
    (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => (G.neighborFinset u).erase v) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  have hax' := (Finset.mem_erase.mp hax).2
  have hbx' := (Finset.mem_erase.mp hbx).2
  have heq : v = x := common_neighbor_unique G hC4 hab
    ((G.mem_neighborFinset v a).mp ha).symm ((G.mem_neighborFinset v b).mp hb).symm
    ((G.mem_neighborFinset a x).mp hax') ((G.mem_neighborFinset b x).mp hbx')
  exact (Finset.mem_erase.mp hax).1 heq.symm

end

/-- Each side contains the initial vertex and all distinct nonreturning
two-step endpoints reached from it. -/
private theorem fibre_bound (col : V → Bool) (proper : ∀ {v w}, G.Adj v w → col v ≠ col w)
    {k : ℕ} (regular : ∀ v, G.degree v = k)
    (free : ¬ (cycleGraph 4).IsContained G) (v : V) :
    k * (k - 1) + 1 ≤ (univ.filter (fun x : V => col x = col v)).card := by
  classical
  let side := univ.filter (fun x : V => col x = col v)
  let reached := (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)
  have hsize : reached.card = k * (k - 1) := by
    calc
      _ = ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
        Finset.card_biUnion (deleted_neighbor_sets_disjoint G free v)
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
private theorem bipartite_moore [Nonempty V] (col : V → Bool)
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

end

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hk G _ regular free coloured
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨col, proper⟩ := coloured
  simpa using bipartite_moore G col proper hk regular free
