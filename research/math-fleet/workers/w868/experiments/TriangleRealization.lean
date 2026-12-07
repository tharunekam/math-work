import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option warningAsError true

namespace W868.TriangleRealization

open SimpleGraph

variable {V : Type*}

/-- A triangle is represented by three distinct target edges of a common
target triangle. There is no assumption that labels in different source
triangles have distinct images. -/
def RepresentsFace (G : SimpleGraph V) (A B C : Finset V) : Prop :=
  ∃ t : Finset V, G.IsNClique 3 t ∧ A ∈ t.powersetCard 2 ∧ B ∈ t.powersetCard 2 ∧
    C ∈ t.powersetCard 2 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C

def RepresentsFive (G : SimpleGraph V) (edge : Fin 5 → Fin 5 → Finset V) : Prop :=
  ∀ i j k, i < j → j < k → RepresentsFace G (edge i j) (edge i k) (edge j k)

/-- Four distinct edges that pairwise belong to common triangles cannot occur
in a K4-free graph. Their endpoints form a clique, and a three-vertex clique
has only three different edges. -/
theorem four_edges_force_clique (G : SimpleGraph V) (e : Fin 4 → Finset V)
    (injective : Function.Injective e)
    (pair : ∀ i j, ∃ t : Finset V, G.IsNClique 3 t ∧
      e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2) : ¬G.CliqueFree 4 := by
  classical
  let U := Finset.univ.biUnion e
  have into (i : Fin 4) : e i ⊆ U := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have clique : G.IsClique (U : Set V) := by
    intro x hx y hy ne
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨t, ht, ei, ej⟩ := pair i j
    exact ht.isClique ((Finset.mem_powersetCard.mp ei).1 hi)
      ((Finset.mem_powersetCard.mp ej).1 hj) ne
  have sub : Finset.univ.image e ⊆ U.powersetCard 2 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hi, _⟩ := pair i i
    exact Finset.mem_powersetCard.mpr ⟨into i, (Finset.mem_powersetCard.mp hi).2⟩
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ,
    Fintype.card_fin, Finset.card_powersetCard] at num
  have large : 4 ≤ U.card := by
    by_contra small
    have h : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] at num <;> exact absurd num (by decide)
  obtain ⟨t, subU, card⟩ := Finset.exists_subset_card_eq large
  intro free
  apply free t
  refine ⟨?_, card⟩
  intro x hx y hy ne
  exact clique (subU hx) (subU hy) ne

/-- Even a facewise realization of the ten triangles of K5 forces a K4
in the target. The map on the ten edges can identify disjoint source edges. -/
theorem k5_triangles_force_k4 (G : SimpleGraph V) (edge : Fin 5 → Fin 5 → Finset V)
    (faces : RepresentsFive G edge) : ¬G.CliqueFree 4 := by
  let e (i : Fin 4) := edge 0 i.succ
  have increasing (i j : Fin 4) (hij : i < j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    obtain ⟨t, ht, a, b, _, neq, _, _⟩ :=
      faces 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hij)
    exact ⟨neq, t, ht, a, b⟩
  have distinct (i j : Fin 4) (hne : i ≠ j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact increasing i j lt
    · obtain ⟨neq, t, ht, a, b⟩ := increasing j i gt
      exact ⟨neq.symm, t, ht, b, a⟩
  apply four_edges_force_clique G e
  · intro i j same
    exact Classical.byContradiction fun ne => (distinct i j ne).1 same
  · intro i j
    by_cases eq : i = j
    · subst j
      obtain ⟨k, ne⟩ := exists_ne i
      obtain ⟨t, ht, a, _⟩ := (distinct i k ne.symm).2
      exact ⟨t, ht, a, a⟩
    · exact (distinct i j eq).2

end W868.TriangleRealization

#print axioms W868.TriangleRealization.four_edges_force_clique
#print axioms W868.TriangleRealization.k5_triangles_force_k4
