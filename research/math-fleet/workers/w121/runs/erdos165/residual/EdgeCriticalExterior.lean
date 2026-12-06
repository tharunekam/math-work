import Mathlib

namespace Erdos165.EdgeCriticalExterior

variable {V : Type*} [DecidableEq V]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

noncomputable def pool (E : V → V → Prop) (T X : Finset V) : Finset V := by
  classical
  exact T.filter (fun z => ∃ x ∈ X, E x z)

theorem mem_pool (E : V → V → Prop) (T X : Finset V) (z : V) :
    z ∈ pool E T X ↔ z ∈ T ∧ ∃ x ∈ X, E x z := by
  classical
  simp [pool]

/-- Replacing a conflict pool in a maximum set T plus one vertex. -/
theorem replacement_pool (E : V → V → Prop) {u : V} {T X : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (hloop : ¬ E u u)
    (hT : Independent E T) (hX : Independent E X)
    (huT : u ∉ T) (huX : u ∉ X) (hd : Disjoint T X)
    (hu : ∀ z ∈ T, ¬ E u z) (hux : ∀ z ∈ X, ¬ E u z)
    (hcap : ∀ I : Finset V, Independent E I → I.card ≤ T.card + 1) :
    X.card ≤ (pool E T X).card := by
  classical
  let P := pool E T X
  have hP : P ⊆ T := by
    intro z hz
    exact ((mem_pool E T X z).mp hz).1
  have cross : ∀ x ∈ X, ∀ z ∈ T \ P, ¬ E x z := by
    intro x hx z hz hxz
    have hz' := Finset.mem_sdiff.mp hz
    exact hz'.2 ((mem_pool E T X z).mpr ⟨hz'.1, x, hx, hxz⟩)
  have hJ : Independent E ((T \ P) ∪ X) := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hT x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    · intro hxy
      exact cross y hy x hx (symm _ _ hxy)
    · exact cross x hx y hy
    · exact hX x hx y hy
  have huJ : u ∉ (T \ P) ∪ X := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact huT (Finset.mem_sdiff.mp h).1
    · exact huX h
  have huavoid : ∀ z ∈ (T \ P) ∪ X, ¬ E u z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hu z (Finset.mem_sdiff.mp hz).1
    · exact hux z hz
  have hI : Independent E (insert u ((T \ P) ∪ X)) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with hxu | hx
    · subst x
      rcases Finset.mem_insert.mp hy with hyu | hy
      · subst y
        exact hloop
      · exact huavoid y hy
    · rcases Finset.mem_insert.mp hy with hyu | hy
      · subst y
        intro hxu
        exact huavoid x hx (symm _ _ hxu)
      · exact hJ x hx y hy
  have hdisj : Disjoint (T \ P) X := by
    rw [Finset.disjoint_left]
    intro z hz hzx
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hz).1 hzx
  have hb := hcap _ hI
  rw [Finset.card_insert_of_notMem huJ, Finset.card_union_of_disjoint hdisj] at hb
  have hp := Finset.card_sdiff_add_card_eq_card hP
  change X.card ≤ P.card
  omega

/-- Each exterior witness for a critical edge supplies the Hall inequality
for all subsets of the opposite endpoint's neighborhood. -/
theorem edge_pool (E : V → V → Prop) {u v : V} {T X : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (triangle : ∀ x y z, ¬ (E x y ∧ E y z ∧ E z x))
    (hloop : ¬ E u u) (huv : E u v)
    (hT : Independent E T)
    (havoid : ∀ z ∈ T, ¬ E u z ∧ ¬ E v z)
    (hX : ∀ x ∈ X, x ≠ u ∧ E v x)
    (hcap : ∀ I : Finset V, Independent E I → I.card ≤ T.card + 1) :
    X.card ≤ (pool E T X).card := by
  apply replacement_pool E symm hloop hT
  · intro x hx y hy hxy
    exact triangle v x y ⟨(hX x hx).2, hxy, symm _ _ (hX y hy).2⟩
  · intro hu
    exact (havoid u hu).2 (symm _ _ huv)
  · intro hu
    exact (hX u hu).1 rfl
  · rw [Finset.disjoint_left]
    intro z hz hzx
    exact (havoid z hz).2 (hX z hzx).2
  · intro z hz
    exact (havoid z hz).1
  · intro z hz huz
    exact triangle u v z ⟨huv, (hX z hz).2, symm _ _ huz⟩
  · exact hcap

/-- Complete cross adjacency makes the two independently required
exterior conflict pools disjoint, and hence adds their lower bounds. -/
theorem complete_cross_pool (E : V → V → Prop) {T X Y : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (triangle : ∀ x y z, ¬ (E x y ∧ E y z ∧ E z x))
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, E x y)
    (hx : X.card ≤ (pool E T X).card)
    (hy : Y.card ≤ (pool E T Y).card) :
    X.card + Y.card ≤ ((pool E T X) ∪ (pool E T Y)).card ∧
    ((pool E T X) ∪ (pool E T Y)) ⊆ T := by
  classical
  have hd : Disjoint (pool E T X) (pool E T Y) := by
    rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨_, x, hx', hxz⟩ := (mem_pool E T X z).mp hz
    obtain ⟨_, y, hy', hyz⟩ := (mem_pool E T Y z).mp hw
    exact triangle x y z ⟨hcross x hx' y hy', hyz, symm _ _ hxz⟩
  constructor
  · rw [Finset.card_union_of_disjoint hd]
    omega
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ((mem_pool E T X z).mp hz).1
    · exact ((mem_pool E T Y z).mp hz).1

theorem biclique_exterior_bound (E : V → V → Prop) {T X Y : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (triangle : ∀ x y z, ¬ (E x y ∧ E y z ∧ E z x))
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, E x y)
    (hx : X.card ≤ (pool E T X).card)
    (hy : Y.card ≤ (pool E T Y).card) :
    X.card + Y.card ≤ T.card := by
  obtain ⟨h, hs⟩ := complete_cross_pool E symm triangle hcross hx hy
  exact h.trans (Finset.card_le_card hs)

/-- The retained row and column degrees at an incidence edge cannot
exceed the original boundary size plus one. -/
theorem incidence_degree_bound (E : V → V → Prop) {T X A P : Finset V}
    (hA : A ⊆ P) (hpool : pool E T X ⊆ P \ A)
    (hx : X.card ≤ (pool E T X).card) :
    A.card + (X.card + 1) ≤ P.card + 1 := by
  have h := Finset.card_le_card hpool
  have h' := Finset.card_sdiff_add_card_eq_card hA
  omega

/-- Sum the pointwise incidence constraint over the retained edge set. -/
theorem sum_incidence_bound {U W : Type*} (edges : Finset (U × W))
    (r : U → ℕ) (c : W → ℕ) (d : ℕ)
    (h : ∀ e ∈ edges, r e.1 + c e.2 ≤ d+1) :
    (∑ e ∈ edges, (r e.1 + c e.2)) ≤ edges.card * (d+1) := by
  calc
    (∑ e ∈ edges, (r e.1 + c e.2)) ≤ ∑ _e ∈ edges, (d+1) :=
      Finset.sum_le_sum h
    _ = edges.card * (d+1) := by simp

end Erdos165.EdgeCriticalExterior

#print axioms Erdos165.EdgeCriticalExterior.mem_pool
#print axioms Erdos165.EdgeCriticalExterior.replacement_pool
#print axioms Erdos165.EdgeCriticalExterior.edge_pool
#print axioms Erdos165.EdgeCriticalExterior.complete_cross_pool
#print axioms Erdos165.EdgeCriticalExterior.biclique_exterior_bound
#print axioms Erdos165.EdgeCriticalExterior.incidence_degree_bound
#print axioms Erdos165.EdgeCriticalExterior.sum_incidence_bound
