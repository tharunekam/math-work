/- SPDX-License-Identifier: Apache-2.0 -/
import W19StableUltrafilter
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace W19InducedHalfGraph
open W19StableUltrafilter

def incidence : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) → Prop
  | .inl i,.inr j => i≤j
  | .inr j,.inl i => i≤j
  | _,_ => False

def ladder : SimpleGraph (ℕ ⊕ ℕ) where
  Adj := incidence
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) h <;> exact h⟩

theorem induced {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 3) (h : Half G) :
    Nonempty (ladder ↪g G) := by
  obtain ⟨a,b,edge⟩ := h
  have left (i j : ℕ) : ¬G.Adj (a i) (a j) := by
    intro adj
    have hi := ((edge i (max i j)).2 (le_max_left ..)).symm
    have hj := ((edge j (max i j)).2 (le_max_right ..)).symm
    exact G.isIndepSet_neighborSet_of_triangleFree free _ hi hj adj.ne adj
  have right (i j : ℕ) : ¬G.Adj (b i) (b j) := by
    intro adj
    exact G.isIndepSet_neighborSet_of_triangleFree free (a 0)
      ((edge 0 i).2 (Nat.zero_le _)) ((edge 0 j).2 (Nat.zero_le _)) adj.ne adj
  have disjoint (i j : ℕ) : a i ≠ b j := by
    intro eq
    exact right j i (eq ▸ (edge i i).2 le_rfl)
  have ai : Function.Injective a := by
    intro i j eq
    exact le_antisymm ((edge i j).1 (eq.symm ▸ (edge j j).2 le_rfl))
      ((edge j i).1 (eq ▸ (edge i i).2 le_rfl))
  have bi : Function.Injective b := by
    intro i j eq
    exact le_antisymm ((edge i j).1 (eq ▸ (edge i i).2 le_rfl))
      ((edge j i).1 (eq.symm ▸ (edge j j).2 le_rfl))
  let f : ℕ ⊕ ℕ → V := Sum.elim a b
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (ai eq)
    · exact (disjoint i j eq).elim
    · exact (disjoint j i eq.symm).elim
    · exact congrArg Sum.inr (bi eq)
  have rel (u v : ℕ ⊕ ℕ) : G.Adj (f u) (f v) ↔ ladder.Adj u v := by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact iff_false_intro (left i j)
      | inr j => exact edge i j
    | inr i =>
      cases v with
      | inl j => exact (G.adj_comm (b i) (a j)).trans (edge j i)
      | inr j => exact iff_false_intro (right i j)
  exact ⟨⟨⟨f,inj⟩,fun {u v}=>rel u v⟩⟩

theorem half_iff {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 3) :
    Half G ↔ Nonempty (ladder ↪g G) := by
  refine ⟨induced G free,?_⟩
  rintro ⟨e⟩
  exact ⟨fun i=>e (.inl i),fun j=>e (.inr j),fun i j=>e.map_rel_iff⟩

end W19InducedHalfGraph
