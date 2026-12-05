/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import DisjointStarters

/-!
A single starter for a heavy support reserves as many group elements as that
support has points. At a point, incident pairs need distinct elements outside it.
-/

namespace Erdos19Packing

open Finset

/-- In a family represented by disjoint starters, any heavy support and all
pairs through a given point fit within the n group elements, when the pairs
are counted once and the heavy support is counted by its cardinality. -/
theorem starter_pair_degree_bound {G : Type*} [AddGroup G] {n : ℕ}
    (K : Finset (Finset (Fin n))) (label : Fin n ≃ G) (starters : Finset (Finset G))
    (apart : ∀ B ∈ starters, ∀ D ∈ starters, B ≠ D → Disjoint B D)
    (fit : ∀ A ∈ K, ∃ g : G, ∃ B ∈ starters, ∀ x : Fin n, x ∈ A ↔ -g + label x ∈ B)
    (x : Fin n) (A : Finset (Fin n)) (hA : A ∈ K) (large : 3 ≤ A.card) :
    (K.filter fun P => P.card = 2 ∧ x ∈ P).card + A.card ≤ n := by
  classical
  letI : Fintype G := Fintype.ofEquiv (Fin n) label
  choose shift base inside describes using fun U : K => fit U.val U.property
  have rank (U : K) : (base U).card = U.val.card := by
    let e : Fin n ≃ G := label.trans (Equiv.addLeft (-shift U))
    have same : U.val.map e.toEmbedding = base U := by
      ext y
      obtain ⟨z, rfl⟩ := e.surjective y
      change e.toEmbedding z ∈ U.val.map e.toEmbedding ↔ e z ∈ base U
      rw [mem_map']
      exact describes U z
    rw [← same, card_map]
  let heavy : K := ⟨A, hA⟩
  let P := K.filter fun B => B.card = 2 ∧ x ∈ B
  let row (p : P) : K := ⟨p.val, (mem_filter.mp p.property).1⟩
  let marker (p : P) := -shift (row p) + label x
  have located (p : P) : marker p ∈ base (row p) :=
    (describes (row p) x).mp (mem_filter.mp p.property).2.2
  have outside (p : P) : marker p ∉ base heavy := by
    have different : base (row p) ≠ base heavy := by
      intro equal
      have cards := congrArg Finset.card equal
      simp only [rank] at cards
      have small : (row p).val.card = 2 := (mem_filter.mp p.property).2.1
      have big : 3 ≤ heavy.val.card := large
      omega
    exact disjoint_left.mp (apart _ (inside _) _ (inside _) different) (located p)
  have unique (p q : P) (equal : marker p = marker q) : p = q := by
    have shifts : shift (row p) = shift (row q) :=
      neg_injective (add_right_cancel equal)
    have bases : base (row p) = base (row q) := by
      by_contra diff
      exact disjoint_left.mp (apart _ (inside _) _ (inside _) diff)
        (located p) (equal.symm ▸ located q)
    apply Subtype.ext
    change (row p).val = (row q).val
    ext y
    rw [describes (row p) y, describes (row q) y, shifts, bases]
  let available := (univ : Finset G) \ base heavy
  let assign (p : P) : available :=
    ⟨marker p, mem_sdiff.mpr ⟨mem_univ _, outside p⟩⟩
  have bound : P.card ≤ available.card :=
    card_le_card_of_injective (f := assign) (fun p q h => unique p q (congrArg Subtype.val h))
  have total : (univ : Finset G).card = n := by
    rw [card_univ, ← Fintype.card_congr label, Fintype.card_fin]
  change P.card + heavy.val.card ≤ n
  calc
    P.card + heavy.val.card ≤ available.card + (base heavy).card := by
      rw [rank]
      exact Nat.add_le_add_right bound _
    _ = n := (card_sdiff_add_card_eq_card (subset_univ (base heavy))).trans total

end Erdos19Packing
