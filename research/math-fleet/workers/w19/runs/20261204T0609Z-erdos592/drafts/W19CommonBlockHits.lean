/- SPDX-License-Identifier: Apache-2.0 -/
import W19CommonTwoHop

namespace W19CommonBlockHits
open Ordinal Set W19PrincipalResidual
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Simultaneous hitting of independent blocks of localized threshold rank.
The blocks need not be neighborhoods of designated centers. -/
def hit (G : SimpleGraph V) (R : Set V) : List (Set V) → Set V → Set V
  | [], T => T
  | B :: L, T => hit G R L (T \\ residual G R B)

omit [LinearOrder V] [WellFoundedLT V] in
theorem mem_hit (G : SimpleGraph V) (R : Set V) (L : List (Set V))
    (T : Set V) (y : V) : y ∈ hit G R L T ↔
    y ∈ T ∧ ∀ B ∈ L, y ∉ residual G R B := by
  induction L generalizing T with
  | nil => simp [hit]
  | cons B L ih =>
    rw [hit, ih]
    simp only [Set.mem_sdiff, List.mem_cons]
    constructor
    · rintro ⟨⟨hy,hB⟩,hL⟩
      refine ⟨hy,fun C hC => ?_⟩
      rcases hC with rfl | hC
      · exact hB
      · exact hL C hC
    · rintro ⟨hy,h⟩
      exact ⟨⟨hy,h B (Or.inl rfl)⟩,fun C hC => h C (Or.inr hC)⟩

theorem hit_full {a : Ordinal.{u}} (hV : typeLT V = ω^a)
    (G : SimpleGraph V) (R : Set V) (L : List (Set V))
    (small : ∀ B ∈ L, typeLT (residual G R B) < typeLT V)
    (T : Set V) (full : typeLT T = typeLT V) :
    typeLT (hit G R L T) = typeLT V := by
  induction L generalizing T with
  | nil => exact full
  | cons B L ih =>
    exact ih (fun C hC => small C (List.mem_cons_of_mem B hC)) _
      ((W19NeighborhoodPruning.delete_small hV T (full.trans hV) _
        ((small B (by simp)).trans_eq hV)).trans hV.symm)

/-- The same localized reservoir simultaneously meets every member of
every finite list of independent blocks, even after deleting a small
set of forbidden endpoints. -/
theorem localized [Countable V] [Nonempty V] {γ : Ordinal.{u}}
    (hV : typeLT V = ω^(ω^γ))
    (G : SimpleGraph V) (S : Set V)
    (full : typeLT S = typeLT V)
    (no : ∀ I ⊆ S, G.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ R ⊆ S, typeLT R = typeLT V ∧ ∃ θ < typeLT V,
      ∀ (L : List (Set V)),
      (∀ B ∈ L, B ⊆ R ∧ G.IsIndepSet B ∧ θ ≤ typeLT B) →
      ∀ T ⊆ R, typeLT T = typeLT V →
      ∀ D : Set V, typeLT D < typeLT V →
      typeLT {y : V | y ∈ T ∧ y ∉ D ∧ ∀ B ∈ L, ∃ x ∈ B, G.Adj x y}
        = typeLT V := by
  classical
  obtain ⟨R,hRS,hR,θ,hθ,stop⟩ := localize hV G S full no
  refine ⟨R,hRS,hR,θ,hθ,?_⟩
  intro L hL T hTR hT D hD
  have small (B : Set V) (hB : B ∈ L) :
      typeLT (residual G R B) < typeLT V :=
    stop B (hL B hB).1 (hL B hB).2.1 (hL B hB).2.2
  have hTD : typeLT (T \\ D : Set V) = typeLT V :=
    (W19NeighborhoodPruning.delete_small hV T (hT.trans hV) D
      (hD.trans_eq hV)).trans hV.symm
  have hf := hit_full hV G R L small (T \\ D) hTD
  have eq : hit G R L (T \\ D) =
      {y : V | y ∈ T ∧ y ∉ D ∧ ∀ B ∈ L, ∃ x ∈ B, G.Adj x y} := by
    ext y
    rw [mem_hit]
    constructor
    · rintro ⟨⟨hy,hd⟩,hh⟩
      refine ⟨hy,hd,fun B hB => ?_⟩
      by_contra! bad
      exact hh B hB ⟨hTR hy,bad⟩
    · rintro ⟨hy,hd,hh⟩
      refine ⟨⟨hy,hd⟩,fun B hB hn => ?_⟩
      obtain ⟨x,hx,hxy⟩ := hh B hB
      exact hn.2 x hx hxy
  rwa [eq] at hf

/-- If prescribed blocks are disjoint, a single endpoint hitting each
has a distinct neighbor for each block. This allows arbitrary finite
multiplicity, without assuming a common choice of intermediate vertex. -/
omit [LinearOrder V] [WellFoundedLT V] in
theorem distinct_witnesses (G : SimpleGraph V) {ι : Type*} (B : ι → Set V)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (y : V) (hits : ∀ i, ∃ x ∈ B i, G.Adj x y) :
    ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ B i ∧ G.Adj (f i) y := by
  classical
  choose f hf ha using hits
  refine ⟨f,?_,fun i => ⟨hf i,ha i⟩⟩
  intro i j eq
  by_contra h
  exact (Set.disjoint_left.mp (disj i j h)) (hf i) (eq.symm ▸ hf j)

end W19CommonBlockHits
