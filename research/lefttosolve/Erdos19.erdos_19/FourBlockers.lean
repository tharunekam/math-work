import InjectiveStarLists

namespace W64.PairPalette

open Finset

/-- Two vertex-disjoint pairs leave at most four colors outside the union
of all pair lists. A common heavy blocker contains a point from each pair. -/
theorem four_common_blocking_colors {E : Type*} {n : ℕ} (P : Finset E)
    (tail head : E → Fin n) (H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) {e f : E} (he : e ∈ P) (hf : f ∈ P)
    (separated : Disjoint ({tail e, head e} : Finset (Fin n)) {tail f, head f}) :
    ((univ : Finset (Fin n)) \ P.biUnion (fun a => pairList H c (tail a) (head a))).card ≤ 4 := by
  classical
  let X := heavyColors H c (tail e)
  let Y := heavyColors H c (head e)
  let U := heavyColors H c (tail f)
  let V := heavyColors H c (head f)
  have distinct (x : Fin n) (hx : x ∈ ({tail e, head e} : Finset (Fin n)))
      (y : Fin n) (hy : y ∈ ({tail f, head f} : Finset (Fin n))) : x ≠ y := by
    intro eq
    exact disjoint_left.mp separated hx (eq.symm ▸ hy)
  have xu : (X ∩ U).card ≤ 1 := heavyColors_common_le_one H c linear inj
    (distinct _ (by simp) _ (by simp))
  have xv : (X ∩ V).card ≤ 1 := heavyColors_common_le_one H c linear inj
    (distinct _ (by simp) _ (by simp))
  have yu : (Y ∩ U).card ≤ 1 := heavyColors_common_le_one H c linear inj
    (distinct _ (by simp) _ (by simp))
  have yv : (Y ∩ V).card ≤ 1 := heavyColors_common_le_one H c linear inj
    (distinct _ (by simp) _ (by simp))
  have sub : (univ : Finset (Fin n)) \ P.biUnion (fun a => pairList H c (tail a) (head a)) ⊆
      ((X ∩ U) ∪ (X ∩ V)) ∪ ((Y ∩ U) ∪ (Y ∩ V)) := by
    intro k hk
    have ban := (mem_sdiff.mp hk).2
    have left : k ∉ (univ : Finset (Fin n)) \ (X ∪ Y) := fun h =>
      ban (mem_biUnion.mpr ⟨e, he, h⟩)
    have right : k ∉ (univ : Finset (Fin n)) \ (U ∪ V) := fun h =>
      ban (mem_biUnion.mpr ⟨f, hf, h⟩)
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter] at left right ⊢
    tauto
  have leftSize := card_union_le (X ∩ U) (X ∩ V)
  have rightSize := card_union_le (Y ∩ U) (Y ∩ V)
  have total := card_union_le ((X ∩ U) ∪ (X ∩ V)) ((Y ∩ U) ∪ (Y ∩ V))
  exact (card_le_card sub).trans (by omega)

end W64.PairPalette
