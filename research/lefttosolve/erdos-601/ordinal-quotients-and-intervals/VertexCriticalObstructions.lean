import SeparatedChromaticObstructions

/-! # Vertex-critical chromatic obstructions -/

namespace OrdinalRay

open Set SimpleGraph

/-- From a finite obstruction to n colors, extract an induced (n+1)-chromatic
subgraph every proper induced subgraph of which admits n colors. -/
theorem finite_vertex_critical_obstruction {V : Type} (G : SimpleGraph V) (n : ℕ)
    (L : Finset V) (fail : ¬ (G.induce (L : Set V)).Colorable n) :
    ∃ F : Finset V, F ⊆ L ∧ ¬ (G.induce (F : Set V)).Colorable n ∧
      (G.induce (F : Set V)).Colorable (n+1) ∧
      ∀ T : Finset V, T ⊂ F → (G.induce (T : Set V)).Colorable n := by
  classical
  let W (k : ℕ) := ∃ F : Finset V, F ⊆ L ∧ ¬ (G.induce (F : Set V)).Colorable n ∧ F.card = k
  have ex : ∃ k, W k := ⟨L.card,L,Finset.Subset.refl _,fail,rfl⟩
  obtain ⟨F,sub,hard,card⟩ := Nat.find_spec ex
  have smaller (T : Finset V) (tiny : T ⊂ F) : (G.induce (T : Set V)).Colorable n := by
    by_contra bad
    have lower := Nat.find_min' ex (show W T.card from ⟨T,Finset.Subset.trans (le_of_lt tiny) sub,bad,rfl⟩)
    exact (Finset.card_lt_card tiny).not_ge (card.trans_le lower)
  have nonempty : Nonempty (F : Set V) := by
    by_contra empty
    let : IsEmpty (F : Set V) := not_nonempty_iff.mp empty
    exact hard (Colorable.of_isEmpty _)
  obtain ⟨v⟩ := nonempty
  let T := F.erase v.val
  obtain ⟨c⟩ := smaller T (Finset.erase_ssubset v.property)
  let g (x : (F : Set V)) : Fin (n+1) :=
    if h : x = v then Fin.last n else (c ⟨x.val,Finset.mem_erase.mpr ⟨fun eq => h (Subtype.ext eq),x.property⟩⟩).castSucc
  refine ⟨F,sub,hard,⟨Coloring.mk g ?_⟩,smaller⟩
  intro x y edge
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact (edge.ne (hx.trans hy.symm)).elim
  · simpa [g,hx,hy] using (Fin.castSucc_lt_last (c ⟨y.val,Finset.mem_erase.mpr ⟨fun eq => hy (Subtype.ext eq),y.property⟩⟩)).ne.symm
  · simp [g,hx,hy]
  · intro same
    apply c.valid (show (G.induce (T : Set V)).Adj ⟨x.val,Finset.mem_erase.mpr ⟨fun eq => hx (Subtype.ext eq),x.property⟩⟩
      ⟨y.val,Finset.mem_erase.mpr ⟨fun eq => hy (Subtype.ext eq),y.property⟩⟩ from edge)
    simpa [g,hx,hy] using same

/-- A rayless graph has infinite chromatic number precisely when it contains
pairwise anticomplete, disjoint induced vertex-critical graphs of each positive
finite chromatic number. Each graph loses its obstruction after any proper
vertex deletion. -/
theorem rayless_infinite_chromatic_iff_critical_blocks {V : Type} (G : SimpleGraph V)
    (ray : ¬ HasRay G) :
    (∀ n : ℕ, ¬ G.Colorable n) ↔ ∃ F : ℕ → Finset V,
      (∀ n, ¬ (G.induce (F n : Set V)).Colorable n ∧ (G.induce (F n : Set V)).Colorable (n+1) ∧
        ∀ T : Finset V, T ⊂ F n → (G.induce (T : Set V)).Colorable n) ∧
      ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  constructor
  · intro unbounded
    obtain ⟨L,blocks,apart⟩ := (rayless_infinite_chromatic_iff_separated_obstructions G ray).mp unbounded
    choose F inside critical using fun n => finite_vertex_critical_obstruction G n (L n) (blocks n).2
    exact ⟨F,critical,fun i j ne x hx y hy => apart i j ne x (inside i hx) y (inside j hy)⟩
  · rintro ⟨F,critical,_⟩ n col
    exact (critical n).1 (Colorable.of_hom (Embedding.induce (F n : Set V)).toHom col)

end OrdinalRay

#print axioms OrdinalRay.finite_vertex_critical_obstruction
#print axioms OrdinalRay.rayless_infinite_chromatic_iff_critical_blocks
