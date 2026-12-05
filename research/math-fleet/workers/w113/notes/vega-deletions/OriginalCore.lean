import C00PrimitiveGuard

namespace VegaCoreEmbedding
open VegaC00Primitive

def original (i j : Fin 13) : Prop := edge i.val j.val=true
instance : DecidableRel original := fun _ _ => inferInstanceAs (Decidable (_=true))

theorem nonedges_have_common_neighbors :
    ∀ i j : Fin 13, ¬original i j → ∃ k, original i k ∧ original j k := by decide +kernel

theorem different_rows : ∀ i j : Fin 13, i≠j → ∃ k,
    (original i k ∧ ¬ original j k) ∨ (original j k ∧ ¬ original i k) := by decide +kernel

/-- On the literal Vega graph, every edge-preserving map into any triangle-free
simple graph reflects adjacency and is injective. The target may be infinite. -/
theorem every_triangle_free_map_is_induced {W : Type*} (B : W → W → Prop)
    (triangleFree : ∀ {a b c}, B a b → B b c → B a c → False)
    (f : Fin 13 → W) (preserves : ∀ i j, original i j → B (f i) (f j)) :
    (∀ i j, original i j ↔ B (f i) (f j)) ∧ Function.Injective f := by
  have reflects (i j : Fin 13) (h : B (f i) (f j)) : original i j := by
    by_contra miss
    obtain ⟨k,ik,jk⟩ := nonedges_have_common_neighbors i j miss
    exact triangleFree h (preserves j k jk) (preserves i k ik)
  refine ⟨fun i j => ⟨preserves i j,reflects i j⟩,?_⟩
  intro i j eq
  by_contra different
  obtain ⟨k,wit⟩ := different_rows i j different
  rcases wit with ⟨ik,nj⟩ | ⟨jk,ni⟩
  · apply nj
    apply reflects j k
    rw [← eq]
    exact preserves i k ik
  · apply ni
    apply reflects i k
    rw [eq]
    exact preserves j k jk

end VegaCoreEmbedding
#print axioms VegaCoreEmbedding.nonedges_have_common_neighbors
#print axioms VegaCoreEmbedding.different_rows
#print axioms VegaCoreEmbedding.every_triangle_free_map_is_induced
