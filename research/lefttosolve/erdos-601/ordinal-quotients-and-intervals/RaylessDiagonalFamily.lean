import ConeObstruction
import RayMapEmbedding
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace OrdinalRay

open SimpleGraph Cardinal Set
open scoped Cardinal

/-- The disjoint union of the cones over a family of graphs on V. -/
def diagonalConeGraph {I V : Type} (G : I → SimpleGraph V) : SimpleGraph (I × Option V) where
  Adj x y := x.1 = y.1 ∧ (vertexCone (G x.1)).Adj x.2 y.2
  symm := ⟨by rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,h⟩; exact ⟨rfl,h.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem diagonalConeGraph_rayless {I V : Type} (G : I → SimpleGraph V) (no : ∀ i, ¬ HasRay (G i)) :
    ¬ HasRay (diagonalConeGraph G) := by
  rintro ⟨f,inj,edges⟩
  let i := (f 0).1
  have constant (n : ℕ) : (f n).1 = i := by
    induction n with
    | zero => rfl
    | succ n ih => exact (edges n).1.symm.trans ih
  apply no i
  apply (vertexCone_ray_iff _).mp
  refine ⟨fun n => (f n).2,fun a b eq => inj (Prod.ext ((constant a).trans (constant b).symm) eq),?_⟩
  intro n
  simpa only [constant n] using (edges n).2

/-- Simultaneous diagonalization. The union has one rayless cone over
each proposed host, and an embedding into that host would embed its cone. -/
theorem diagonalConeGraph_escapes {I V : Type} (G : I → SimpleGraph V) (no : ∀ i, ¬ HasRay (G i))
    (i : I) : ¬ ∃ e : (I × Option V) ↪ V, ∀ {x y}, (diagonalConeGraph G).Adj x y → (G i).Adj (e x) (e y) := by
  rintro ⟨e,maps⟩
  apply rayless_forbids_cone_embedding (G i) (no i)
  refine ⟨⟨fun x => e (i,x),fun a b eq => congrArg Prod.snd (e.injective eq)⟩,?_⟩
  intro x y edge
  exact maps (x := (i,x)) (y := (i,y)) ⟨rfl,edge⟩

/-- No family of at most κ rayless graphs on a fixed infinite carrier
of size κ is universal, even for injective edge-preserving maps. -/
theorem rayless_diagonal_on_same_carrier {I V : Type} [Infinite V] (size : #I ≤ #V)
    (G : I → SimpleGraph V) (no : ∀ i, ¬ HasRay (G i)) :
    ∃ D : SimpleGraph V, ¬ HasRay D ∧
      ∀ i, ¬ ∃ e : V ↪ V, ∀ {x y}, D.Adj x y → (G i).Adj (e x) (e y) := by
  classical
  have κ := Cardinal.aleph0_le_mk V
  have bound : #(I × Option V) ≤ #V := by
    rw [Cardinal.mk_prod,Cardinal.mk_option,Cardinal.add_eq_left κ (Cardinal.one_le_aleph0.trans κ)]
    simpa only [Cardinal.lift_id] using (mul_le_mul' size (le_refl (#V))).trans_eq (Cardinal.mul_eq_self κ)
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp bound
  let D := (diagonalConeGraph G).map j
  refine ⟨D,fun r => diagonalConeGraph_rayless G no ((hasRay_map_embedding_iff _ _).mp r),?_⟩
  rintro i ⟨e,maps⟩
  apply diagonalConeGraph_escapes G no i
  exact ⟨j.trans e,fun edge => maps (SimpleGraph.map_adj_apply.mpr edge)⟩

end OrdinalRay

#print axioms OrdinalRay.diagonalConeGraph_rayless
#print axioms OrdinalRay.diagonalConeGraph_escapes
#print axioms OrdinalRay.rayless_diagonal_on_same_carrier
