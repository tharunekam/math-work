import W868Draft.FiveFaceShadow
import W868Draft.NineEdgeColour
import Mathlib.Data.Sym.Sym2

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Actual, nondegenerate graph triangle with labels its three unordered sides. -/
def IsEdgeTriangle (t : Finset (Sym2 V)) : Prop :=
  ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ t = {s(x,y),s(y,z),s(z,x)}

theorem triangle_card {t : Finset (Sym2 V)} (h : IsEdgeTriangle t) : t.card = 3 := by
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := h
  have a : s(x,y) ≠ s(y,z) := by grind [Sym2.eq_iff]
  have b : s(x,y) ≠ s(z,x) := by grind [Sym2.eq_iff]
  have c : s(y,z) ≠ s(z,x) := by grind [Sym2.eq_iff]
  simp [a,b,c]

/-- Make a graph from the *union* of all sides; no assumption that the
ambient graph itself has few edges is used. -/
theorem fold_of_nine_sides [Fintype V] (R : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ R, IsEdgeTriangle t) (cap : (R.biUnion id).card ≤ 9) : Fold R := by
  classical
  let U := R.biUnion id
  let H := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  have sub : H.edgeSet ⊆ (U : Set (Sym2 V)) := by
    rw [show H.edgeSet = (U : Set (Sym2 V)) \ Sym2.diagSet from edgeSet_fromEdgeSet _]
    exact fun _ h => h.1
  let into (e : H.edgeSet) : ↥U := ⟨e.val,sub e.property⟩
  have inj : Function.Injective into := fun _ _ h => Subtype.ext (congrArg (fun q : ↥U => q.val) h)
  have lim := Nat.card_le_card_of_injective into inj
  have bounds : Nat.card H.edgeSet ≤ U.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using lim
  obtain ⟨paint, symm, tri⟩ := W868.NineEdgeColour.folds_all_triangles H (bounds.trans cap)
  let col : Sym2 V → Fin 3 := Sym2.lift ⟨paint,symm⟩
  refine ⟨col, ?_⟩
  intro t ht
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := faces t ht
  have member {q : Sym2 V} (hq : q ∈ ({s(x,y),s(y,z),s(z,x)} : Finset (Sym2 V))) :
      q ∈ U := Finset.mem_biUnion.mpr ⟨_, ht, hq⟩
  have exy : H.Adj x y := ⟨member (by simp),xy⟩
  have eyz : H.Adj y z := ⟨member (by simp),yz⟩
  have ezx : H.Adj z x := ⟨member (by simp),zx⟩
  obtain ⟨ab,bc,ca⟩ := tri x y z exy eyz ezx
  intro a ha b hb ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | exact ab | exact ab.symm | exact bc | exact bc.symm |
      exact ca | exact ca.symm

/-- The lower half of the sharp six-constraint threshold, uniform over
every finite vertex set and every family of actual graph triangles. -/
theorem five_graph_triangles_fold [Fintype V] (F : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ F, IsEdgeTriangle t) (few : F.card ≤ 5) : Fold F := by
  apply five_faces_of_nine_labels F few (fun t ht => triangle_card (faces t ht))
  exact fun R sub cap => fold_of_nine_sides R (fun t ht => faces t (sub ht)) cap

end W868.FiveFace

#print axioms W868.FiveFace.triangle_card
#print axioms W868.FiveFace.fold_of_nine_sides
#print axioms W868.FiveFace.five_graph_triangles_fold
