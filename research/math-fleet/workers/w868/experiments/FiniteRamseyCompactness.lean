import FormalConjectures.ErdosProblems.«595»
import Mathlib.Combinatorics.Compactness

namespace W868

open SimpleGraph

def RamseyTriangle {V A : Type*} (G : SimpleGraph V) (c : Sym2 V → A) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ c s(x,y) = c s(x,z) ∧ c s(x,y) = c s(y,z)

private theorem cover_of_no_ramsey_triangle {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (c : Sym2 V → Fin (k + 1)) (safe : ∀ x y z, ¬ RamseyTriangle G c x y z) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let layer (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ (c s(x,y)).val = n
    symm := ⟨fun x y h => ⟨h.1.symm, by
      rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
      exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨layer, ?_, ?_⟩
  · intro n t h
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp h
    exact safe x y z ⟨xy.1,xz.1,yz.1,Fin.ext (xy.2.trans xz.2.symm),Fin.ext (xy.2.trans yz.2.symm)⟩
  · ext x y
    rw [SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨(c s(x,y)).val, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- If every coloring of a triple system by one fixed finite type has a
monochromatic triple, finitely many labels already witness this. -/
theorem finite_triple_obstruction {X A : Type*} [Finite A] (T : X → X → X → Prop)
    (hard : ∀ c : X → A, ∃ x y z, T x y z ∧ c x = c y ∧ c x = c z) :
    ∃ S : Finset X, ∀ c : S → A,
      ∃ x y z : S, T x y z ∧ c x = c y ∧ c x = c z := by
  classical
  by_contra noSet
  have available (S : Finset X) : ∃ c : S → A,
      ∀ x y z : S, T x y z → c x = c y → c x = c z → False := by
    have lacks : ¬ ∀ c : S → A, ∃ x y z : S, T x y z ∧ c x = c y ∧ c x = c z :=
      fun force => noSet ⟨S, force⟩
    obtain ⟨c, blocks⟩ := not_forall.mp lacks
    exact ⟨c, fun x y z tri ab ac => blocks ⟨x,y,z,tri,ab,ac⟩⟩
  choose color safe using available
  obtain ⟨c, agree⟩ := Finset.rado_selection_subtype (β := fun _ : X => A) color
  obtain ⟨x,y,z,tri,ab,ac⟩ := hard c
  let S : Finset X := {x,y,z}
  obtain ⟨D, incl, compat⟩ := agree S
  let sx : S := ⟨x, by simp [S]⟩
  let sy : S := ⟨y, by simp [S]⟩
  let sz : S := ⟨z, by simp [S]⟩
  exact safe D (Set.inclusion incl sx) (Set.inclusion incl sy) (Set.inclusion incl sz) tri
    ((compat sx).symm.trans (ab.trans (compat sy)))
    ((compat sx).symm.trans (ac.trans (compat sz)))

/-- A finite set forces a monochromatic triangle for every coloring of all
unordered pairs by a given finite palette. Any coloring of pairs within the
set extends to all pairs by using zero on the remaining pairs. -/
theorem finite_ramsey_set {V : Type*} (G : SimpleGraph V)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ) :
    ∃ s : Finset V, ∀ c : Sym2 V → Fin (k + 1),
      ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, RamseyTriangle G c x y z := by
  classical
  let T (a b d : Sym2 V) := ∃ x y z : V,
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ a = s(x,y) ∧ b = s(x,z) ∧ d = s(y,z)
  have forces (c : Sym2 V → Fin (k + 1)) :
      ∃ a b d, T a b d ∧ c a = c b ∧ c a = c d := by
    by_contra missing
    apply hard (cover_of_no_ramsey_triangle G c ?_)
    rintro x y z ⟨xy,xz,yz,ab,ac⟩
    exact missing ⟨s(x,y),s(x,z),s(y,z),⟨x,y,z,xy,xz,yz,rfl,rfl,rfl⟩,ab,ac⟩
  obtain ⟨E, finiteForce⟩ := finite_triple_obstruction T forces
  refine ⟨E.biUnion Sym2.toFinset, ?_⟩
  intro c
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,_⟩,tri,ab,ac⟩ := finiteForce (fun e => c e.val)
  obtain ⟨x,y,z,xy,xz,yz,rfl,rfl,rfl⟩ := tri
  have vertex {e : Sym2 V} (he : e ∈ E) {w : V} (hw : w ∈ e) : w ∈ E.biUnion Sym2.toFinset :=
    Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hw⟩
  exact ⟨x,vertex ha (Sym2.mem_mk_left x y),y,vertex ha (Sym2.mem_mk_right x y),
    z,vertex hb (Sym2.mem_mk_right x z),xy,xz,yz,ab,ac⟩

/-- The corresponding induced graph satisfies the intrinsic finite-palette
Ramsey property for colorings defined only on its own unordered pairs. -/
theorem finite_ramsey_induced {V : Type*} (G : SimpleGraph V)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ) :
    ∃ s : Finset V, ∀ c : Sym2 s → Fin (k + 1),
      ∃ x y z : s, RamseyTriangle (G.induce (s : Set V)) c x y z := by
  classical
  obtain ⟨s, force⟩ := finite_ramsey_set G hard k
  refine ⟨s, ?_⟩
  intro c
  let embed : Sym2 s → Sym2 V := Sym2.map Subtype.val
  have inj : Function.Injective embed := Sym2.map.injective Subtype.val_injective
  let col := Function.extend embed c (fun _ => 0)
  have agrees (x y : s) : col s(x.val,y.val) = c s(x,y) :=
    inj.extend_apply c (fun _ => 0) s(x,y)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ab,ac⟩ := force col
  let a : s := ⟨x,hx⟩
  let b : s := ⟨y,hy⟩
  let d : s := ⟨z,hz⟩
  exact ⟨a,b,d,xy,xz,yz,(agrees a b).symm.trans (ab.trans (agrees a d)),
    (agrees a b).symm.trans (ac.trans (agrees b d))⟩

end W868

#print axioms W868.finite_triple_obstruction
#print axioms W868.finite_ramsey_induced
