import W868Draft.MaximalRamseyPacking

namespace W868

open SimpleGraph

universe u

private theorem large_countable_fiber {I A : Type*} [Countable A] (f : I → A)
    (large : ¬ Nonempty (I ↪ (ℕ → Bool))) :
    ∃ a : A, ¬ Nonempty ({i : I // f i = a} ↪ (ℕ → Bool)) := by
  classical
  by_contra absent
  have every (a : A) : Nonempty ({i : I // f i = a} ↪ (ℕ → Bool)) := by
    by_contra h
    exact absent ⟨a,h⟩
  let _ := Encodable.ofCountable A
  let tag : A ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let lift : I ↪ (Σ a : A, {i : I // f i = a}) :=
    ⟨fun i => ⟨f i,⟨i,rfl⟩⟩, fun _ _ h => congrArg (fun z => z.2.val) h⟩
  let encode := sigmaPairEmbedding tag (fun a => (every a).some)
  exact large ⟨((lift.trans encode).trans (Equiv.prodComm _ _).toEmbedding).trans cantorNatEmbedding⟩

private abbrev FiniteGraphShape := Σ n : ℕ, SimpleGraph (Fin n)

private noncomputable def blockShape {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    FiniteGraphShape :=
  ⟨Fintype.card ↥s, (G.induce (s : Set V)).comap (Fintype.equivFin ↥s).symm⟩

private theorem blockShape_iso {V : Type*} (G : SimpleGraph V) (b : Finset V) :
    Nonempty ((blockShape G b).2 ≃g G.induce (b : Set V)) :=
  ⟨SimpleGraph.Iso.comap (Fintype.equivFin ↥b).symm (G.induce (b : Set V))⟩

private theorem intrinsic_block {V : Type*} {G : SimpleGraph V} {k : ℕ} {b : Finset V}
    (good : RamseyBlock G k b) (c : Sym2 b → Fin (k + 1)) :
    ∃ x y z : b, RamseyTriangle (G.induce (b : Set V)) c x y z := by
  classical
  let embed : Sym2 b → Sym2 V := Sym2.map Subtype.val
  have inj : Function.Injective embed := Sym2.map.injective Subtype.val_injective
  let col := Function.extend embed c (fun _ => 0)
  have agrees (x y : b) : col s(x.val,y.val) = c s(x,y) :=
    inj.extend_apply c (fun _ => 0) s(x,y)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ab,ac⟩ := good col
  let a : b := ⟨x,hx⟩
  let v : b := ⟨y,hy⟩
  let d : b := ⟨z,hz⟩
  exact ⟨a,v,d,xy,xz,yz,(agrees a v).symm.trans (ab.trans (agrees a d)),
    (agrees a v).symm.trans (ac.trans (agrees v d))⟩

/-- For each finite palette, one fixed finite four-clique-free Ramsey graph
occurs on more than continuum many pairwise anticomplete induced blocks. -/
theorem uniform_ramsey_packing {V : Type u} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (k : ℕ) :
    ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (I : Type u) (blocks : I ↪ Finset V),
      F.CliqueFree 4 ∧
      (∀ c : Sym2 (Fin n) → Fin (k + 1), ∃ x y z, RamseyTriangle F c x y z) ∧
      (¬ Nonempty (I ↪ (ℕ → Bool))) ∧
      (∀ i, Nonempty (F ≃g G.induce ((blocks i : Finset V) : Set V))) ∧
      (∀ i j, i ≠ j → AnticompleteBlocks G (blocks i) (blocks j)) := by
  classical
  obtain ⟨P, packing, large⟩ := exists_large_ramsey_packing G free hard k
  let shape (p : P) := blockShape G p.val
  obtain ⟨w, many⟩ := large_countable_fiber shape large
  let I := {p : P // shape p = w}
  let blocks : I ↪ Finset V :=
    ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have copies (i : I) : Nonempty (w.2 ≃g G.induce ((blocks i : Finset V) : Set V)) := by
    have h := blockShape_iso G (blocks i)
    exact (congrArg (fun s : FiniteGraphShape =>
      Nonempty (s.2 ≃g G.induce ((blocks i : Finset V) : Set V))) i.property).mp h
  have occupied : Nonempty I := by
    by_contra hempty
    let _ : IsEmpty I := not_nonempty_iff.mp hempty
    exact many ⟨Function.Embedding.ofIsEmpty⟩
  let i : I := occupied.some
  let iso := (copies i).some
  have inside : (G.induce ((blocks i : Finset V) : Set V)).CliqueFree 4 :=
    (G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn
  refine ⟨w.1,w.2,I,blocks,inside.comap iso.toEmbedding.isContained,?_,many,copies,?_⟩
  · intro c
    obtain ⟨x,y,z,xy,xz,yz,ab,ac⟩ :=
      intrinsic_block (packing.1 (blocks i) i.val.property) (c ∘ Sym2.map iso.symm)
    exact ⟨iso.symm x,iso.symm y,iso.symm z,iso.symm.map_rel_iff.mpr xy,iso.symm.map_rel_iff.mpr xz,
      iso.symm.map_rel_iff.mpr yz,ab,ac⟩
  · intro a b ne
    exact packing.2 a.val.property b.val.property (fun h => ne (blocks.injective h))

end W868

#print axioms W868.uniform_ramsey_packing
