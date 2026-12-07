import FormalConjectures.ErdosProblems.«595»

namespace W868.TriangleBlocks

open SimpleGraph

/-- Edges are partitioned into blocks. Triangles lie in a single block.
It is enough to have a separate binary code at each vertex for each block,
distinguishing endpoints of the block's edges. The number of blocks, and
the number of blocks incident with a single vertex, are unrestricted. -/
theorem cover_of_block_codes {V I : Type*} (G : SimpleGraph V)
    (block : Sym2 V → I) (code : I → V → ℕ → Bool)
    (sep : ∀ x y, G.Adj x y → code (block s(x,y)) x ≠ code (block s(x,y)) y)
    (joint : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      block s(x,y) = block s(x,z) ∧ block s(x,y) = block s(y,z)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let cut (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ code (block s(x,y)) x n ≠ code (block s(x,y)) y n
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, by simpa only [show s(y,x) = s(x,y) from Sym2.eq_swap] using h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨cut, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨u,v⟩ := joint x y z xy.1 xz.1 yz.1
    have a := xy.2
    have b := xz.2
    have c := yz.2
    rw [←u] at b
    rw [←v] at c
    exact (by decide : ∀ p q r : Bool, p ≠ q → p ≠ r → q ≠ r → False) _ _ _ a b c
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      have witness : ∃ n, code (block s(x,y)) x n ≠ code (block s(x,y)) y n := by
        by_contra! eq
        exact sep x y h (funext eq)
      obtain ⟨n,hn⟩ := witness
      exact ⟨n,h,hn⟩
    · rintro ⟨_,h⟩
      exact h.1

/-- The same countable palette works for arbitrarily many blocks with
individual countable triangle-free covers, even when vertices are shared. -/
theorem cover_of_block_covers {V I : Type*} (G : SimpleGraph V)
    (block : Sym2 V → I) (H : I → SimpleGraph V)
    (inside : ∀ x y, G.Adj x y → (H (block s(x,y))).Adj x y)
    (covered : ∀ i, Erdos595.IsCountableUnionOfTriangleFree (H i))
    (joint : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      block s(x,y) = block s(x,z) ∧ block s(x,y) = block s(y,z)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose L free eq using covered
  let layer (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ (L (block s(x,y)) n).Adj x y
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, by simpa only [show s(y,x) = s(x,y) from Sym2.eq_swap] using h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨layer, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨u,v⟩ := joint x y z xy.1 xz.1 yz.1
    have b := xz.2
    have c := yz.2
    rw [←u] at b
    rw [←v] at c
    exact free (block s(x,y)) n {x,y,z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy.2,b,c⟩)
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      have hc := inside x y h
      rw [eq, SimpleGraph.iSup_adj] at hc
      obtain ⟨n,hn⟩ := hc
      exact ⟨n,h,hn⟩
    · rintro ⟨_,h⟩
      exact h.1

/-- A countable union of countably coverable edge sets is coverable. The
layers may overlap. In particular the countably many deleted layers before
a countable limit ordinal can all be discarded from a Ramsey graph. -/
theorem cover_of_countable_layers {V : Type*} (G : SimpleGraph V) (H : ℕ → SimpleGraph V)
    (covers : ∀ x y, G.Adj x y → ∃ n, (H n).Adj x y)
    (covered : ∀ n, Erdos595.IsCountableUnionOfTriangleFree (H n)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose L free eq using covered
  let layer (n : ℕ) := G ⊓ L n.unpair.1 n.unpair.2
  refine ⟨layer, ?_, ?_⟩
  · intro n s hs
    exact free _ _ s ⟨fun x hx y hy ne => (hs.1 hx hy ne).2, hs.2⟩
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro e
      obtain ⟨i,hi⟩ := covers x y e
      rw [eq,SimpleGraph.iSup_adj] at hi
      obtain ⟨j,hj⟩ := hi
      refine ⟨Nat.pair i j, ?_⟩
      simpa only [layer, Nat.unpair_pair] using (show (G ⊓ L i j).Adj x y from ⟨e,hj⟩)
    · rintro ⟨_,h⟩
      exact h.1

end W868.TriangleBlocks

#print axioms W868.TriangleBlocks.cover_of_block_codes

#print axioms W868.TriangleBlocks.cover_of_block_covers
#print axioms W868.TriangleBlocks.cover_of_countable_layers
