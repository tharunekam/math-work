import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2

namespace W868

open SimpleGraph

/-- The universal quantifier over edge colourings in the independent-apex
target already forces the host itself to resist every countable cover. Any
triangle-avoiding colouring can reserve colour 1 for all new spokes. -/
theorem host_already_noncoverable {V : Type} (H : SimpleGraph V)
    (forceRim : ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set V,
        ¬ ∃ d : V → ℕ, ∀ x ∈ R, ∀ y ∈ R, H.Adj x y →
          ¬ (d x = c x y ∧ d y = c x y)) :
    ¬ Erdos595.IsCountableUnionOfTriangleFree H := by
  intro covered
  obtain ⟨c, symm, avoids⟩ :=
    OMA.R_Erdos595_erdos_595_R3_H1_R2.countable_union_to_symm_colouring H covered
  let evenColour (x y : V) := 2 * c x y
  have symm' (x y : V) : evenColour x y = evenColour y x :=
    congrArg (fun n : ℕ => 2 * n) (symm x y)
  have safe (x y z : V) (xy : H.Adj x y) (xz : H.Adj x z) (yz : H.Adj y z) :
      ¬ (evenColour x y = evenColour x z ∧ evenColour x y = evenColour y z) := by
    rintro ⟨h, h'⟩
    dsimp [evenColour] at h h'
    exact avoids x y z xy xz yz ⟨by omega, by omega⟩
  obtain ⟨R, blocks⟩ := forceRim evenColour symm' safe
  apply blocks
  refine ⟨fun _ => 1, ?_⟩
  rintro x _ y _ _ ⟨h, _⟩
  change 1 = 2 * c x y at h
  omega


/-- A symmetric triangle-avoiding edge labeling partitions the edge set of
the original host into countably many triangle-free color layers. -/
theorem cover_of_symmetric_triangle_avoiding {V : Type*} (G : SimpleGraph V)
    (c : V → V → ℕ) (hsym : ∀ x y, c x y = c y x)
    (hsafe : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ¬ (c x y = c x z ∧ c x y = c y z)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let H (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ c x y = n
    symm := ⟨fun x y e => ⟨e.1.symm, (hsym y x).trans e.2⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact hsafe x y z xy.1 xz.1 yz.1
      ⟨xy.2.trans xz.2.symm, xy.2.trans yz.2.symm⟩
  · ext x y
    rw [SimpleGraph.iSup_adj]
    exact ⟨fun e => ⟨c x y, e, rfl⟩, fun ⟨_, e, _⟩ => e⟩

/-- Same-host converse to the spare-color obstruction, including the induced
triangle-free side condition of the upstream R3.H1.R2.H2 conclusion. -/
theorem noncoverable_forces_unrestricted_rim {V : Type} (G : SimpleGraph V)
    (notCover : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set V,
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
        ¬ ∃ d : V → ℕ, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
          ¬ (d x = c x y ∧ d y = c x y) := by
  intro c hsym hsafe
  exact (notCover (cover_of_symmetric_triangle_avoiding G c hsym hsafe)).elim


/-- On each fixed host the unrestricted conclusion of R3.H1.R2.H2 is
equivalent to failure of a countable triangle-free cover on that very host. -/
theorem forces_rim_iff_noncoverable {V : Type} (H : SimpleGraph V) :
    (∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set V,
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, H.Adj x y → H.Adj x z → ¬ H.Adj y z) ∧
        ¬ ∃ d : V → ℕ, ∀ x ∈ R, ∀ y ∈ R, H.Adj x y →
          ¬ (d x = c x y ∧ d y = c x y)) ↔
    ¬ Erdos595.IsCountableUnionOfTriangleFree H := by
  constructor
  · intro h
    apply host_already_noncoverable H
    intro c symm safe
    obtain ⟨R, _, blocked⟩ := h c symm safe
    exact ⟨R, blocked⟩
  · exact noncoverable_forces_unrestricted_rim H

end W868

#print axioms W868.forces_rim_iff_noncoverable
