import Gluing
import OMAReductions.R_mo_364725_R2

/-!
# Completing a complex from its deletion and vertex link

The complexes below use the nonempty-face convention of the registered statement.
The deletion and link completions use the old vertices only. The original
complex embeds into their union after the distinguished vertex is coned over
the completed link. The integral homology argument uses W01's verified gluing
lemma and the canonical R2 cone contraction.
-/

namespace W112.Vertex

open OMA.S_mo_364725
open W01MO364725.Gluing

variable {m n : ℕ}
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

/-- All nonempty faces of the cone over a family on the other vertices. -/
def vertexCone (a : Fin m) (L : Family m) : Family m :=
  Finset.univ.filter fun s => s.Nonempty ∧ (s.erase a = ∅ ∨ s.erase a ∈ L)

@[simp] theorem mem_vertexCone {a : Fin m} {L : Family m} {s : Face m} :
    s ∈ vertexCone a L ↔ s.Nonempty ∧ (s.erase a = ∅ ∨ s.erase a ∈ L) := by
  simp [vertexCone]

theorem cone_complex {a : Fin m} {L : Family m} (hL : IsComplex L) :
    IsComplex (vertexCone a L) := by
  classical
  refine ⟨fun _ hs => (mem_vertexCone.mp hs).1, ?_⟩
  intro s hs t ht hts
  apply mem_vertexCone.mpr
  refine ⟨ht, ?_⟩
  by_cases he : t.erase a = ∅
  · exact Or.inl he
  · apply Or.inr
    have sub : t.erase a ⊆ s.erase a := by
      intro v hv
      obtain ⟨hne, hvt⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_erase.mpr ⟨hne, hts hvt⟩
    obtain ⟨_, hs0 | hsL⟩ := mem_vertexCone.mp hs
    · rw [hs0] at sub
      exact (he (Finset.eq_empty_iff_forall_notMem.mpr (fun _ hv => Finset.notMem_empty _ (sub hv)))).elim
    · exact hL.2 _ hsL _ (Finset.nonempty_iff_ne_empty.mpr he) sub

theorem cone_acyclic (a : Fin m) (L : Family m) : Acyclic (vertexCone a L) := by
  classical
  apply OMA.R_mo_364725_R2.acyclic_cone a
  intro s hs
  obtain ⟨_, h⟩ := mem_vertexCone.mp hs
  apply mem_vertexCone.mpr
  refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
  by_cases ha : a ∈ s
  · simpa only [Finset.insert_eq_of_mem ha] using h
  · simpa [ha] using h

theorem deletion_inter_cone {D L : Family m} {a : Fin m} (hL : IsComplex L)
    (hLD : L ⊆ D) (hoff : ∀ s ∈ D, a ∉ s) : D ∩ vertexCone a L = L := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨hd, hc⟩ := Finset.mem_inter.mp hs
    obtain ⟨hne, h⟩ := mem_vertexCone.mp hc
    rw [Finset.erase_eq_of_notMem (hoff _ hd)] at h
    exact h.resolve_left hne.ne_empty
  · intro hs
    have hd := hLD hs
    exact Finset.mem_inter.mpr ⟨hd, mem_vertexCone.mpr
      ⟨hL.1 _ hs, Or.inr (by simpa [Finset.erase_eq_of_notMem (hoff _ hd)] using hs)⟩⟩

/-- Given completed deletion and link on the remaining vertices, insert the
distinguished vertex and reconstruct a full extension in the registered model. -/
theorem extend_from_deletion_and_link {X D L : Family m} (a : Fin m)
    (hX : IsComplex X) (hD : IsComplex D) (hL : IsComplex L)
    (dimD : HasDim D n) (dimL : ∀ s ∈ L, s.card ≤ n)
    (acD : Acyclic D) (acL : Acyclic L) (hLD : L ⊆ D)
    (hoff : ∀ s ∈ D, a ∉ s) (shared : ∃ b : Fin m, {b} ∈ L)
    (del : ∀ s ∈ X, a ∉ s → s ∈ D)
    (link : ∀ s ∈ X, a ∈ s → (s.erase a).Nonempty → s.erase a ∈ L)
    (fullD : ∀ s : Face m, a ∉ s → s.card = n → s ∈ D)
    (fullL : ∀ s : Face m, a ∉ s → s.Nonempty → s.card + 1 = n → s ∈ L) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = n → s ∈ Y := by
  classical
  let C := vertexCone a L
  have hC : IsComplex C := cone_complex hL
  have hi : D ∩ C = L := deletion_inter_cone hL hLD hoff
  obtain ⟨b, hb⟩ := shared
  have hbI : ({b} : Face m) ∈ D ∩ C := by rw [hi]; exact hb
  obtain ⟨hbD, hbC⟩ := Finset.mem_inter.mp hbI
  have hAC : Acyclic (D ∪ C) := acyclic_union_of_inter hD hC b hbD hbC acD
    (cone_acyclic a L) (by rw [hi]; exact acL)
  have hdim : HasDim (D ∪ C) n := by
    apply hasDim_union_of_card_le dimD
    intro s hs
    obtain ⟨_, hl⟩ := mem_vertexCone.mp hs
    have bound : (s.erase a).card ≤ n := by
      rcases hl with h | h
      · simp [h]
      · exact dimL _ h
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha] at bound
      omega
    · rw [Finset.erase_eq_of_notMem ha] at bound
      omega
  refine ⟨D ∪ C, ?_, isComplex_union hD hC, hdim, hAC, ?_⟩
  · intro s hs
    by_cases ha : a ∈ s
    · apply Finset.mem_union_right
      apply mem_vertexCone.mpr
      refine ⟨hX.1 _ hs, ?_⟩
      by_cases he : s.erase a = ∅
      · exact Or.inl he
      · exact Or.inr (link _ hs ha (Finset.nonempty_iff_ne_empty.mpr he))
    · exact Finset.mem_union_left _ (del _ hs ha)
  · intro s hsize
    by_cases ha : a ∈ s
    · apply Finset.mem_union_right
      apply mem_vertexCone.mpr
      refine ⟨⟨a, ha⟩, ?_⟩
      by_cases he : s.erase a = ∅
      · exact Or.inl he
      · apply Or.inr
        apply fullL _ (Finset.notMem_erase a s) (Finset.nonempty_iff_ne_empty.mpr he)
        have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
        rw [Finset.card_erase_of_mem ha]
        omega
    · exact Finset.mem_union_left _ (fullD _ ha hsize)

/-- Attach a finite set of complexes along their intersections with a fixed base. -/
def blockUnion (D : Family m) (S : Finset (Family m)) : Family m :=
  D ∪ S.biUnion id

/-- The base and all pieces are integral-acyclic. Pairwise overlaps lie in the
base, so the attaching intersection for a piece stays constant at every step. -/
theorem acyclic_blockUnion {D : Family m} (hD : IsComplex D) (aD : Acyclic D)
    (S : Finset (Family m))
    (pieces : ∀ K ∈ S, IsComplex K ∧ Acyclic K ∧ Acyclic (D ∩ K) ∧
      ∃ b : Fin m, ({b} : Face m) ∈ D ∧ ({b} : Face m) ∈ K)
    (overlap : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → K ∩ L ⊆ D) :
    IsComplex (blockUnion D S) ∧ Acyclic (blockUnion D S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [blockUnion] using And.intro hD aD
  | @insert L S hL ih =>
    have sub : S ⊆ insert L S := Finset.subset_insert _ _
    have prior := ih (fun K hK => pieces K (sub hK))
      (fun K hK T hT hne => overlap K (sub hK) T (sub hT) hne)
    obtain ⟨cL, aL, aI, b, hbD, hbL⟩ := pieces L (Finset.mem_insert_self _ _)
    have inter : blockUnion D S ∩ L = D ∩ L := by
      ext t
      constructor
      · intro h
        obtain ⟨hp, ht⟩ := Finset.mem_inter.mp h
        refine Finset.mem_inter.mpr ⟨?_, ht⟩
        rcases Finset.mem_union.mp hp with hd | hu
        · exact hd
        · obtain ⟨K, hK, htk⟩ := Finset.mem_biUnion.mp hu
          have ne : K ≠ L := fun e => hL (e ▸ hK)
          exact overlap K (sub hK) L (Finset.mem_insert_self _ _) ne
            (Finset.mem_inter.mpr ⟨htk, ht⟩)
      · intro h
        obtain ⟨hd, ht⟩ := Finset.mem_inter.mp h
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hd, ht⟩
    have union_eq : blockUnion D (insert L S) = blockUnion D S ∪ L := by
      simp [blockUnion, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
    rw [union_eq]
    exact ⟨isComplex_union prior.1 cL, acyclic_union_of_inter prior.1 cL b
      (Finset.mem_union_left _ hbD) hbL prior.2 aL (by simpa only [inter] using aI)⟩

/-- A fixed-vertex gluing certificate implies the entire registered conclusion.
The face bounds, coverage and ridge inclusions are checked in the finite
families. The old dimension supplies a top simplex in the resulting union. -/
theorem extend_by_acyclic_blocks {X D : Family m} (dimX : HasDim X n)
    (hD : IsComplex D) (aD : Acyclic D) (S : Finset (Family m))
    (pieces : ∀ K ∈ S, IsComplex K ∧ Acyclic K ∧ Acyclic (D ∩ K) ∧
      ∃ b : Fin m, ({b} : Face m) ∈ D ∧ ({b} : Face m) ∈ K)
    (overlap : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → K ∩ L ⊆ D)
    (capD : ∀ t ∈ D, t.card ≤ n+1)
    (capK : ∀ K ∈ S, ∀ t ∈ K, t.card ≤ n+1)
    (old : X ⊆ blockUnion D S)
    (ridges : ∀ t : Face m, t.card = n → t ∈ blockUnion D S) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card = n → t ∈ Y := by
  obtain ⟨top, ht, hd⟩ := dimX.1
  obtain ⟨cx, ax⟩ := acyclic_blockUnion hD aD S pieces overlap
  refine ⟨blockUnion D S, old, cx, ⟨⟨top, old ht, hd⟩, ?_⟩, ax, ridges⟩
  intro t h
  rcases Finset.mem_union.mp h with hd | hu
  · exact capD t hd
  · obtain ⟨K, hK, ht⟩ := Finset.mem_biUnion.mp hu
    exact capK K hK t ht

end W112.Vertex
