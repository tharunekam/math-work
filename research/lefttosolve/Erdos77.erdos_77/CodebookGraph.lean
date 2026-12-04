import ExtensionPatterns
import SparseEditCertificate

/-!
A finite graph-specific codebook obstruction. The witness is an actual
monochromatic smaller clique, not just an abstract support set.
No asymptotic convergence is asserted.
-/

namespace Erdos77CodebookGraph

open Erdos77Deletion Erdos77Extension Erdos77SparseEditCertificate

variable {V : Type*} [DecidableEq V]

/-- Flip exactly the indicated coordinates of a red-neighbor row. -/
def flipRow (p F : Finset V) : Finset V := (p \ F) ∪ (F \ p)

/-- Edits outside a witness do not affect its row colors. -/
theorem flip_agrees_on_support (p S F U : Finset V) (hSF : S ⊆ F)
    (hU : Disjoint U (F \ S)) :
    ∀ x ∈ U, x ∈ flipRow p S ↔ x ∈ flipRow p F := by
  intro x hx
  have hm : x ∈ S ↔ x ∈ F := by
    constructor
    · exact fun hs => hSF hs
    · intro hf
      by_contra hs
      exact (Finset.disjoint_left.mp hU) hx (Finset.mem_sdiff.mpr ⟨hf,hs⟩)
  simp [flipRow, hm]

variable [Fintype V]

/-- Actual Ramsey threshold gives a uniform finite support certificate for
every center in a predetermined codebook. Every final bounded edit has an
old clique witnessing forbidden extension; if a deletion misses the
certificate, the clique survives the deletion. -/
theorem ramsey_codebook_support {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n+1)) (hGc : Gᶜ.CliqueFree (n+1))
    (hcard : SimpleGraph.diagonalRamsey (n+1) ≤ Fintype.card V+1)
    (P : Finset (Finset V)) (d : ℕ) :
    ∃ C : Finset V, C.card ≤ P.card * ((n+1)^d*n) ∧
      ∀ p ∈ P, ∀ F E : Finset V, F.card ≤ d → Disjoint C E →
        ∃ U : Finset V, Disjoint U E ∧
          ((G.IsNClique n U ∧ U ⊆ flipRow p F) ∨
           (Gᶜ.IsNClique n U ∧ Disjoint U (flipRow p F))) := by
  classical
  have hExt : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n+1) ∧ Hᶜ.CliqueFree (n+1)) := by
    intro H
    apply Erdos77Bounds.diagonalRamsey_property_of_card (n+1) _ H
    simpa only [Fintype.card_option] using hcard
  have witness (p S : Finset V) : ∃ U : Finset V, U.card = n ∧
      ((G.IsNClique n U ∧ U ⊆ flipRow p S) ∨
       (Gᶜ.IsNClique n U ∧ Disjoint U (flipRow p S))) := by
    rcases patterns_cover_of_no_larger_graph hG hGc hExt (flipRow p S) with
      ⟨U,hU,hp⟩ | ⟨U,hU,hp⟩
    · have hcl := ((mem_cliquesIn G Finset.univ U n).mp hU).2
      exact ⟨U,hcl.card_eq,Or.inl ⟨hcl,hp⟩⟩
    · have hcl := ((mem_cliquesIn Gᶜ Finset.univ U n).mp hU).2
      exact ⟨U,hcl.card_eq,Or.inr ⟨hcl,hp⟩⟩
  let W : Finset V → Finset V → Finset V := fun p S =>
    Classical.choose (witness p S)
  have hW (p S : Finset V) : (W p S).card = n ∧
      ((G.IsNClique n (W p S) ∧ W p S ⊆ flipRow p S) ∨
       (Gᶜ.IsNClique n (W p S) ∧ Disjoint (W p S) (flipRow p S))) :=
    Classical.choose_spec (witness p S)
  obtain ⟨C,hC,hstable⟩ := family_support_certificate P W n d
    (fun p S => (hW p S).1.le)
  refine ⟨C,hC,?_⟩
  intro p hp F E hF hCE
  obtain ⟨S,hSF,hWC,hd⟩ := hstable p hp F hF
  have agree := flip_agrees_on_support p S F (W p S) hSF hd
  refine ⟨W p S,Finset.disjoint_left.mpr (fun x hx hxE =>
    (Finset.disjoint_left.mp hCE) (hWC hx) hxE),?_⟩
  rcases (hW p S).2 with ⟨hcl,hs⟩ | ⟨hcl,hs⟩
  · exact Or.inl ⟨hcl,fun x hx => (agree x hx).mp (hs hx)⟩
  · exact Or.inr ⟨hcl,Finset.disjoint_left.mpr (fun x hx hxF =>
      (Finset.disjoint_left.mp hs) hx ((agree x hx).mpr hxF))⟩

/-- If the codebook support budget leaves at least h vertices outside the
certificate, a single h-deletion simultaneously forbids every bounded edit
of every predetermined center. The output is an explicit surviving clique
witness in the old graph for each proposed row. -/
theorem exists_ramsey_codebook_deletion {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n+1)) (hGc : Gᶜ.CliqueFree (n+1))
    (hcard : SimpleGraph.diagonalRamsey (n+1) ≤ Fintype.card V+1)
    (P : Finset (Finset V)) (d h : ℕ)
    (hbudget : P.card * ((n+1)^d*n) + h ≤ Fintype.card V) :
    ∃ E : Finset V, E.card = h ∧
      ∀ p ∈ P, ∀ F : Finset V, F.card ≤ d →
        ∃ U : Finset V, Disjoint U E ∧
          ((G.IsNClique n U ∧ U ⊆ flipRow p F) ∨
           (Gᶜ.IsNClique n U ∧ Disjoint U (flipRow p F))) := by
  classical
  obtain ⟨C,hC,hcert⟩ := ramsey_codebook_support hG hGc hcard P d
  have hcomp : h ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
    omega
  obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq hcomp
  have hCE : Disjoint C E := Finset.disjoint_left.mpr (fun x hx hxE =>
    (Finset.mem_sdiff.mp (hE hxE)).2 hx)
  exact ⟨E,hEc,fun p hp F hF => hcert p hp F E hF hCE⟩

end Erdos77CodebookGraph

#print axioms Erdos77CodebookGraph.flip_agrees_on_support
#print axioms Erdos77CodebookGraph.ramsey_codebook_support
#print axioms Erdos77CodebookGraph.exists_ramsey_codebook_deletion
