import ConstructibleRare

namespace Erdos132.FrequentInsertion
open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def labels (A : Finset Plane) := A.offDiag.image (fun t => dist t.1 t.2)
noncomputable def popular (A : Finset Plane) :=
  (labels A).filter fun d => A.card < pairMultiplicity A d
noncomputable def row (A : Finset Plane) (p : Plane) (d : ℝ) :=
  A.filter fun x => dist p x = d

/-- Exact enough for an insertion: every new edge uses the inserted
point and a member of its radius row. -/
theorem insert_le (A : Finset Plane) (p : Plane) (d : ℝ) :
    pairMultiplicity (insert p A) d ≤ pairMultiplicity A d + (row A p d).card := by
  classical
  let E (S : Finset Plane) := S.offDiag.filter fun t => dist t.1 t.2 = d
  let S := row A p d
  let H := S.image (fun z => (p,z))
  let V := S.image (fun z => (z,p))
  have sub : E (insert p A) ⊆ E A ∪ H ∪ V := by
    rintro ⟨x,y⟩ h
    obtain ⟨mem,rt⟩ := mem_filter.mp h
    obtain ⟨xi,yi,ne⟩ := mem_offDiag.mp mem
    rcases mem_insert.mp xi with e|xa
    · subst x
      have ya : y ∈ A := (mem_insert.mp yi).resolve_left ne.symm
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨ya,rt⟩,rfl⟩))
    · rcases mem_insert.mp yi with e|ya
      · subst y
        exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨xa,(dist_comm p x).trans rt⟩,rfl⟩)
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_offDiag.mpr ⟨xa,ya,ne⟩,rt⟩))
  have bound := card_le_card sub
  have first := card_union_le (E A) H
  have second := card_union_le (E A ∪ H) V
  have hc : H.card ≤ S.card := card_image_le
  have vc : V.card ≤ S.card := card_image_le
  change (E (insert p A)).card/2 ≤ (E A).card/2 + S.card
  omega

theorem absent {A : Finset Plane} {d : ℝ} (dout : d ∉ labels A) :
    pairMultiplicity A d = 0 := by
  classical
  have empty : A.offDiag.filter (fun t => dist t.1 t.2=d)=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨t,ht⟩
    obtain ⟨ht,eq⟩ := mem_filter.mp ht
    exact dout (mem_image.mpr ⟨t,ht,eq⟩)
  simp [pairMultiplicity,empty]

/-- No popular label can be born when new values have ≤2 spokes and
every previously realized value has at most one. -/
theorem popular_subset (A : Finset Plane) (p : Plane) (notIn : p ∉ A)
    (large : 1 ≤ A.card) (two : ∀ d, (row A p d).card ≤ 2)
    (one : ∀ d ∈ labels A, (row A p d).card ≤ 1) :
    popular (insert p A) ⊆ popular A := by
  classical
  intro d hd
  obtain ⟨_,mass⟩ := mem_filter.mp hd
  rw [card_insert_of_notMem notIn] at mass
  have budget := insert_le A p d
  by_cases hit : d ∈ labels A
  · exact mem_filter.mpr ⟨hit,by have small := one d hit; omega⟩
  · have none := absent hit
    have small := two d
    omega

theorem partition (A : Finset Plane) :
    (rareDistances A).card+(popular A).card=(labels A).card := by
  classical
  have rare : rareDistances A = (labels A).filter fun d => pairMultiplicity A d ≤ A.card := by
    ext d
    constructor
    · intro hd
      obtain ⟨hit,_,bound⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hit,bound⟩
    · intro hd
      obtain ⟨hit,bound⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hit,CollinearRare.realized_pos hit,bound⟩
  rw [rare]
  simpa only [popular,not_le] using
    (card_filter_add_card_filter_not (s:=labels A) (fun d => pairMultiplicity A d ≤ A.card))

end Erdos132.FrequentInsertion
#print axioms Erdos132.FrequentInsertion.insert_le
#print axioms Erdos132.FrequentInsertion.absent
#print axioms Erdos132.FrequentInsertion.popular_subset
#print axioms Erdos132.FrequentInsertion.partition
