import ScarceColourCover
import OddRareMass

namespace Erdos132.SparseOddCore

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private theorem monotone {A B : Finset Plane} (sub : B ⊆ A) :
    spectrum B ⊆ spectrum A := by
  rintro d hd
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩

theorem odd_core (A : Finset Plane) (m : ℕ) (hm : 1 ≤ m)
    (size : A.card=2*m+1) (many : m+1 ≤ (spectrum A).card)
    (rare : (rareDistances A).card ≤ 2) :
    ∃ d ∈ rareDistances A, pairMultiplicity A d ≤ (m+2)/2 ∧
      ∃ B ⊆ A, B.card = (2*m+1)-(m+2)/2 ∧ d ∉ spectrum B ∧ (spectrum B).card ≤ m := by
  classical
  obtain ⟨d,hd,small⟩ := Erdos132.FrequencyBudget.odd_sparse_distance A m hm size many rare
  obtain ⟨count,_,_⟩ := Erdos132.FrequencyBudget.odd_rare_mass A m hm size many rare
  change (spectrum A).card = m+1 at count
  obtain ⟨C,sub,lc,free,_⟩ := Erdos132.ScarceColourCover.cover A d 0
  have c := card_sdiff_add_card_eq_card sub
  obtain ⟨B,hB,bs⟩ := exists_subset_card_eq (s := A \ C) (n := (2*m+1)-(m+2)/2) (by omega)
  have inside : B ⊆ A := hB.trans sdiff_subset
  have excluded : d ∉ spectrum B := fun h => free (monotone hB h)
  have specs : spectrum B ⊆ (spectrum A).erase d :=
    fun t ht => mem_erase.mpr ⟨fun eq => excluded (eq ▸ ht), monotone inside ht⟩
  have hd' : d ∈ spectrum A := (mem_filter.mp hd).1
  have bound := card_le_card specs
  rw [card_erase_of_mem hd',count] at bound
  exact ⟨d,hd,small,B,inside,bs,excluded,by omega⟩

theorem nine_core {A : Finset Plane} (size : A.card=9) (five : (spectrum A).card=5)
    (rare : (rareDistances A).card ≤ 2) :
    ∃ d ∈ rareDistances A, pairMultiplicity A d ≤ 3 ∧
      ∃ B ⊆ A, B.card=6 ∧ d ∉ spectrum B ∧ (spectrum B).card ≤ 4 :=
  odd_core A 4 (by decide) size (by omega) rare

end Erdos132.SparseOddCore
#print axioms Erdos132.SparseOddCore.odd_core
#print axioms Erdos132.SparseOddCore.nine_core
