import SparseOddCore
import PinnedIncidences

namespace Erdos132.SparseTenCore

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A colour with more than half as many edges as there are vertices has two
incident edges. The oriented colour cover then saves one vertex. -/
theorem saving_cover (A : Finset Plane) (d : ℝ) (crowded : A.card < 2*pairMultiplicity A d) :
    ∃ C ⊆ A, C.card < pairMultiplicity A d ∧ d ∉ spectrum (A \ C) := by
  classical
  have high : ∃ v ∈ A, 1 < Erdos132.PinnedIncidences.deg A v d := by
    by_contra! all
    have bound : (∑ v ∈ A, Erdos132.PinnedIncidences.deg A v d) ≤ A.card := by
      calc
        _ ≤ ∑ _v ∈ A, 1 := sum_le_sum all
        _ = A.card := by simp
    rw [Erdos132.PinnedIncidences.column,Erdos132.PinnedIncidences.twice_multiplicity] at bound
    omega
  obtain ⟨v,hv,big⟩ := high
  change 1 < (Erdos132.PinnedIncidences.neighbors A v d).card at big
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  obtain ⟨xv,xd⟩ := mem_filter.mp hx
  obtain ⟨yv,yd⟩ := mem_filter.mp hy
  obtain ⟨xn,xA⟩ := mem_erase.mp xv
  obtain ⟨yn,yA⟩ := mem_erase.mp yv
  obtain ⟨C,sub,_,free,save⟩ := Erdos132.ScarceColourCover.cover A d v
  exact ⟨C,sub,save ⟨x,xA,y,yA,ne,hv,xn.symm,yn.symm,xd,yd⟩,free⟩

theorem small_colour {A : Finset Plane} (size : A.card=10) (five : (spectrum A).card=5)
    (few : (rareDistances A).card ≤ 2) :
    ∃ d ∈ rareDistances A, pairMultiplicity A d ≤ 6 := by
  classical
  by_contra! heavy
  let D := spectrum A
  let R := rareDistances A
  have sub : R ⊆ D := filter_subset _ _
  have part := card_sdiff_add_card_eq_card sub
  change D.card=5 at five
  change R.card≤2 at few
  have mass : 7*R.card ≤ ∑ d ∈ R, pairMultiplicity A d := by
    calc
      _ = ∑ _d ∈ R, 7 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun d hd => heavy d hd)
  have budget := Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*(D \ R).card + 2*(∑ d ∈ R, pairMultiplicity A d) ≤ A.card*(A.card-1) at budget
  rw [size] at budget
  omega

/-- Every potential ten-site counterexample with exactly five distances
contains five sites whose edges avoid the chosen fifth colour. -/
theorem ten_core {A : Finset Plane} (size : A.card=10) (five : (spectrum A).card=5)
    (few : (rareDistances A).card≤2) :
    ∃ d ∈ rareDistances A, pairMultiplicity A d ≤ 6 ∧
      ∃ B ⊆ A, B.card=5 ∧ d ∉ spectrum B ∧ (spectrum B).card≤4 := by
  classical
  obtain ⟨d,hd,small⟩ := small_colour size five few
  have cover : ∃ C ⊆ A, C.card≤5 ∧ d∉spectrum (A \ C) := by
    by_cases easy : pairMultiplicity A d ≤ 5
    · obtain ⟨C,sub,le,free,_⟩ := Erdos132.ScarceColourCover.cover A d 0
      exact ⟨C,sub,le.trans easy,free⟩
    · obtain ⟨C,sub,lt,free⟩ := saving_cover A d (by omega)
      exact ⟨C,sub,by omega,free⟩
  obtain ⟨C,sub,sc,free⟩ := cover
  have part := card_sdiff_add_card_eq_card sub
  obtain ⟨B,hB,bs⟩ := exists_subset_card_eq (s := A \ C) (n := 5) (by omega)
  have inside : B ⊆ A := hB.trans sdiff_subset
  have spec : spectrum B ⊆ (spectrum A).erase d := by
    intro t ht
    obtain ⟨⟨x,y⟩,pair,eq⟩ := mem_image.mp ht
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨inside hx,inside hy,ne⟩,eq⟩⟩
    rintro rfl
    exact free (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hB hx,hB hy,ne⟩,eq⟩)
  have bound := card_le_card spec
  have member : d∈spectrum A := (mem_filter.mp hd).1
  rw [card_erase_of_mem member,five] at bound
  exact ⟨d,hd,small,B,inside,bs,fun h => (mem_erase.mp (spec h)).1 rfl,by omega⟩

end Erdos132.SparseTenCore
#print axioms Erdos132.SparseTenCore.saving_cover
#print axioms Erdos132.SparseTenCore.small_colour
#print axioms Erdos132.SparseTenCore.ten_core
