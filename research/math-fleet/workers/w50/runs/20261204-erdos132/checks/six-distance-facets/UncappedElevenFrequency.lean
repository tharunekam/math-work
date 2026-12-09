import SixPinMeasurements
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos132.SixPinMeasurements
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- The full list contains all 55 unordered edges of the eleven-site chart. -/
def Chart.fullHues {A : Finset Plane} (q : Chart A) :=
  allEdges.map fun e=>q.label e.1 e.2

theorem Chart.value_observed {A : Finset Plane} (q : Chart A) {c : Fin 5}
    (hit : c∈q.fullHues) : q.value c∈spectrum A := by
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hit
  have ne:=ne_of_lt (increasing_edges e he)
  exact mem_image.mpr ⟨(q.site e.1,q.site e.2),mem_offDiag.mpr
    ⟨q.inside _,q.inside _,q.site.injective.ne ne⟩,q.measured _ _ ne⟩

/-- Saturation of the 55 unordered pairs upgrades every observed chart count to
the exact upstream multiplicity. Unused padded palette entries need no hypothesis. -/
theorem Chart.count_eq_frequency {A : Finset Plane} (q : Chart A) (size : A.card=11)
    (c : Fin 5) (hit : c∈q.fullHues) :
    q.fullHues.count c=pairMultiplicity A (q.value c) := by
  classical
  let hues:=q.fullHues
  let used:=hues.toFinset
  have upper (a : Fin 5) : hues.count a≤pairMultiplicity A (q.value a) :=
    q.count_le allEdges distinct_edges increasing_edges a
  have seen : used.image q.value⊆spectrum A := by
    intro d hd
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hd
    exact q.value_observed (List.mem_toFinset.mp ha)
  have chartCounts : ∑ a∈used,hues.count a=55 := by
    have sumCounts:=Multiset.sum_count_eq_card (s:=used) (m:=(hues : Multiset (Fin 5))) (by
      intro a ha
      exact List.mem_toFinset.mpr (by simpa using ha))
    calc
      (∑ a ∈ used, hues.count a) = hues.length := by
        simpa only [Multiset.coe_count, Multiset.coe_card] using sumCounts
      _ = 55 := by
        change (allEdges.map fun e => q.label e.1 e.2).length = 55
        rw [List.length_map]
        rfl
  have total:=Erdos132.ThirteenFrequency.total A
  rw [size] at total
  have budget : ∑ a∈used,pairMultiplicity A (q.value a)≤55 := by
    have bounded : ∑ d∈used.image q.value,pairMultiplicity A d≤
        ∑ d∈spectrum A,pairMultiplicity A d := Finset.sum_le_sum_of_subset seen
    rw [sum_image q.value_injective.injOn] at bounded
    omega
  apply Nat.le_antisymm (upper c)
  by_contra! strict
  have cmp:=sum_lt_sum (s:=used) (f:=fun a=>hues.count a)
    (g:=fun a=>pairMultiplicity A (q.value a)) (fun a _=>upper a)
    ⟨c,List.mem_toFinset.mpr hit,strict⟩
  omega

theorem Chart.mem_rare_of_count {A : Finset Plane} (q : Chart A) (size : A.card=11)
    (c : Fin 5) (pos : 0<q.fullHues.count c) (few : q.fullHues.count c≤11) :
    q.value c∈rareDistances A := by
  have hit:=List.count_pos_iff.mp pos
  have exactCount:=q.count_eq_frequency size c hit
  exact mem_filter.mpr ⟨q.value_observed hit,by omega,by omega⟩

theorem Chart.two_rare_of_counts {A : Finset Plane} (q : Chart A) (size : A.card=11)
    {a b : Fin 5} (ne : a≠b)
    (pa : 0<q.fullHues.count a) (fa : q.fullHues.count a≤11)
    (pb : 0<q.fullHues.count b) (fb : q.fullHues.count b≤11) :
    2≤(rareDistances A).card := by
  exact one_lt_card.mpr ⟨q.value a,q.mem_rare_of_count size a pa fa,
    q.value b,q.mem_rare_of_count size b pb fb,q.value_injective.ne ne⟩
end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.Chart.count_eq_frequency
#print axioms Erdos132.SixPinMeasurements.Chart.two_rare_of_counts
