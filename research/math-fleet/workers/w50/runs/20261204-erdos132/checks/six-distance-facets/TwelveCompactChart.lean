import CompactCloudEdges
import TwelveCompactCounts

namespace Erdos132.TwelveCloud
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SevenPinGeometry (Cloud CompactPairRoot encode encoded_at)
open Erdos132.SixPinReadout (edgeList)

private def combined (pins : Fin 7 ↪ Plane) (extra : Fin 5 ↪ Plane)
    (apart : ∀i j,pins i≠extra j) : Fin 12 ↪ Plane where
  toFun t:=if h : t.val<7 then pins ⟨t.val,h⟩ else extra ⟨t.val-7,by have ub:=t.isLt;omega⟩
  inj' := by
    intro i j eq
    by_cases hi : i.val<7
    · by_cases hj : j.val<7
      · simp only [dif_pos hi,dif_pos hj] at eq
        exact Fin.ext (congrArg Fin.val (pins.injective eq))
      · simp only [dif_pos hi,dif_neg hj] at eq
        exact False.elim (apart _ _ eq)
    · by_cases hj : j.val<7
      · simp only [dif_neg hi,dif_pos hj] at eq
        exact False.elim (apart _ _ eq.symm)
      · simp only [dif_neg hi,dif_neg hj] at eq
        have ij : i.val-7=j.val-7 := congrArg Fin.val (extra.injective eq)
        apply Fin.ext
        omega

structure Match {A w} (c : Cloud A w) (q : Drawing A) where
  extra : Fin 5 ↪ Plane
  outsideA : ∀j,extra j∈A\c.pins
  sorted : StrictMono (fun j=>c.raw (extra j))
  old : ∀i,q.site (pin i)=c.old i
  newSite : ∀i,q.site (outside i)=extra i
  labels : ∀i j,q.label i j=c.label (q.site i) (q.site j)

theorem sorted_chart {A w} (c : Cloud A w) (size : A.card=12) (few : (spectrum c.pins).card≤4) :
    ∃q : Drawing A,Nonempty (Match c q) := by
  classical
  let T:=A\c.pins
  have count : T.card=5 := by change (A\c.pins).card=5;rw [card_sdiff_of_subset c.pins_inside,size,c.seven]
  let enum : ↥T ≃ Fin 5:=Finset.equivFinOfCardEq count
  let unsorted : Fin 5 ↪ Plane:=⟨fun j=>(enum.symm j).val,Subtype.val_injective.comp enum.symm.injective⟩
  have inj : Function.Injective (fun i=>c.raw (unsorted i)) := by
    intro i j equal
    exact unsorted.injective (c.codes_injective (by omega) few (enum.symm i).property (enum.symm j).property equal)
  obtain ⟨e,asc⟩:=Erdos132.PhysicalSixSpokes.sorted_labels _ inj
  let extra : Fin 5 ↪ Plane:=e.toEmbedding.trans unsorted
  have extIn (j : Fin 5) : extra j∈A\c.pins:=(enum.symm (e j)).property
  have apart (i : Fin 7) (j : Fin 5) : c.old i≠extra j := by
    intro eq
    exact (mem_sdiff.mp (extIn j)).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  let site:=combined c.old extra apart
  have old (i : Fin 7) : site (pin i)=c.old i:=dif_pos i.isLt
  have fresh (j : Fin 5) : site (outside j)=extra j := by
    have hi : ¬(outside j).val<7 := by change ¬7+j.val<7;omega
    change (if h : (outside j).val<7 then _ else _)=_
    rw [dif_neg hi]
    apply congrArg extra
    apply Fin.ext
    change 7+j.val-7=j.val
    omega
  have inside (t : Fin 12) : site t∈A := by
    by_cases h : t.val<7
    · have eq : site t=c.old ⟨t.val,h⟩:=dif_pos h
      rw [eq]
      exact c.inside _
    · let j : Fin 5:=⟨t.val-7,by have upper:=t.isLt;omega⟩
      have eq : site t=extra j:=dif_neg h
      rw [eq]
      exact (mem_sdiff.mp (extIn j)).1
  let q : Drawing A:=⟨site,inside,fun i j=>c.label (site i) (site j),c.value,c.injective,
    fun i j ne=>c.measured (site i) (inside i) (site j) (inside j) (site.injective.ne ne)⟩
  exact ⟨q,⟨⟨extra,extIn,asc,old,fresh,fun _ _=>rfl⟩⟩⟩

theorem Match.base {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (g : CompactPairRoot w) :
    g.graph.base=q.hues basePairs := by
  have lists : edgeList (List.range 7)=pinPairs.map (fun p=>(p.1.val,p.2.val)) := by decide
  have forward : ∀p∈pinPairs,p.1<p.2 := by decide
  rw [g.samePins,g.root.edges,lists]
  simp only [Drawing.hues,basePairs,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  rw [m.labels,m.old,m.old]
  exact (c.formed _ _ (forward _ hp)).symm

theorem Match.spokes {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (j : Fin 5) :
    Erdos132.CompactObservers.rays (c.raw (m.extra j))=q.hues (spokePairs j) := by
  have indices : List.range 7=(List.finRange 7).map Fin.val := by decide
  unfold Erdos132.CompactObservers.rays
  rw [indices]
  simp only [Drawing.hues,spokePairs,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [m.labels,m.old,m.newSite]
  exact encoded_at (fun k=>c.label (c.old k) (m.extra j)) i

theorem Match.join {A w} {c : Cloud A w} {q : Drawing A} (m : Match c q) (g : CompactPairRoot w)
    (large : 11≤A.card) (i j : Fin 5) (lt : i<j) :
    g.graph.edge (c.raw (m.extra i)) (c.raw (m.extra j))=some (q.label (outside i) (outside j)).val := by
  rw [m.labels,m.newSite,m.newSite]
  exact g.cloud_pair c large (m.outsideA i) (m.outsideA j) (m.sorted lt)

end Erdos132.TwelveCloud
#print axioms Erdos132.TwelveCloud.sorted_chart
#print axioms Erdos132.TwelveCloud.Match.join
