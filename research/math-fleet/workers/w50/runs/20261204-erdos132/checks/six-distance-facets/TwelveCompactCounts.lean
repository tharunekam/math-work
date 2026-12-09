import OrderedEdgeWitnesses
import UncappedElevenFrequency

namespace Erdos132.TwelveCloud
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def pin (i : Fin 7) : Fin 12 := ⟨i.val,by have h:=i.isLt;omega⟩
def outside (j : Fin 5) : Fin 12 := ⟨7+j.val,by have h:=j.isLt;omega⟩
def pinPairs : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def previous (j : Fin 5) : List (Fin 5) := (List.finRange 5).filter (fun i=>decide (i<j))
def basePairs := pinPairs.map fun p=>(pin p.1,pin p.2)
def spokePairs (j : Fin 5) := (List.finRange 7).map fun i=>(pin i,outside j)
def joinPairs (j : Fin 5) := (previous j).map fun i=>(outside i,outside j)
def window (j : Fin 5) := spokePairs j++joinPairs j
def edges : List (Fin 12 × Fin 12) :=
  basePairs++window 0++window 1++window 2++window 3++window 4

set_option maxRecDepth 10000 in
theorem coverage : edges.length=66 ∧ edges.Nodup ∧ ∀p∈edges,p.1<p.2 := by decide

structure Drawing (A : Finset Plane) where
  site : Fin 12 ↪ Plane
  inside : ∀ i,site i∈A
  label : Fin 12 → Fin 12 → Fin 5
  value : Fin 5 → ℝ
  unique : Function.Injective value
  measured : ∀i j,i≠j → dist (site i) (site j)=value (label i j)

def Drawing.labels {A} (q : Drawing A) (es : List (Fin 12 × Fin 12)) :=
  es.map fun p=>q.label p.1 p.2
def Drawing.hues {A} (q : Drawing A) (es : List (Fin 12 × Fin 12)) :=
  es.map fun p=>(q.label p.1 p.2).val

theorem Drawing.count_val {A} (q : Drawing A) (c : Fin 5) :
    (q.hues edges).count c.val=(q.labels edges).count c := by
  unfold Drawing.hues Drawing.labels
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro p _
  change ((q.label p.1 p.2).val==c.val)=true ↔ (q.label p.1 p.2==c)=true
  simp only [beq_iff_eq,Fin.val_inj]

theorem Drawing.count_le {A} (q : Drawing A) (h : Fin 5) :
    (q.labels edges).count h≤pairMultiplicity A (q.value h) := by
  classical
  let hits:=edges.filter (fun e=>q.label e.1 e.2==h)
  have eq : (q.labels edges).count h=hits.length := by
    rw [Drawing.labels,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have bound:=Erdos132.OrderedEdgeWitnesses.card_le_multiplicity A q.site q.site.injective q.inside
    hits.toFinset (q.value h) (by
      intro e he
      exact coverage.2.2 e (List.mem_filter.mp (List.mem_toFinset.mp he)).1) (by
      intro e he
      have seen:=List.mem_filter.mp (List.mem_toFinset.mp he)
      exact (q.measured _ _ (ne_of_lt (coverage.2.2 _ seen.1))).trans (congrArg q.value (beq_iff_eq.mp seen.2)))
  rw [List.toFinset_card_of_nodup (coverage.2.1.filter _)] at bound
  exact eq.trans_le bound

theorem Drawing.seen {A} (q : Drawing A) {h : Fin 5}
    (used : h∈q.labels edges) : q.value h∈spectrum A := by
  obtain ⟨e,atEdge,rfl⟩:=List.mem_map.mp used
  have distinct:=ne_of_lt (coverage.2.2 e atEdge)
  exact mem_image.mpr ⟨(q.site e.1,q.site e.2),mem_offDiag.mpr
    ⟨q.inside _,q.inside _,q.site.injective.ne distinct⟩,q.measured _ _ distinct⟩

theorem Drawing.count_exact {A} (q : Drawing A) (size : A.card=12) (c : Fin 5)
    (hit : c∈q.labels edges) : (q.labels edges).count c=pairMultiplicity A (q.value c) := by
  classical
  let all:=q.labels edges
  let used:=all.toFinset
  have sub : used.image q.value⊆spectrum A := by
    intro d hd
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hd
    exact q.seen (List.mem_toFinset.mp ha)
  have counted : ∑ a∈used,all.count a=66 := by
    have fromList:=Multiset.sum_count_eq_card (s:=used) (m:=(all : Multiset (Fin 5))) (by
      intro a ha
      exact List.mem_toFinset.mpr (by simpa using ha))
    simpa [all,Drawing.labels,coverage.1] using fromList
  have budget : ∑ a∈used,pairMultiplicity A (q.value a)≤66 := by
    have bounded : ∑ d∈used.image q.value,pairMultiplicity A d≤∑ d∈spectrum A,pairMultiplicity A d :=
      sum_le_sum_of_subset sub
    rw [sum_image q.unique.injOn] at bounded
    have total:=Erdos132.ThirteenFrequency.total A
    rw [size] at total
    omega
  apply Nat.le_antisymm (q.count_le c)
  by_contra! strict
  have cmp:=sum_lt_sum (s:=used) (f:=fun a=>all.count a)
    (g:=fun a=>pairMultiplicity A (q.value a)) (fun a _=>q.count_le a)
    ⟨c,List.mem_toFinset.mpr hit,strict⟩
  omega

theorem Drawing.rare_of_hues {A} (q : Drawing A) (size : A.card=12)
    (test : 2≤((List.range 5).filter (fun c=>decide (0<(q.hues edges).count c ∧
      (q.hues edges).count c≤12))).length) : 2≤(rareDistances A).card := by
  classical
  let marks:=(List.range 5).filter (fun c=>decide (0<(q.hues edges).count c ∧ (q.hues edges).count c≤12))
  have distinct : marks.Nodup:=List.nodup_range.filter _
  have two : 1<marks.toFinset.card := by rw [List.toFinset_card_of_nodup distinct];exact test
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp two
  have promote {v : Nat} (hv : v∈marks.toFinset) : ∃t : Fin 5,t.val=v ∧ q.value t∈rareDistances A := by
    obtain ⟨small,accepted⟩:=List.mem_filter.mp (List.mem_toFinset.mp hv)
    let t : Fin 5:=⟨v,List.mem_range.mp small⟩
    have counts : 0<(q.hues edges).count t.val ∧ (q.hues edges).count t.val≤12:=of_decide_eq_true accepted
    rw [q.count_val] at counts
    have h:=List.count_pos_iff.mp counts.1
    have freq:=q.count_exact size t h
    refine ⟨t,rfl,mem_filter.mpr ⟨q.seen h,?_,?_⟩⟩ <;> omega
  obtain ⟨x,hx,inX⟩:=promote ha
  obtain ⟨y,hy,inY⟩:=promote hb
  exact one_lt_card.mpr ⟨q.value x,inX,q.value y,inY,q.unique.ne (fun e=>ne (hx.symm.trans ((congrArg Fin.val e).trans hy)))⟩

end Erdos132.TwelveCloud
#print axioms Erdos132.TwelveCloud.coverage
#print axioms Erdos132.TwelveCloud.Drawing.count_exact
#print axioms Erdos132.TwelveCloud.Drawing.rare_of_hues
