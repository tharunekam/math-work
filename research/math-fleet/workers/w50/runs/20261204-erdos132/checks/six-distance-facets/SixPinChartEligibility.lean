import SixPinChartAssembly
import SixPinRuleCensus
import Mathlib.Data.Finset.Card

namespace Erdos132.SixPinMeasurements

open Finset
open Erdos132.SixPinReadout (edgeList observed_map)
open Erdos132.SixPinClique (Bank)
open Erdos132.SixPinPairCensus (observed)
open Erdos132.SixPinRules (spoke SingleBank)
open Erdos132.ScarceColourCover (spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

def pinEdges : List (Fin 11 × Fin 11) :=
  (edgeList (List.range 6)).map fun p=>(oldSite (Fin.ofNat 6 p.1),oldSite (Fin.ofNat 6 p.2))

def spokeEdges (a : Fin 5) : List (Fin 11 × Fin 11) :=
  (List.range 6).map fun i=>(oldSite (Fin.ofNat 6 i),newSite a)

def sevenEdges (a : Fin 5) := pinEdges++spokeEdges a

def eightEdges (a b : Fin 5) (vs : List Nat) : List (Fin 11 × Fin 11) :=
  (edgeList vs).map fun e=>(place8 a b (Fin.ofNat 8 e.1),place8 a b (Fin.ofNat 8 e.2))

def singleSites (a : Fin 5) : Finset (Fin 11) := univ.image (place7 a)
def erasedSites (a b : Fin 5) (m : Fin 8) : Finset (Fin 11) :=
  (univ.erase m).image (place8 a b)

theorem seven_edge_count : ∀a,(sevenEdges a).Nodup ∧ ∀e∈sevenEdges a,e.1<e.2 := by decide

theorem single_complete : ∀ a,(singleSites a).card=7 ∧ ∀i∈singleSites a,
    ∀j∈singleSites a,i<j → (i,j)∈sevenEdges a := by decide

set_option maxHeartbeats 0 in
theorem eight_edge_count : ∀a b : Fin 5,a<b → (eightEdges a b (List.range 8)).Nodup ∧
    ∀e∈eightEdges a b (List.range 8),e.1<e.2 := by decide

set_option maxHeartbeats 0 in
theorem erased_complete : ∀a b : Fin 5,a<b → ∀m : Fin 8,(erasedSites a b m).card=7 ∧
    ∀i∈erasedSites a b m,∀j∈erasedSites a b m,i<j →
      (i,j)∈eightEdges a b ((List.range 8).erase m.val) := by decide

def Chart.hues {A} (q : Chart A) (edges : List (Fin 11 × Fin 11)) : List Nat :=
  edges.map fun e=>(q.label e.1 e.2).val

theorem Chart.nat_count_le {A} (q : Chart A) (edges : List (Fin 11 × Fin 11))
    (distinct : edges.Nodup) (forward : ∀e∈edges,e.1<e.2) (c : Fin 5) :
    (q.hues edges).count c.val≤pairMultiplicity A (q.value c) := by
  let labels:=edges.map fun e=>q.label e.1 e.2
  have changeType : (labels.map Fin.val).count c.val=labels.count c := by
    rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
    apply List.countP_congr
    intro v _
    change (v.val==c.val)=true ↔ (v==c)=true
    simp only [beq_iff_eq,Fin.val_inj]
  have same : q.hues edges=labels.map Fin.val := by
    simp only [hues,labels,List.map_map,Function.comp_def]
  rw [same,changeType]
  exact q.count_le edges distinct forward c

theorem Chart.all_hues {A} (q : Chart A) (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card)
    (s : Finset (Fin 11)) (edges : List (Fin 11 × Fin 11)) (size : s.card=7)
    (covers : ∀i∈s,∀j∈s,i<j → (i,j)∈edges) (c : Fin 5) : c.val∈q.hues edges := by
  obtain ⟨i,hi,j,hj,lt,eq⟩:=q.seven_hits seven s size c
  exact List.mem_map.mpr ⟨(i,j),covers i hi j hj lt,congrArg Fin.val eq⟩

theorem Chart.spoke_labels {A} (q : Chart A) (a : Fin 5) :
    (List.range 6).map (spoke (q.starCode a))=q.hues (spokeEdges a) := by
  simp only [hues,spokeEdges,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun i hi=>q.star_read a (List.mem_range.mp hi))

theorem Chart.pin_labels {A} (q : Chart A) (base : Bank) (fit : q.matches base) :
    base.base=q.hues pinEdges := by
  simpa only [matches,hues,pinEdges,List.map_map,Function.comp_def,pinLabel] using fit

theorem Chart.single_eligible {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (single : SingleBank) (same : single.baseHues=base.base) (a : Fin 5)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) :
    single.eligible (q.starCode a)=true := by
  have word : single.baseHues++(List.range 6).map (spoke (q.starCode a))=q.hues (sevenEdges a) := by
    rw [same,q.pin_labels base fit,q.spoke_labels a]
    exact (List.map_append (f:=fun e : Fin 11 × Fin 11=>(q.label e.1 e.2).val)).symm
  unfold SingleBank.eligible
  rw [word]
  apply List.all_eq_true.mpr
  intro i hi
  let c : Fin 5:=⟨i,List.mem_range.mp hi⟩
  obtain ⟨size,covers⟩:=single_complete a
  obtain ⟨distinct,forward⟩:=seven_edge_count a
  exact decide_eq_true ⟨List.count_pos_iff.mpr (q.all_hues seven _ _ size covers c),
    (q.nat_count_le _ distinct forward c).trans (cap _)⟩

private theorem edge_member {vs : List Nat} {e : Nat × Nat} (h : e∈edgeList vs) :
    e.1∈vs ∧ e.2∈vs ∧ e.1<e.2 := by
  obtain ⟨i,hi,part⟩:=List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp part
  have cut:=List.mem_filter.mp hj
  exact ⟨hi,cut.1,of_decide_eq_true cut.2⟩

theorem Chart.pair_labels {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a b : Fin 5) (vs : List Nat) (bound : ∀i∈vs,i<8) :
    observed base (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val vs =
      q.hues (eightEdges a b vs) := by
  rw [observed_map]
  simp only [hues,eightEdges,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hi,hj,lt⟩:=edge_member hp
  have left : Fin.ofNat 8 p.1=(⟨p.1,bound _ hi⟩ : Fin 8) := Fin.ext (Nat.mod_eq_of_lt (bound _ hi))
  have right : Fin.ofNat 8 p.2=(⟨p.2,bound _ hj⟩ : Fin 8) := Fin.ext (Nat.mod_eq_of_lt (bound _ hj))
  rw [left,right]
  exact q.pair_read base fit a b _ _ lt

theorem Chart.pair_eligible {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a b : Fin 5) (order : a<b)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) :
    Erdos132.SixPinPairCensus.eligible base (q.starCode a) (q.starCode b)
      (q.label (newSite a) (newSite b)).val=true := by
  unfold Erdos132.SixPinPairCensus.eligible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [q.pair_labels base fit a b (List.range 8) (fun _ h=>List.mem_range.mp h)]
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨distinct,forward⟩:=eight_edge_count a b order
    exact decide_eq_true ((q.nat_count_le _ distinct forward ⟨d,List.mem_range.mp hd⟩).trans (cap _))
  · apply List.all_eq_true.mpr
    intro omit ho
    rw [q.pair_labels base fit a b ((List.range 8).erase omit)
      (fun _ h=>List.mem_range.mp (List.mem_of_mem_erase h))]
    apply List.all_eq_true.mpr
    intro d hd
    let m : Fin 8:=⟨omit,List.mem_range.mp ho⟩
    obtain ⟨size,covers⟩:=erased_complete a b order m
    exact List.contains_iff_mem.mpr (q.all_hues seven _ _ size covers ⟨d,List.mem_range.mp hd⟩)

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.seven_edge_count
#print axioms Erdos132.SixPinMeasurements.single_complete
#print axioms Erdos132.SixPinMeasurements.eight_edge_count
#print axioms Erdos132.SixPinMeasurements.erased_complete
#print axioms Erdos132.SixPinMeasurements.Chart.nat_count_le
#print axioms Erdos132.SixPinMeasurements.Chart.all_hues
#print axioms Erdos132.SixPinMeasurements.Chart.spoke_labels
#print axioms Erdos132.SixPinMeasurements.Chart.pin_labels
#print axioms Erdos132.SixPinMeasurements.Chart.single_eligible
#print axioms Erdos132.SixPinMeasurements.Chart.pair_labels
#print axioms Erdos132.SixPinMeasurements.Chart.pair_eligible
