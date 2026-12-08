import SevenPinObservedStars

namespace Erdos132.SevenPinGeometry

open Finset
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixPinReadout (edgeList)
open Erdos132.SixPinRules (spoke)
open Erdos132.SevenAnchorPairs (Bank starCount mass)
open Erdos132.ShortStarCover (inFour pairWord heavy_realized_four)
open Erdos132.DirectSixNormalization (Catalogue Normal)
open OMA.S_erdos_132 (pairMultiplicity)

def anchorEdges : List (Fin 11 × Fin 11) :=
  (edgeList (List.range 7)).map fun p=>(pin (Fin.ofNat 7 p.1),pin (Fin.ofNat 7 p.2))

def spokes (a : Fin 4) : List (Fin 11 × Fin 11) :=
  (List.range 7).map (fun i=>(pin (Fin.ofNat 7 i),outside a))

def visible (a b c d : Fin 4) : List (Fin 11 × Fin 11) :=
  anchorEdges++spokes a++spokes b++spokes c++spokes d

theorem one_ordered : ∀a,(anchorEdges++spokes a).Nodup ∧ ∀e∈anchorEdges++spokes a,e.1<e.2 := by decide

set_option maxHeartbeats 0 in
theorem four_ordered : ∀a b c d : Fin 4,[a,b,c,d].Nodup →
    (visible a b c d).Nodup ∧ ∀e∈visible a b c d,e.1<e.2 := by decide

private theorem old_window {v : Nat × Nat} (h : v∈edgeList (List.range 7)) :
    v.1<7 ∧ v.2<7 ∧ v.1<v.2 := by
  obtain ⟨i,hi,part⟩:=List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp part
  have cut:=List.mem_filter.mp hj
  exact ⟨List.mem_range.mp hi,List.mem_range.mp cut.1,of_decide_eq_true cut.2⟩

theorem old_labels {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w) :
    root.context.bank.original=q.hues anchorEdges := by
  rw [root.edges]
  simp only [Chart.hues,anchorEdges,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hi,hj,lt⟩:=old_window hp
  exact fixed_edge q given hi hj lt

theorem star_labels {A} (q : Chart A) (a : Fin 4) :
    (List.range 7).map (spoke (code q a))=q.hues (spokes a) := by
  simp only [Chart.hues,spokes,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun i hi=>ray q a (List.mem_range.mp hi))

theorem counted (s c : Nat) : ((List.range 7).map (spoke s)).count c=starCount s c := by
  rw [List.count_eq_countP,List.countP_map]
  unfold starCount
  rw [←List.countP_eq_length_filter]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,spoke]

theorem retained {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w)
    (cap : ∀d,pairMultiplicity A d≤13) (a : Fin 4) : code q a∈root.context.bank.stars := by
  apply root.keep (code q a) (encoded_small _) ?_ (single_model q given a)
  unfold Erdos132.PinReducer.Bank.light
  rw [root.order,root.old,old_labels q root given,star_labels q a]
  rw [show q.hues anchorEdges++q.hues (spokes a)=q.hues (anchorEdges++spokes a) from List.map_append.symm]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨unique,order⟩:=one_ordered a
  exact decide_eq_true ((q.nat_count_le _ unique order ⟨c,List.mem_range.mp hc⟩).trans (cap _))

theorem mass_labels {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w)
    (a b c d : Fin 4) (h : Nat) :
    mass root.context.bank (code q a) (code q b) (code q c) (code q d) h=
      (q.hues (visible a b c d)).count h := by
  have each (j : Fin 4) : starCount (code q j) h=(q.hues (spokes j)).count h := by
    rw [←counted,star_labels]
  have app (l r : List (Fin 11 × Fin 11)) : q.hues (l++r)=q.hues l++q.hues r := List.map_append
  simp only [mass,old_labels q root given,each,visible,app,List.count_append,Nat.add_assoc]

theorem codes_distinct {A} (q : Chart A) (seven : (sevenPins q).card=7)
    (few : (spectrum (sevenPins q)).card≤4) : Function.Injective (code q) := by
  intro a b eq
  apply outside_injective
  apply q.site.injective
  apply Erdos132.DistinctAnchorStars.identifies (sevenPins q) (by omega)
  intro p hp
  obtain ⟨i,_,rfl⟩:=mem_image.mp hp
  have separated : ∀i : Fin 7,∀j : Fin 4,pin i≠outside j := by decide
  have same : q.label (pin i) (outside a)=q.label (pin i) (outside b) := by
    apply Fin.ext
    have wa:=encoded_at (fun j=>q.label (pin j) (outside a)) i
    have wb:=encoded_at (fun j=>q.label (pin j) (outside b)) i
    change code q a/5^i.val%5=_ at wa
    change code q b/5^i.val%5=_ at wb
    rw [eq] at wa
    exact wa.symm.trans wb
  rw [q.measured _ _ (separated i a),q.measured _ _ (separated i b),same]

theorem conflict {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w)
    (seven : (sevenPins q).card=7) (few : (spectrum (sevenPins q)).card≤4)
    (cap : ∀d,pairMultiplicity A d≤13) : False := by
  obtain ⟨e,ascending⟩:=Erdos132.PhysicalSixSpokes.sorted_labels (code q) (codes_distinct q seven few)
  let raw:=fun j : Fin 4=>code q (e j)
  have sorted : raw 0<raw 1 ∧ raw 1<raw 2 ∧ raw 2<raw 3 :=
    ⟨ascending (by decide),ascending (by decide),ascending (by decide)⟩
  obtain ⟨h,small,heavy⟩:=heavy_realized_four root.context root.present
    (retained q root given cap (e 0)) (retained q root given cap (e 1))
    (retained q root given cap (e 2)) (retained q root given cap (e 3)) sorted (by
    intro g _ present
    have choice : ∃i j : Fin 4,i≠j ∧ g.u=raw i ∧ g.v=raw j := by
      rcases of_decide_eq_true present with eq|eq|eq|eq|eq|eq
      · exact ⟨0,1,by decide,eq⟩
      · exact ⟨0,2,by decide,eq⟩
      · exact ⟨0,3,by decide,eq⟩
      · exact ⟨1,2,by decide,eq⟩
      · exact ⟨1,3,by decide,eq⟩
      · exact ⟨2,3,by decide,eq⟩
    obtain ⟨i,j,ne,left,right⟩:=choice
    rw [left,right]
    exact ⟨q.label (outside (e i)) (outside (e j)),pair_model q root given (e i) (e j) (e.injective.ne ne)⟩)
  have distinct : [e 0,e 1,e 2,e 3].Nodup :=
    (show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map e.injective
  obtain ⟨noRepeat,forward⟩:=four_ordered _ _ _ _ distinct
  have light:=(q.nat_count_le _ noRepeat forward ⟨h,small⟩).trans (cap _)
  rw [mass_labels q root given] at heavy
  omega

theorem no_sparse_seven (c4 c5 c6 c7 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (seven : ∀i<c6.positiveCount,Normal c7 7 (c6.positiveWord i))
    (registered : ∀r<c7.positiveCount,Nonempty (Registered (c7.positiveWord r)))
    (A : Finset Plane) (size : A.card=11) (fiveA : (spectrum A).card=5)
    (cap : ∀d,pairMultiplicity A d≤13) : ∀B⊆A,B.card=7 → 5≤(spectrum B).card := by
  intro B sub nr
  by_contra notDense
  have few : (spectrum B).card≤4 := by omega
  obtain ⟨pal⟩:=Erdos132.SixPinMeasurements.split_exists sub fiveA few
  obtain ⟨i,hi,⟨d⟩⟩:=Erdos132.SevenNormalization.seven_points c4 c5 c6 c7 four five six seven
    B nr pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨root⟩:=registered i hi
  obtain ⟨q,same,formed⟩:=chart_from_seven sub size nr pal d root.width
  exact conflict q root formed (same.symm ▸ nr) (same.symm ▸ few) cap

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.retained
#print axioms Erdos132.SevenPinGeometry.mass_labels
#print axioms Erdos132.SevenPinGeometry.codes_distinct
#print axioms Erdos132.SevenPinGeometry.conflict
#print axioms Erdos132.SevenPinGeometry.no_sparse_seven
