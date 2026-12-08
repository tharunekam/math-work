import SparseSixPalette

namespace Erdos132.SixPinMeasurements

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PlanarGram (sqDist)
open Erdos132.DirectSixNormalization (Catalogue Normal Drawing)
open Erdos132.SixPinExcluded (LocalBound)
open Erdos132.SixPinRules (SingleBank)
open Erdos132.SixPinPairCensus (Census baseWord)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.SixPinReadout (edgeList)
open OMA.S_erdos_132 (pairMultiplicity)

private def combined (pins : Fin 6 ↪ Plane) (extra : Fin 5 ↪ Plane)
    (apart : ∀i j,pins i≠extra j) : Fin 11 ↪ Plane where
  toFun t:=if h : t.val<6 then pins ⟨t.val,h⟩ else extra ⟨t.val-6,by have ub:=t.isLt;omega⟩
  inj' := by
    intro i j eq
    by_cases hi : i.val<6
    · by_cases hj : j.val<6
      · simp only [dif_pos hi,dif_pos hj] at eq
        exact Fin.ext (congrArg Fin.val (pins.injective eq))
      · simp only [dif_pos hi,dif_neg hj] at eq
        exact False.elim (apart _ _ eq)
    · by_cases hj : j.val<6
      · simp only [dif_neg hi,dif_pos hj] at eq
        exact False.elim (apart _ _ eq.symm)
      · simp only [dif_neg hi,dif_neg hj] at eq
        have ij : i.val-6=j.val-6 := congrArg Fin.val (extra.injective eq)
        apply Fin.ext
        omega

structure Registered (word : Nat) where
  singles : SingleBank
  pairs : Census
  bound : LocalBound singles pairs
  sameWord : singles.base=baseWord pairs.bank
  sameHues : singles.baseHues=pairs.bank.base
  digits : pairs.bank.base=(edgeList (List.range 6)).map (fun e=>digit 6 word e.1 e.2)
  width : ∀i j : Fin 6,i<j → digit 6 word i j<4

private theorem observed_edge {vs : List Nat} {e : Nat × Nat} (h : e∈edgeList vs) :
    e.1∈vs ∧ e.2∈vs ∧ e.1<e.2 := by
  obtain ⟨i,hi,part⟩:=List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp part
  have cut:=List.mem_filter.mp hj
  exact ⟨hi,cut.1,of_decide_eq_true cut.2⟩

theorem chart_from_drawing {A B : Finset Plane} (sub : B⊆A) (size : A.card=11) (six : B.card=6)
    (pal : SplitPalette A B) {word : Nat} (d : Drawing 6 B pal.squared word) (root : Registered word) :
    ∃q : Chart A,q.pins=B ∧ q.matches root.pairs.bank := by
  classical
  let remain:=A\B
  have nr : remain.card=5 := by rw [show remain=A\B from rfl,card_sdiff_of_subset sub,size,six]
  let enum : ↥remain ≃ Fin 5:=Finset.equivFinOfCardEq nr
  let extra : Fin 5 ↪ Plane:=⟨fun j=>(enum.symm j).val,Subtype.val_injective.comp enum.symm.injective⟩
  have apart (i : Fin 6) (j : Fin 5) : d.site i≠extra j := by
    intro eq
    exact (mem_sdiff.mp (enum.symm j).property).2 ((d.enumerates _).mpr ⟨i,eq⟩)
  let site:=combined d.site extra apart
  have old (i : Fin 6) : site (oldSite i)=d.site i := dif_pos i.isLt
  have inside (t : Fin 11) : site t∈A := by
    by_cases h : t.val<6
    · have eq : site t=d.site ⟨t.val,h⟩ := dif_pos h
      exact sub ((d.enumerates _).mpr ⟨_,eq.symm⟩)
    · let j : Fin 5:=⟨t.val-6,by have upper:=t.isLt;omega⟩
      have eq : site t=extra j := dif_neg h
      rw [eq]
      exact (mem_sdiff.mp (enum.symm j).property).1
  have palette (i j : Fin 11) : ∃c,i≠j → dist (site i) (site j)=pal.fullValue d.colors c := by
    by_cases ne : i≠j
    · have actual : dist (site i) (site j)∈spectrum A :=
        mem_image.mpr ⟨(site i,site j),mem_offDiag.mpr ⟨inside i,inside j,site.injective.ne ne⟩,rfl⟩
      obtain ⟨c,eq⟩:=pal.full_covers d.colors actual
      exact ⟨c,fun _=>eq.symm⟩
    · exact ⟨0,fun h=>False.elim (ne h)⟩
  choose lab measured using palette
  let q : Chart A:=⟨site,inside,lab,pal.fullValue d.colors,pal.full_one d.colors,
    pal.full_positive d.colors,measured⟩
  have pins : q.pins=B := by
    ext x
    constructor
    · intro mem
      obtain ⟨i,_,eq⟩:=mem_image.mp mem
      exact (d.enumerates x).mpr ⟨i,(old i).symm.trans eq⟩
    · intro hx
      obtain ⟨i,eq⟩:=(d.enumerates x).mp hx
      exact mem_image.mpr ⟨i,mem_univ _,(old i).trans eq⟩
  refine ⟨q,pins,?_⟩
  change root.pairs.bank.base=(edgeList (List.range 6)).map _
  rw [root.digits]
  apply List.map_congr_left
  intro v hv
  obtain ⟨memI,memJ,lt⟩:=observed_edge hv
  let i : Fin 6:=⟨v.1,List.mem_range.mp memI⟩
  let j : Fin 6:=⟨v.2,List.mem_range.mp memJ⟩
  have li : i<j := lt
  have width:=root.width i j li
  have dij:=d.measured i j (ne_of_lt li)
  have positive:=pal.old_pos (d.colors (colour (k:=4) word i j))
  have positiveD : 0≤dist (d.site i) (d.site j) := dist_nonneg
  have physical : dist (d.site i) (d.site j)=pal.old (d.colors (colour (k:=4) word i j)) := by
    change dist (d.site i) (d.site j)^2=(pal.old (d.colors (colour (k:=4) word i j)))^2 at dij
    nlinarith only [dij,positive,positiveD]
  have atPin : q.label (oldSite i) (oldSite j)=oldColor (colour (k:=4) word i j) := by
    apply q.value_injective
    have neq : oldSite i≠oldSite j := old_inj.ne (ne_of_lt li)
    rw [←q.measured _ _ neq]
    change dist (site (oldSite i)) (site (oldSite j))=pal.fullValue d.colors (oldColor _)
    rw [old i,old j,pal.full_old,physical]
  have ri : Fin.ofNat 6 v.1=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have rj : Fin.ofNat 6 v.2=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold Chart.pinLabel
  rw [ri,rj,atPin]
  change digit 6 word i j=digit 6 word i j%4
  exact (Nat.mod_eq_of_lt width).symm

/-- Every sparse six-point subset would produce one of the certified roots and
contradict the actual ambient multiplicities. The resulting assertion is the
exact input expected by the eleven-site regular-polygon geometry. -/
theorem no_sparse_six (c4 c5 c6 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (registered : ∀r<c6.positiveCount,Nonempty (Registered (c6.positiveWord r)))
    (A : Finset Plane) (size : A.card=11) (fiveA : (spectrum A).card=5)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) :
    ∀B⊆A,B.card=6 → 5≤(spectrum B).card := by
  intro B sub nr
  by_contra notDense
  have few : (spectrum B).card≤4 := by omega
  obtain ⟨pal⟩:=split_exists sub fiveA few
  obtain ⟨r,hr,⟨drawing⟩⟩:=Erdos132.DirectSixNormalization.six_points c4 c5 c6 four five six
    B nr pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨root⟩:=registered r hr
  obtain ⟨q,same,modeled⟩:=chart_from_drawing sub size nr pal drawing root
  have small : (spectrum q.pins).card≤4 := same.symm ▸ few
  exact q.reject_root root.singles root.pairs root.bound modeled root.sameWord root.sameHues small seven cap

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.chart_from_drawing
#print axioms Erdos132.SixPinMeasurements.no_sparse_six
