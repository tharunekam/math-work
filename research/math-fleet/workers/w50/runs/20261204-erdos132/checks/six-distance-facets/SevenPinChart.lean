import NoSparseSixPhysical
import SevenMeasuredSites
import PinReducerGeometry
import ShortStarPhysical

namespace Erdos132.SevenPinGeometry

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PlanarGram (sqDist)
open Erdos132.SixPinMeasurements (Chart SplitPalette oldColor)
open Erdos132.DirectSixNormalization (Drawing)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.SixPinReadout (edgeList)

def pin (i : Fin 7) : Fin 11 := ⟨i.val,by omega⟩
def outside (j : Fin 4) : Fin 11 := ⟨7+j.val,by omega⟩
theorem pin_injective : Function.Injective pin := by decide
theorem outside_injective : Function.Injective outside := by decide

noncomputable def sevenPins {A} (q : Chart A) : Finset Plane := by
  classical
  exact univ.image (fun i : Fin 7=>q.site (pin i))
def Form {A} (q : Chart A) (word : Nat) : Prop :=
  ∀i j : Fin 7,i<j → (q.label (pin i) (pin j)).val=digit 7 word i j

structure Registered (word : Nat) where
  stars : Erdos132.PinReducer.Bank
  context : Erdos132.ShortStarCover.Context
  present : context∈Erdos132.ShortStarCover.allContexts
  order : stars.n=7
  old : stars.edges=context.bank.original
  original : context.bank.original.foldr (fun c t=>c+8*t) 0=word
  edges : context.bank.original=(edgeList (List.range 7)).map (fun p=>digit 7 word p.1 p.2)
  width : ∀i j : Fin 7,i<j → digit 7 word i j<4
  keep : ∀s,s<78125 → stars.light s=true → Erdos132.PinReducer.Model 7 word s → s∈context.bank.stars

private def combined (pins : Fin 7 ↪ Plane) (extra : Fin 4 ↪ Plane)
    (apart : ∀i j,pins i≠extra j) : Fin 11 ↪ Plane where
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

theorem chart_from_seven {A B : Finset Plane} (sub : B⊆A) (size : A.card=11) (seven : B.card=7)
    (pal : SplitPalette A B) {word : Nat} (d : Drawing 7 B pal.squared word) (width : ∀i j : Fin 7,i<j → digit 7 word i j<4) :
    ∃q : Chart A,sevenPins q=B ∧ Form q word := by
  classical
  let remain:=A\B
  have nr : remain.card=4 := by rw [show remain=A\B from rfl,card_sdiff_of_subset sub,size,seven]
  let enum : ↥remain ≃ Fin 4:=Finset.equivFinOfCardEq nr
  let extra : Fin 4 ↪ Plane:=⟨fun j=>(enum.symm j).val,Subtype.val_injective.comp enum.symm.injective⟩
  have apart (i : Fin 7) (j : Fin 4) : d.site i≠extra j := by
    intro eq
    exact (mem_sdiff.mp (enum.symm j).property).2 ((d.enumerates _).mpr ⟨i,eq⟩)
  let site:=combined d.site extra apart
  have old (i : Fin 7) : site (pin i)=d.site i := dif_pos i.isLt
  have inside (t : Fin 11) : site t∈A := by
    by_cases h : t.val<7
    · have eq : site t=d.site ⟨t.val,h⟩ := dif_pos h
      exact sub ((d.enumerates _).mpr ⟨_,eq.symm⟩)
    · let j : Fin 4:=⟨t.val-7,by have upper:=t.isLt;omega⟩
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
  have pins : sevenPins q=B := by
    ext x
    constructor
    · intro mem
      obtain ⟨i,_,eq⟩:=mem_image.mp mem
      exact (d.enumerates x).mpr ⟨i,(old i).symm.trans eq⟩
    · intro hx
      obtain ⟨i,eq⟩:=(d.enumerates x).mp hx
      exact mem_image.mpr ⟨i,mem_univ _,(old i).trans eq⟩
  refine ⟨q,pins,?_⟩
  intro i j lt
  have dij:=d.measured i j (ne_of_lt lt)
  have positive:=pal.old_pos (d.colors (colour (k:=4) word i j))
  have positiveD : 0≤dist (d.site i) (d.site j) := dist_nonneg
  have physical : dist (d.site i) (d.site j)=pal.old (d.colors (colour (k:=4) word i j)) := by
    change dist (d.site i) (d.site j)^2=(pal.old (d.colors (colour (k:=4) word i j)))^2 at dij
    nlinarith only [dij,positive,positiveD]
  have atPin : q.label (pin i) (pin j)=oldColor (colour (k:=4) word i j) := by
    apply q.value_injective
    rw [←q.measured _ _ (pin_injective.ne (ne_of_lt lt))]
    change dist (site (pin i)) (site (pin j))=pal.fullValue d.colors (oldColor _)
    rw [old i,old j,pal.full_old,physical]
  rw [atPin]
  exact Nat.mod_eq_of_lt (width i j lt)

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.pin_injective
#print axioms Erdos132.SevenPinGeometry.chart_from_seven
