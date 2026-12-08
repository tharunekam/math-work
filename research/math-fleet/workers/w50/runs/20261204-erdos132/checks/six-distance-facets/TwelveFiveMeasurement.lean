import TwelveFivePalette
import SevenMeasuredSites
import SevenPinObservedStars

namespace Erdos132.TwelveFiveMeasurement
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PlanarGram (sqDist)
open Erdos132.SixPinMeasurements (SplitPalette oldColor)
open Erdos132.DirectSixNormalization (Drawing)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.SevenPinGeometry (encode encoded_small encoded_at)

structure Measurement (A : Finset Plane) where
  site : Fin 12 ↪ Plane
  inside : ∀i,site i∈A
  label : Fin 12 → Fin 12 → Fin 5
  value : Fin 5 → ℝ
  value_injective : Function.Injective value
  positive : ∀c,0<value c
  measured : ∀i j,i≠j → dist (site i) (site j)=value (label i j)

def pin (i : Fin 7) : Fin 12 := ⟨i.val,by omega⟩
def outside (j : Fin 5) : Fin 12 := ⟨7+j.val,by omega⟩
theorem pin_injective : Function.Injective pin := by decide
theorem outside_injective : Function.Injective outside := by decide

noncomputable def sevenPins {A} (q : Measurement A) : Finset Plane := by
  classical
  exact univ.image (fun i : Fin 7=>q.site (pin i))
def Form {A} (q : Measurement A) (word : Nat) : Prop :=
  ∀i j : Fin 7,i<j → (q.label (pin i) (pin j)).val=digit 7 word i j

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

theorem measurement_from_seven {A B : Finset Plane} (sub : B⊆A) (size : A.card=12) (seven : B.card=7)
    (pal : SplitPalette A B) {word : Nat} (d : Drawing 7 B pal.squared word) (width : ∀i j : Fin 7,i<j → digit 7 word i j<4) :
    ∃q : Measurement A,sevenPins q=B ∧ Form q word := by
  classical
  let remain:=A\B
  have nr : remain.card=5 := by rw [show remain=A\B from rfl,card_sdiff_of_subset sub,size,seven]
  let enum : ↥remain ≃ Fin 5:=Finset.equivFinOfCardEq nr
  let extra : Fin 5 ↪ Plane:=⟨fun j=>(enum.symm j).val,Subtype.val_injective.comp enum.symm.injective⟩
  have apart (i : Fin 7) (j : Fin 5) : d.site i≠extra j := by
    intro eq
    exact (mem_sdiff.mp (enum.symm j).property).2 ((d.enumerates _).mpr ⟨i,eq⟩)
  let site:=combined d.site extra apart
  have old (i : Fin 7) : site (pin i)=d.site i := dif_pos i.isLt
  have inside (t : Fin 12) : site t∈A := by
    by_cases h : t.val<7
    · have eq : site t=d.site ⟨t.val,h⟩ := dif_pos h
      exact sub ((d.enumerates _).mpr ⟨_,eq.symm⟩)
    · let j : Fin 5:=⟨t.val-7,by have upper:=t.isLt;omega⟩
      have eq : site t=extra j := dif_neg h
      rw [eq]
      exact (mem_sdiff.mp (enum.symm j).property).1
  have palette (i j : Fin 12) : ∃c,i≠j → dist (site i) (site j)=pal.fullValue d.colors c := by
    by_cases ne : i≠j
    · have actual : dist (site i) (site j)∈spectrum A :=
        mem_image.mpr ⟨(site i,site j),mem_offDiag.mpr ⟨inside i,inside j,site.injective.ne ne⟩,rfl⟩
      obtain ⟨c,eq⟩:=pal.full_covers d.colors actual
      exact ⟨c,fun _=>eq.symm⟩
    · exact ⟨0,fun h=>False.elim (ne h)⟩
  choose lab measured using palette
  let q : Measurement A:=⟨site,inside,lab,pal.fullValue d.colors,pal.full_one d.colors,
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
    have pr : (dist (d.site i) (d.site j)-pal.old (d.colors (colour (k:=4) word i j)))*
        (dist (d.site i) (d.site j)+pal.old (d.colors (colour (k:=4) word i j)))=0 := by nlinarith only [dij]
    exact sub_eq_zero.mp ((mul_eq_zero.mp pr).resolve_right (ne_of_gt (add_pos_of_nonneg_of_pos positiveD positive)))
  have atPin : q.label (pin i) (pin j)=oldColor (colour (k:=4) word i j) := by
    apply q.value_injective
    rw [←q.measured _ _ (pin_injective.ne (ne_of_lt lt))]
    change dist (site (pin i)) (site (pin j))=pal.fullValue d.colors (oldColor _)
    rw [old i,old j,pal.full_old,physical]
  rw [atPin]
  exact Nat.mod_eq_of_lt (width i j lt)


theorem Measurement.symmetric {A} (q : Measurement A) (i j : Fin 12) : q.label i j=q.label j i := by
  by_cases same : i=j
  · rw [same]
  · apply q.value_injective
    rw [←q.measured _ _ same,←q.measured _ _ same.symm,dist_comm]

def code {A} (q : Measurement A) (j : Fin 5) : Nat := encode (fun i=>q.label (pin i) (outside j))

private theorem separated : ∀i : Fin 7,∀j : Fin 5,pin i≠outside j := by decide

theorem unique {A} (q : Measurement A) (seven : (sevenPins q).card=7)
    (few : (spectrum (sevenPins q)).card≤4) : Function.Injective (code q) := by
  intro a b eq
  apply outside_injective
  apply q.site.injective
  apply Erdos132.DistinctAnchorStars.identifies (sevenPins q) (by omega)
  intro p hp
  obtain ⟨i,_,rfl⟩:=mem_image.mp hp
  have same : q.label (pin i) (outside a)=q.label (pin i) (outside b) := by
    apply Fin.ext
    have wa:=encoded_at (fun j=>q.label (pin j) (outside a)) i
    have wb:=encoded_at (fun j=>q.label (pin j) (outside b)) i
    change code q a/5^i.val%5=_ at wa
    change code q b/5^i.val%5=_ at wb
    rw [eq] at wa
    exact wa.symm.trans wb
  rw [q.measured _ _ (separated i a),q.measured _ _ (separated i b),same]

end Erdos132.TwelveFiveMeasurement
#print axioms Erdos132.TwelveFiveMeasurement.measurement_from_seven
#print axioms Erdos132.TwelveFiveMeasurement.unique
