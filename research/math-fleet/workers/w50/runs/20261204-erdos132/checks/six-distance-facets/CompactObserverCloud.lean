import UncappedSparseSevenCanonical

namespace Erdos132.SevenPinGeometry
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixPinMeasurements (Chart SplitPalette oldColor)
open Erdos132.DirectSixNormalization (Drawing)
open Erdos132.ReflectedPattern (digit colour)

structure Cloud (A : Finset Plane) (word : Nat) where
  old : Fin 7 ↪ Plane
  inside : ∀i,old i∈A
  label : Plane → Plane → Fin 5
  value : Fin 5 → ℝ
  injective : Function.Injective value
  positive : ∀c,0<value c
  measured : ∀x∈A,∀y∈A,x≠y → dist x y=value (label x y)
  formed : ∀i j : Fin 7,i<j → (label (old i) (old j)).val=digit 7 word i j

noncomputable def Cloud.pins {A w} (c : Cloud A w) : Finset Plane :=
  Finset.univ.map c.old

def Cloud.raw {A w} (c : Cloud A w) (p : Plane) := encode (fun i=>c.label (c.old i) p)

theorem cloud_from_drawing {A B : Finset Plane} {w : Nat} (sub : B⊆A) (p : SplitPalette A B)
    (d : Drawing 7 B p.squared w) (width : ∀i j : Fin 7,i<j → digit 7 w i j<4) :
    ∃c : Cloud A w,c.pins=B := by
  classical
  have palette (x y : Plane) : ∃l : Fin 5,x∈A → y∈A → x≠y → dist x y=p.fullValue d.colors l := by
    by_cases live : x∈A ∧ y∈A ∧ x≠y
    · have seen : dist x y∈spectrum A:=mem_image.mpr ⟨(x,y),mem_offDiag.mpr live,rfl⟩
      obtain ⟨i,eq⟩:=p.full_covers d.colors seen
      exact ⟨i,fun _ _ _=>eq.symm⟩
    · exact ⟨0,fun hx hy h=>False.elim (live ⟨hx,hy,h⟩)⟩
  choose lab measured using palette
  have inside (i : Fin 7) : d.site i∈A:=sub ((d.enumerates _).mpr ⟨i,rfl⟩)
  have formed (i j : Fin 7) (lt : i<j) : (lab (d.site i) (d.site j)).val=digit 7 w i j := by
    have actual:=d.measured i j (ne_of_lt lt)
    have positive:=p.old_pos (d.colors (colour (k:=4) w i j))
    have nonnegative : 0≤dist (d.site i) (d.site j):=dist_nonneg
    have equality : dist (d.site i) (d.site j)=p.old (d.colors (colour (k:=4) w i j)) := by
      change dist (d.site i) (d.site j)^2=(p.old (d.colors (colour (k:=4) w i j)))^2 at actual
      nlinarith only [actual,positive,nonnegative]
    have given:=measured (d.site i) (d.site j) (inside i) (inside j) (d.site.injective.ne (ne_of_lt lt))
    have same : lab (d.site i) (d.site j)=oldColor (colour (k:=4) w i j):=p.full_one d.colors (by
      rw [←given,p.full_old,equality])
    rw [same]
    exact Nat.mod_eq_of_lt (width i j lt)
  let g : Cloud A w:=⟨d.site,inside,lab,p.fullValue d.colors,p.full_one d.colors,
    p.full_positive d.colors,fun x hx y hy ne=>measured x y hx hy ne,formed⟩
  refine ⟨g,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,eq⟩:=mem_map.mp hx
    exact (d.enumerates _).mpr ⟨i,eq⟩
  · intro hx
    obtain ⟨i,eq⟩:=(d.enumerates _).mp hx
    exact mem_map.mpr ⟨i,mem_univ _,eq⟩

private def glue (pins : Fin 7 ↪ Plane) (extra : Fin 4 ↪ Plane)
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


theorem Cloud.local_chart {A w} (c : Cloud A w) (T : Finset Plane)
    (sub : T⊆A\c.pins) (four : T.card=4) :
    ∃q : Chart A,Form q w ∧ sevenPins q=c.pins ∧
      (∀x∈T,∃a : Fin 4,q.site (outside a)=x) ∧
      (∀a : Fin 4,code q a=c.raw (q.site (outside a))) ∧
      (∀a b : Fin 4,q.label (outside a) (outside b)=c.label (q.site (outside a)) (q.site (outside b))) := by
  classical
  let e : ↥T ≃ Fin 4:=Finset.equivFinOfCardEq four
  let extra : Fin 4 ↪ Plane:=⟨fun j=>(e.symm j).val,Subtype.val_injective.comp e.symm.injective⟩
  have extra_in (a : Fin 4) : extra a∈A\c.pins:=sub (e.symm a).property
  have apart (i : Fin 7) (j : Fin 4) : c.old i≠extra j := by
    intro eq
    exact (mem_sdiff.mp (extra_in j)).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  let site:=glue c.old extra apart
  have old (i : Fin 7) : site (pin i)=c.old i:=dif_pos i.isLt
  have outside_site (a : Fin 4) : site (outside a)=extra a := by
    have large : ¬(outside a).val<7 := by change ¬7+a.val<7;omega
    change (if h : (outside a).val<7 then _ else _)=_
    rw [dif_neg large]
    apply congrArg extra
    apply Fin.ext
    change 7+a.val-7=a.val
    omega
  have inside (t : Fin 11) : site t∈A := by
    by_cases small : t.val<7
    · have o : t=pin ⟨t.val,small⟩:=rfl
      rw [o,old]
      exact c.inside _
    · let a : Fin 4:=⟨t.val-7,by have upper:=t.isLt;omega⟩
      have form : t=outside a := by apply Fin.ext;change t.val=7+(t.val-7);omega
      rw [form,outside_site]
      exact (mem_sdiff.mp (extra_in a)).1
  let q : Chart A:=⟨site,inside,fun i j=>c.label (site i) (site j),c.value,c.injective,c.positive,
    fun i j ne=>c.measured (site i) (inside i) (site j) (inside j) (site.injective.ne ne)⟩
  refine ⟨q,?_,?_,?_,?_,fun _ _=>rfl⟩
  · intro i j lt
    change (c.label (site (pin i)) (site (pin j))).val=_
    rw [old,old]
    exact c.formed i j lt
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩:=mem_image.mp hx
      exact mem_map.mpr ⟨i,mem_univ _,(old i).symm.trans hi⟩
    · intro hx
      obtain ⟨i,_,hi⟩:=mem_map.mp hx
      exact mem_image.mpr ⟨i,mem_univ _,(old i).trans hi⟩
  · intro x hx
    let xx : ↥T:=⟨x,hx⟩
    exact ⟨e xx,(outside_site _).trans (congrArg Subtype.val (e.symm_apply_apply xx))⟩
  · intro a
    apply congrArg encode
    funext i
    change c.label (site (pin i)) (site (outside a))=_
    rw [old]
end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.cloud_from_drawing
#print axioms Erdos132.SevenPinGeometry.Cloud.local_chart
