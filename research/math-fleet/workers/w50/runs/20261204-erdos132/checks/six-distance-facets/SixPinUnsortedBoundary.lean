import SixPinSortedContradiction

namespace Erdos132.SixPinMeasurements

open Finset
open Erdos132.SixPinExcluded (LocalBound)
open Erdos132.SixPinRules (SingleBank)
open Erdos132.SixPinPairCensus (Census baseWord)
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

def onExtras (e : Equiv.Perm (Fin 5)) (x : Fin 11) : Fin 11 :=
  if h : x.val<6 then x else newSite (e ⟨x.val-6,by have bound:=x.isLt;omega⟩)

theorem on_old (e : Equiv.Perm (Fin 5)) (i : Fin 6) : onExtras e (oldSite i)=oldSite i := by
  exact dif_pos i.isLt

theorem on_new (e : Equiv.Perm (Fin 5)) (j : Fin 5) : onExtras e (newSite j)=newSite (e j) := by
  have far : ¬(newSite j).val<6 := by change ¬6+j.val<6;omega
  simp only [onExtras,dif_neg far]
  apply congrArg newSite
  apply congrArg e
  apply Fin.ext
  change 6+j.val-6=j.val
  omega

private theorem undo (e : Equiv.Perm (Fin 5)) (x : Fin 11) : onExtras e.symm (onExtras e x)=x := by
  by_cases small : x.val<6
  · have form : x=oldSite ⟨x.val,small⟩ := rfl
    rw [form,on_old,on_old]
  · let j : Fin 5:=⟨x.val-6,by have upper:=x.isLt;omega⟩
    have form : newSite j=x := by
      apply Fin.ext
      change 6+(x.val-6)=x.val
      omega
    calc
      onExtras e.symm (onExtras e x)=onExtras e.symm (onExtras e (newSite j)) := by rw [form]
      _ = newSite j := by rw [on_new,on_new,e.symm_apply_apply]
      _ = x := form

def extendExtras (e : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 11) where
  toFun := onExtras e
  invFun := onExtras e.symm
  left_inv := undo e
  right_inv := undo e.symm

def Chart.reorder {A} (q : Chart A) (e : Equiv.Perm (Fin 5)) : Chart A :=
  q.reindex (extendExtras e) (Equiv.refl _)

theorem Chart.stars_reorder {A} (q : Chart A) (e : Equiv.Perm (Fin 5)) (j : Fin 5) :
    (q.reorder e).starCode j=q.starCode (e j) := by
  apply congrArg Erdos132.PhysicalSixSpokes.code
  funext i
  change q.label (onExtras e (oldSite i)) (onExtras e (newSite j))=q.label (oldSite i) (newSite (e j))
  rw [on_old,on_new]

theorem Chart.pins_reorder {A} (q : Chart A) (e : Equiv.Perm (Fin 5))
    (base : Erdos132.SixPinClique.Bank) (fit : q.matches base) : (q.reorder e).matches base := by
  have pins (i j : Nat) : (q.reorder e).pinLabel i j=q.pinLabel i j := by
    change (q.label (onExtras e (oldSite _)) (onExtras e (oldSite _))).val=_
    rw [on_old,on_old]
  change base.base=(Erdos132.SixPinReadout.edgeList (List.range 6)).map _
  rw [show base.base=(Erdos132.SixPinReadout.edgeList (List.range 6)).map
    (fun p=>q.pinLabel p.1 p.2) from fit]
  exact List.map_congr_left fun p _=>(pins p.1 p.2).symm

noncomputable def Chart.pins {A} (q : Chart A) : Finset Plane := by
  classical
  exact univ.image (fun i : Fin 6=>q.site (oldSite i))

theorem old_inj : Function.Injective oldSite := by decide
theorem new_inj : Function.Injective newSite := by decide

theorem Chart.sortable {A} (q : Chart A) (few : (spectrum q.pins).card≤4) :
    ∃ e : Equiv.Perm (Fin 5),StrictMono (q.reorder e).starCode := by
  let fixed:=fun i : Fin 6=>q.site (oldSite i)
  let free : Fin 5 ↪ Plane:=⟨fun i=>q.site (newSite i),q.site.injective.comp new_inj⟩
  have six : q.pins.card=6 := by
    rw [pins,card_image_of_injective _ (q.site.injective.comp old_inj)]
    decide
  have found : ∀p∈q.pins,∃i,fixed i=p := by
    intro p hp
    obtain ⟨i,_,eq⟩:=mem_image.mp hp
    exact ⟨i,eq⟩
  have apart : ∀i : Fin 6,∀j : Fin 5,oldSite i≠newSite j := by decide
  obtain ⟨e,strict⟩:=Erdos132.PhysicalSixSpokes.sorted_targets q.pins six few fixed found free
    (fun j i=>q.label (oldSite i) (newSite j)) q.value (fun j i=>q.measured _ _ (apart i j))
  refine ⟨e,?_⟩
  intro i j lt
  rw [q.stars_reorder e i,q.stars_reorder e j]
  exact strict lt

/-- The registered root contradicts the Euclidean hypotheses for arbitrary
ordering of the five extra sites. The six physical pins retain their labels. -/
theorem Chart.reject_root {A} (q : Chart A) (single : SingleBank) (pairs : Census)
    (verified : LocalBound single pairs) (fit : q.matches pairs.bank)
    (oneBase : single.base=baseWord pairs.bank) (same : single.baseHues=pairs.bank.base)
    (few : (spectrum q.pins).card≤4)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) : False := by
  obtain ⟨e,ordered⟩:=q.sortable few
  exact (q.reorder e).reject_sorted single pairs verified (q.pins_reorder e pairs.bank fit)
    oneBase same ordered seven cap

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.on_old
#print axioms Erdos132.SixPinMeasurements.on_new
#print axioms Erdos132.SixPinMeasurements.extendExtras
#print axioms Erdos132.SixPinMeasurements.Chart.stars_reorder
#print axioms Erdos132.SixPinMeasurements.Chart.pins_reorder
#print axioms Erdos132.SixPinMeasurements.Chart.sortable
#print axioms Erdos132.SixPinMeasurements.Chart.reject_root
