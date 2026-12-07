import TenMeasuredSpectra
import TenMeasuredCatalogues

namespace Erdos132.TenMeasuredCarriers

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CollinearPalette (lengths squaredLengths squared_card measured_squared)
open Erdos132.TenUnivariate (Packet horner residual normalize_measured residual_observed)
open Erdos132.PhysicalPrimaryCatalogue (Measured Observed)
open Erdos132.ReflectedPattern (colour)
open Erdos132.ResidualCarrierIdentities
open OMA.S_erdos_132 (rareDistances)

def Decodes (s : Packet) : Prop :=
  ∀ (t : ℝ) (Y : Fin s.base.palette→ℝ), horner t s.model.root.coefficients=0 →
    (∀ j : Fin s.model.lengths.length, ((s.model.lengths[j.val]).denominator:ℝ)*
      Y (s.measuredHue j)=horner t (s.model.lengths[j.val]).coefficients) →
    ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
      (∀ a : Fin s.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
      (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
        (@colour 10 s.base.palette ⟨s.palette_pos.ne'⟩ s.base.word i j).val 0)

private theorem symmetric (a b : Plane) : sqDist a b=sqDist b a :=
  congrArg (fun x : ℝ=>x^2) (dist_comm a b)

theorem actual_width {k : ℕ} [NeZero k] {w : ℕ} {B : Finset Plane} (q : Fin 10 ≃ B)
    (obs : @Observed 10 k _ w) (X : Fin k→ℝ) (inj : Function.Injective X)
    (edges : ∀ i j : Fin 10,i<j → sqDist (q i).val (q j).val=X (colour (k:=k) w i j)) :
    (lengths B).card=k := by
  classical
  have eq : squaredLengths B=Finset.univ.image X := by
    ext d
    constructor
    · intro hd
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hd
      obtain ⟨⟨a,b⟩,hab,distEq⟩:=Finset.mem_image.mp hr
      obtain ⟨ha,hb,neq⟩:=Finset.mem_offDiag.mp hab
      let i:=q.symm ⟨a,ha⟩
      let j:=q.symm ⟨b,hb⟩
      have ia : (q i).val=a := congrArg Subtype.val (q.apply_symm_apply ⟨a,ha⟩)
      have jb : (q j).val=b := congrArg Subtype.val (q.apply_symm_apply ⟨b,hb⟩)
      have ne : i≠j := fun e=>neq ((ia.symm.trans (congrArg (fun u=>(q u).val) e)).trans jb)
      rw [←distEq]
      change sqDist a b∈Finset.univ.image X
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,by simpa only [ia,jb] using (edges i j lt).symm⟩
      · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,by
          rw [symmetric a b]; simpa only [ia,jb] using (edges j i lt).symm⟩
    · intro hd
      obtain ⟨h,_,rfl⟩:=Finset.mem_image.mp hd
      obtain ⟨i,j,lt,id⟩:=obs h
      rw [←id,←edges i j lt]
      exact measured_squared (q i).property (q j).property
        (fun e=>lt.ne (q.injective (Subtype.ext e)))
  rw [←squared_card,eq,Finset.card_image_of_injective _ inj]
  simp

theorem from_word {s : Packet} {original : ℕ} (entry : (original,s)∈residual)
    (decode : Decodes s) (pal : s.base.palette=5 ∨ s.base.palette=6)
    (A B : Finset Plane) (sub : B⊆A) (large : 10<A.card) (few : (lengths A).card≤7)
    (q : Fin 10 ≃ B) (shape : @Measured 10 s.base.palette ⟨s.palette_pos.ne'⟩ B q s.base.word) :
    A.card≤14 ∧ 5≤(rareDistances A).card := by
  classical
  letI : NeZero s.base.palette := ⟨s.palette_pos.ne'⟩
  obtain ⟨X,inj,pos,edge,root,form⟩:=normalize_measured entry q shape
  let base:=X s.baseHue
  let ratio (i : Fin s.base.palette):=X i/base
  obtain ⟨b,inBank,β,L,Lpos,zero,lv,codes⟩:=decode _ ratio root form
  have v:=validated inBank
  letI : NeZero b.geometry.p := ⟨v.primeNonzero⟩
  have basePos : 0<base := pos s.baseHue
  let P (i : ℕ) : Plane:=if h : i<10 then (q ⟨i,h⟩).val else (q 0).val
  have hit (i : Fin 10) : P i.val=(q i).val := dif_pos i.isLt
  have metric_lt (i j : ℕ) (hi : i<10) (hj : j<10) (lt : i<j) :
      realMatrix β b.coverage b.carrier i j=(L/base)*sqDist (P i) (P j) := by
    let a : Fin 10:=⟨i,hi⟩
    let d : Fin 10:=⟨j,hj⟩
    let h:=colour (k:=s.base.palette) s.base.word a d
    change atRoot β (atom b.coverage (b.carrier.hue a.val d.val))=(L/base)*sqDist (P a.val) (P d.val)
    rw [codes a d lt,lv,hit,hit,edge a d lt]
    unfold ratio
    ring
  have metric (i : ℕ) (hi : i<10) (j : ℕ) (hj : j<10) :
      realMatrix β b.coverage b.carrier i j=(L/base)*sqDist (P i) (P j) := by
    have sites:= (shape_checked _ _ _ _ v.numericData).1
    have tc:=table_checked _ _ _ _ v.numericData i j (by omega) (by omega)
    rcases lt_trichotomy i j with lt|eq|gt
    · exact metric_lt i j hi hj lt
    · subst j
      have zt : (atom b.coverage 0).all (fun a=>a==0)=true := by
        have ok:=v.numericData
        unfold dataCheck at ok
        simp only [Bool.and_eq_true] at ok
        tauto
      change atRoot β (atom b.coverage (b.carrier.hue i i))=_
      rw [tc.2.2.mpr rfl,zeros β _ zt]
      simp [sqDist]
    · rw [symmetric (P i) (P j),←metric_lt j i hj hi gt]
      simp only [realMatrix,value,tc.2.1]
  have card : B.card=10 := by simpa using Fintype.card_congr q.symm
  have width := actual_width q (residual_observed (original,s) entry) X inj edge
  apply size_and_rarity b inBank β zero A B sub card large few (by simpa only [width] using pal) P (L/base)
    (div_pos Lpos basePos)
  · intro i hi
    rw [show P i=(q ⟨i,hi⟩).val from dif_pos hi]
    exact (q ⟨i,hi⟩).property
  · intro a ha
    let i:=q.symm ⟨a,ha⟩
    exact ⟨i.val,i.isLt,(hit i).trans (congrArg Subtype.val (q.apply_symm_apply ⟨a,ha⟩))⟩
  · exact metric

#print axioms actual_width
#print axioms from_word

end Erdos132.TenMeasuredCarriers
