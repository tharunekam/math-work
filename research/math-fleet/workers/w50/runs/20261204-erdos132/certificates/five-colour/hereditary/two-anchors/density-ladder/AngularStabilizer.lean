import AngularCosetStructure
import CircleDensityLadder

namespace Erdos132.AngularStabilizer
open Finset
open scoped Classical Pointwise

noncomputable def carrier (H : Subgroup ℂˣ) [Fintype H] : Finset ℂˣ :=
  (univ : Finset H).map ⟨Subtype.val,Subtype.val_injective⟩

@[simp] theorem mem_carrier (H : Subgroup ℂˣ) [Fintype H] {u : ℂˣ} :
    u∈carrier H ↔ u∈H := by
  constructor
  · intro hu
    obtain ⟨a,_,rfl⟩:=mem_map.mp hu
    exact a.property
  · intro hu
    exact mem_map.mpr ⟨⟨u,hu⟩,mem_univ _,rfl⟩

/-- Filling every occupied orbit of a finite rotation group. -/
noncomputable def fill (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ) : Finset ℂˣ :=
  carrier H*X

theorem mem_fill (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ) (u : ℂˣ) :
    u∈fill H X ↔ u^(Fintype.card H)∈X.image (fun v=>v^(Fintype.card H)) := by
  classical
  let m:=Fintype.card H
  constructor
  · intro hu
    obtain ⟨a,ha,v,hv,rfl⟩:=mem_mul.mp hu
    exact mem_image.mpr ⟨v,hv,by rw [mul_pow,(AngularCosetStructure.membership H _).mp
      ((mem_carrier H).mp ha),one_mul]⟩
  · intro hu
    obtain ⟨v,hv,eq⟩:=mem_image.mp hu
    have inside : u/v∈H := (AngularCosetStructure.membership H _).mpr (by rw [div_pow,eq,div_self])
    exact mem_mul.mpr ⟨u/v,(mem_carrier H).mpr inside,v,hv,div_mul_cancel _ _⟩

theorem sub_fill (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ) : X⊆fill H X := by
  intro x hx
  exact (mem_fill H X x).mpr (mem_image_of_mem _ hx)

theorem fill_card (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ) :
    (fill H X).card=(X.image (fun u=>u^(Fintype.card H))).card*Fintype.card H := by
  classical
  let m:=Fintype.card H
  let T:=X.image (fun u=>u^m)
  let Y:=fill H X
  have fiber (d : ℂˣ) (hd : d∈T) : (Y.filter (fun u=>u^m=d)).card=m := by
    obtain ⟨v,hv,vd⟩:=mem_image.mp hd
    let f : H ↪ ℂˣ:=⟨fun a=>(a:ℂˣ)*v,fun _ _ eq=>Subtype.ext (mul_right_cancel eq)⟩
    have same : (univ : Finset H).map f=Y.filter (fun u=>u^m=d) := by
      ext u
      constructor
      · intro h
        obtain ⟨a,_,rfl⟩:=mem_map.mp h
        have p : ((a:ℂˣ)*v)^m=d := by
          rw [mul_pow,(AngularCosetStructure.membership H _).mp a.property,one_mul,vd]
        exact mem_filter.mpr ⟨(mem_fill H X _).mpr (by rw [p];exact hd),p⟩
      · intro h
        obtain ⟨_,p⟩:=mem_filter.mp h
        have inside : u/v∈H := (AngularCosetStructure.membership H _).mpr (by rw [div_pow,p,vd,div_self])
        exact mem_map.mpr ⟨⟨u/v,inside⟩,mem_univ _,div_mul_cancel _ _⟩
    rw [←same,card_map,card_univ]
  have tally : Y.card=∑d∈T,(Y.filter (fun u=>u^m=d)).card :=
    card_eq_sum_card_fiberwise (fun u hu=>(mem_fill H X u).mp hu)
  have same : (∑d∈T,(Y.filter (fun u=>u^m=d)).card)=∑_d∈T,m := sum_congr rfl fiber
  rw [same,sum_const,nsmul_eq_mul] at tally
  exact tally

theorem fill_div (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ) :
    fill H X/fill H X=fill H (X/X) := by
  classical
  ext u
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_div.mp h
    obtain ⟨p,hp,x,hx,rfl⟩:=mem_mul.mp ha
    obtain ⟨q,hq,y,hy,rfl⟩:=mem_mul.mp hb
    have pq : p/q∈H := H.div_mem ((mem_carrier H).mp hp) ((mem_carrier H).mp hq)
    exact mem_mul.mpr ⟨p/q,(mem_carrier H).mpr pq,x/y,mem_div.mpr ⟨x,hx,y,hy,rfl⟩,div_mul_div_comm _ _ _ _⟩
  · intro h
    obtain ⟨p,hp,v,hv,rfl⟩:=mem_mul.mp h
    obtain ⟨x,hx,y,hy,rfl⟩:=mem_div.mp hv
    exact mem_div.mpr ⟨p*x,mem_mul.mpr ⟨p,hp,x,hx,rfl⟩,y,sub_fill H X hy,mul_div_assoc _ _ _⟩

/-- A stabilizer giving the sharp Kneser inequality determines all numerical
parameters of the angular structure. -/
theorem critical (H : Subgroup ℂˣ) [Fintype H] (X : Finset ℂˣ)
    (stable : fill H (X/X)=X/X) (kneser : 2*(fill H X).card≤(X/X).card+Fintype.card H)
    (small : (X/X).card<2*X.card) :
    let m:=Fintype.card H
    let a:=(X.image (fun x=>x^m)).card
    let b:=((X/X).image (fun x=>x^m)).card
    b+1=2*a ∧ (X/X).card=b*m ∧ (fill H X).card=a*m ∧ fill H X/fill H X=X/X := by
  dsimp only
  have period:=(fill_card H (X/X))
  rw [stable] at period
  have room:=card_le_card (sub_fill H X)
  rw [fill_card] at room kneser
  exact ⟨CircleDensityLadder.critical Fintype.card_pos period room kneser small,period,
    fill_card H X,(fill_div H X).trans stable⟩

end Erdos132.AngularStabilizer
#print axioms Erdos132.AngularStabilizer.fill_card
#print axioms Erdos132.AngularStabilizer.fill_div
#print axioms Erdos132.AngularStabilizer.critical
