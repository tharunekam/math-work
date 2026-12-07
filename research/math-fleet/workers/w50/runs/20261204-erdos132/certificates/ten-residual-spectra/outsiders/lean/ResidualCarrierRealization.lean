import ResidualCarrierIdentities
import Mathlib

namespace Erdos132.ResidualCarrierIdentities

open Erdos132.ResidualScreen (Triple Geometry)
open Erdos132.TenResidualExtensions (Carrier)

def atRoot {K : Type*} [CommRing K] (x : K) : Vec → K
  | [] => 0
  | a::s => (a:K) + x*atRoot x s

@[simp] theorem at_add {K : Type*} [CommRing K] (x : K) (a b : Vec) :
    atRoot x (add a b) = atRoot x a + atRoot x b := by
  induction a generalizing b with
  | nil => simp [add,atRoot]
  | cons k s ih =>
    cases b with
    | nil => simp [add,atRoot]
    | cons m t =>
      simp only [add,atRoot,Int.cast_add,ih]
      ring

@[simp] theorem at_scale {K : Type*} [CommRing K] (x : K) (u : Int) (a : Vec) :
    atRoot x (scale u a) = (u:K)*atRoot x a := by
  induction a with
  | nil => simp [scale,atRoot]
  | cons h t ih =>
    change (↑(u*h):K)+x*atRoot x (scale u t) = (u:K)*((h:K)+x*atRoot x t)
    rw [Int.cast_mul,ih]
    ring

@[simp] theorem at_sub {K : Type*} [CommRing K] (x : K) (a b : Vec) :
    atRoot x (sub a b) = atRoot x a - atRoot x b := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem at_mul {K : Type*} [CommRing K] (x : K) (a b : Vec) :
    atRoot x (mul a b) = atRoot x a * atRoot x b := by
  induction a with
  | nil => simp [mul,atRoot]
  | cons a t ih =>
    rw [mul,at_add,at_scale]
    simp only [atRoot,Int.cast_zero,zero_add,ih]
    ring

theorem zeros {K : Type*} [CommRing K] (x : K) (a : Vec)
    (h : a.all (fun u=>u==0)=true) : atRoot x a=0 := by
  induction a with
  | nil => rfl
  | cons u t ih =>
    have z : u=0 := by simpa using List.all_eq_true.mp h u (by simp)
    have ht : t.all (fun a=>a==0)=true := by
      apply List.all_eq_true.mpr
      intro a ha
      exact List.all_eq_true.mp h a (List.mem_cons_of_mem u ha)
    simp [atRoot,z,ih ht]

theorem has_root {K : Type*} [CommRing K] (x : K) (f g q : Vec)
    (root : atRoot x f=0) (checked : dividesWith f g q=true) : atRoot x g=0 := by
  have h := zeros x (sub g (mul f q)) checked
  simpa only [at_sub,at_mul,root,zero_mul,sub_zero] using h

theorem flat_area {K : Type*} [CommRing K] (x : K) (m : ExactModel) (c : Carrier) (g : Geometry)
    (proved : checked m c g=true) (root : atRoot x m.relation=0)
    {s : Triple} (hs : s∈g.flatTriangles) : atRoot x (frame m c s).area=0 := by
  have limits : m.flatWitness.map Prod.fst=g.flatTriangles := by
    unfold checked at proved
    simp only [Bool.and_eq_true,decide_eq_true_eq] at proved
    tauto
  rw [←limits] at hs
  obtain ⟨⟨s',q⟩,mem,eq⟩ := List.mem_map.mp hs
  change s'=s at eq
  subst s
  have flat : testFlat m c=true := by
    unfold checked at proved
    simp only [Bool.and_eq_true] at proved
    tauto
  exact has_root x m.relation (frame m c s').area q root (List.all_eq_true.mp flat _ mem)

theorem extra_equation {K : Type*} [CommRing K] (x : K) (m : ExactModel) (c : Carrier) (g : Geometry)
    (proved : checked m c g=true) (root : atRoot x m.relation=0)
    {i w : Nat} (hi : i<m.extra.size) (hw : w<c.sites) :
    atRoot x (residual m c (m.extra.getD i ((0,0,0),#[])).1 (10+i) w)=0 := by
  have h : (List.range m.extra.size).all (testExtra m c)=true := by
    unfold checked at proved
    simp only [Bool.and_eq_true] at proved
    tauto
  have e:=List.all_eq_true.mp h i (List.mem_range.mpr hi)
  let row:=m.extra.getD i ((0,0,0),#[])
  have xy : (List.range c.sites).all
      (fun w=>dividesWith m.relation (residual m c row.1 (10+i) w) (row.2.getD w []))=true := by
    exact (Bool.and_eq_true.mp e).2
  exact has_root x m.relation _ _ root (List.all_eq_true.mp xy w (List.mem_range.mpr hw))

#print axioms has_root
#print axioms flat_area
#print axioms extra_equation

end Erdos132.ResidualCarrierIdentities
