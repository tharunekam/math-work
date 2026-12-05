prelude
import RamseyPinnedOpposites
import Init.Data.List.Lemmas

namespace Erdos77TwoPin

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77CliqueIndependence (meetSize)
open Erdos77CycleGap (bit)

def listSum {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | a::l => f a+listSum l f

private theorem list_congr {α : Type} (L : List α) (f g : α → Int) (eq : ∀a∈L,f a=g a) :
    listSum L f=listSum L g := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [listSum,listSum,eq a (List.Mem.head _),ih (fun v hv => eq v (List.mem_cons_of_mem _ hv))]

private theorem list_scale {α : Type} (L : List α) (k : Int) (f : α → Int) :
    listSum L (fun a => k*f a)=k*listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons a l ih => simp [listSum,ih,Int.mul_add]

private theorem list_right {α : Type} (L : List α) (k : Int) (f : α → Int) :
    listSum L (fun a => f a*k)=listSum L f*k := by
  simpa only [Int.mul_comm k] using list_scale L k f

private theorem list_sub {α : Type} (L : List α) (f g : α → Int) :
    listSum L (fun a => f a-g a)=listSum L f-listSum L g := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [listSum,ih]; omega

private theorem cube_list {α : Type} (n : Nat) (L : List α) (f : α → Cube n → Int) :
    total n (fun x => listSum L (fun a => f a x))=listSum L (fun a => total n (f a)) := by
  induction L with
  | nil => simp [listSum,sum_const]
  | cons a l ih => simp [listSum,sum_add,ih]

def pinnedFamily (n : Nat) (F : List Mask) (x : Cube n) :=
  listSum F (fun e => pinHit n e (boundary n e) x)

def active (n : Nat) (F : List Mask) := listSum F (fun e => bit (visible (boundary n e)))

def conflict (n : Nat) (s t : Mask) :=
  bit (crossPin (boundary n s) (boundary n t) && decide (0<meetSize n s t))

def conflicts (n : Nat) (F H : List Mask) := listSum F (fun e => listSum H (conflict n e))

private theorem survival (p q : State) (m : Nat) :
    bit (survives p q m)=bit (visible p)*bit (visible q)-bit (crossPin p q && decide (0<m)) := by
  cases p <;> cases q <;> by_cases zero:0<m <;> simp [survives,visible,crossPin,bit,zero]

private theorem pairs_exchange (n : Nat) (F H : List Mask) (f g : Mask → Cube n → Int) :
    total n (fun x => listSum F (fun e => f e x)*listSum H (fun a => g a x))=
      listSum F (fun e => listSum H (fun a => total n (fun x => f e x*g a x))) := by
  have expand (x : Cube n) : listSum F (fun e => f e x)*listSum H (fun a => g a x)=
      listSum F (fun e => listSum H (fun a => f e x*g a x)) := by
    rw [←list_right]
    exact list_congr F _ _ (fun e _ => (list_scale H (f e x) (fun a => g a x)).symm)
  rw [funext expand,cube_list]
  exact list_congr F _ _ (fun e _ => cube_list _ _ _)

/-- Exact two-pin joint clique-count sum on an actual graph. The first
product counts all pairs surviving the two individual pin constraints;
the subtraction removes precisely the mutually exclusive pairs. -/
theorem actual_two_pin_family (n r s : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,size (n+2) e=r ∧ Monochrome (n+2) G true e)
    (blue : ∀f∈H,size (n+2) f=s ∧ Monochrome (n+2) G false f) :
    (2:Int)^(r+s)*total n (fun x => pinnedFamily n F x*pinnedFamily n H x)=
      (active n F*active n H-conflicts n F H)*(4*(2:Int)^n) := by
  let Z:=(4:Int)*2^n
  let v (e : Mask):=bit (visible (boundary n e))
  let j (e f : Mask):=total n (fun x => pinHit n e (boundary n e) x*pinHit n f (boundary n f) x)
  have each (e : Mask) (he:e∈F) (f : Mask) (hf:f∈H) :
      (2:Int)^(r+s)*j e f=(v e*v f-conflict n e f)*Z := by
    obtain ⟨er,em⟩:=red e he
    obtain ⟨fs,fm⟩:=blue f hf
    have h:=actual_two_pin_count n G e f em fm
    rw [er,fs] at h
    have changeBit (b : Bool) : (if b then (4:Int) else 0)=bit b*4 := by cases b <;> decide
    rw [changeBit,Int.mul_assoc,survival] at h
    exact h
  unfold pinnedFamily
  rw [pairs_exchange]
  change (2:Int)^(r+s)*listSum F (fun e => listSum H (j e))=_
  rw [←list_scale]
  have row (e : Mask) (he:e∈F) :
      (2:Int)^(r+s)*listSum H (j e)=(v e*active n H-listSum H (conflict n e))*Z := by
    rw [←list_scale]
    have h:=list_congr H _ _ (each e he)
    rw [h,list_right,list_sub,list_scale]
    rfl
  rw [list_congr F _ _ row,list_right,list_sub,list_right]
  rfl

end Erdos77TwoPin

#print axioms Erdos77TwoPin.actual_two_pin_family
