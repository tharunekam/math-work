prelude
import RamseyTwoPinBound
import RamseyTripleEnergy

namespace Erdos77TwoPin

open Erdos77ExtensionRows (Mask Table Monochrome size)
open Erdos77CliqueIndependence (meetSize opposite_intersection)
open Erdos77TripleEnergy (total total_add total_scale total_constant)
open Erdos77CycleGap (bit)

/-- Number of listed cliques containing both vertices (with multiplicity
if a family was presented as a list with repeated entries). -/
def codegree (F : List Mask) (u v : Nat) : Int :=
  listSum F (fun e => bit (e u)*bit (e v))

private theorem bits (x y : Bool) : bit (x && y)=bit x*bit y := by cases x <;> cases y <;> decide

private theorem meet_sum (n : Nat) (e f : Mask) :
    (meetSize n e f:Int)=total n (fun v => bit (e v)*bit (f v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x:e n <;> cases y:f n <;> simp [meetSize,total,x,y,bit] at ih ⊢ <;> omega

private theorem credit (p q : State) (m : Nat) (comp : m+pinOverlap p q≤1) :
    bit (crossPin p q && decide (0<m))=
      (bit (hasTop p)*bit (hasBottom q)+bit (hasBottom p)*bit (hasTop q))*(m:Int) := by
  have small : m=0 ∨ m=1 := by omega
  rcases small with zero|one
  · subst m; cases p <;> cases q <;> decide
  · subst m; cases p <;> cases q <;> first | decide | exact False.elim ((by decide : ¬_) comp)

private theorem extremes (n : Nat) (e : Mask) :
    hasTop (boundary n e)=e n ∧ hasBottom (boundary n e)=e (n+1) := by
  cases h:e n <;> cases h':e (n+1) <;> simp [boundary,stateOf,hasTop,hasBottom,h,h']

private theorem factor (a b c d x y : Int) :
    (a*d+b*c)*(x*y)=(a*x)*(d*y)+(b*x)*(c*y) := by
  rw [Int.add_mul]
  simp only [Int.mul_assoc,Int.mul_left_comm]

theorem conflict_per_vertex (n : Nat) (G : Table) (e f : Mask)
    (red : Monochrome (n+2) G true e) (blue : Monochrome (n+2) G false f) :
    conflict n e f=total n (fun v =>
      (bit (e n)*bit (e v))*(bit (f (n+1))*bit (f v))+
      (bit (e (n+1))*bit (e v))*(bit (f n)*bit (f v))) := by
  have comp:=opposite_intersection (n+2) G e f red blue
  rw [boundary_meet] at comp
  rw [conflict,credit _ _ _ comp,(extremes n e).1,(extremes n e).2,
    (extremes n f).1,(extremes n f).2,meet_sum,←total_scale]
  exact congrArg (total n) (funext (fun v => factor _ _ _ _ _ _))

private theorem add_list {α : Type} (L : List α) (f g : α → Int) :
    listSum L (fun a => f a+g a)=listSum L f+listSum L g := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [listSum,ih]; omega

private theorem scale_list {α : Type} (L : List α) (k : Int) (f : α → Int) :
    listSum L (fun a => k*f a)=k*listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons a l ih => simp [listSum,ih,Int.mul_add]

private theorem lists_equal {α : Type} (L : List α) (f g : α → Int) (eq : ∀a∈L,f a=g a) :
    listSum L f=listSum L g := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [listSum,listSum,eq a (List.Mem.head _),ih (fun v hv => eq v (List.mem_cons_of_mem _ hv))]

private theorem vertex_exchange {α : Type} (L : List α) (n : Nat) (f : α → Nat → Int) :
    listSum L (fun a => total n (f a))=total n (fun v => listSum L (fun a => f a v)) := by
  induction L with
  | nil => simp [listSum,total_constant]
  | cons a l ih => simp only [listSum,ih,total_add]

private theorem list_pair (F H : List Mask) (p q : Mask → Int) :
    listSum F (fun e => listSum H (fun f => p e*q f))=listSum F p*listSum H q := by
  simp only [scale_list]
  rw [Int.mul_comm (listSum F p),←scale_list]
  exact congrArg (listSum F) (funext (fun e => Int.mul_comm _ _))

/-- The incompatible pairs of actual opposite-color clique witnesses
are exactly the mixed codegree contributions over the unpinned vertices. -/
theorem conflicts_eq_codegrees (n : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,Monochrome (n+2) G true e) (blue : ∀f∈H,Monochrome (n+2) G false f) :
    conflicts n F H=total n (fun v =>
      codegree F n v*codegree H (n+1) v+codegree F (n+1) v*codegree H n v) := by
  let s (e f : Mask) (v : Nat) := (bit (e n)*bit (e v))*(bit (f (n+1))*bit (f v))+
    (bit (e (n+1))*bit (e v))*(bit (f n)*bit (f v))
  have row (e : Mask) (he:e∈F) : listSum H (conflict n e)=total n (fun v => listSum H (fun f => s e f v)) := by
    rw [←vertex_exchange]
    exact lists_equal H _ _ (fun f hf => conflict_per_vertex n G e f (red e he) (blue f hf))
  unfold conflicts
  rw [lists_equal F _ _ row,vertex_exchange]
  apply congrArg (total n)
  funext v
  simp only [s,add_list,list_pair,codegree]

theorem active_eq_length_sub_codegree (n : Nat) (F : List Mask) :
    active n F=(F.length:Int)-codegree F n (n+1) := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    change bit (visible (boundary n e))+active n es=
      ((es.length+1:Nat):Int)-(bit (e n)*bit (e (n+1))+codegree es n (n+1))
    rw [ih]
    cases a:e n <;> cases b:e (n+1) <;> simp [boundary,stateOf,visible,a,b,bit] <;> omega

/-- Completely local necessary inequality for two pinned vertex
colors. Its data are just the two family sizes and their pair codegrees. -/
theorem actual_codegree_surplus (n k l : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,size (n+2) e=k+1 ∧ Monochrome (n+2) G true e)
    (blue : ∀f∈H,size (n+2) f=l+1 ∧ Monochrome (n+2) G false f)
    (cx : ∀x,1≤pinnedFamily n F x) (cy : ∀x,1≤pinnedFamily n H x) :
    total n (fun v => codegree F n v*codegree H (n+1) v+codegree F (n+1) v*codegree H n v)≤
      ((F.length:Int)-codegree F n (n+1)-(2:Int)^k)*
      ((H.length:Int)-codegree H n (n+1)-(2:Int)^l) := by
  have bound:=actual_two_pin_surplus n k l G F H red blue cx cy
  rw [conflicts_eq_codegrees n G F H (fun e he => (red e he).2) (fun f hf => (blue f hf).2),
    active_eq_length_sub_codegree,active_eq_length_sub_codegree] at bound
  exact bound

end Erdos77TwoPin

#print axioms Erdos77TwoPin.conflict_per_vertex
#print axioms Erdos77TwoPin.conflicts_eq_codegrees
#print axioms Erdos77TwoPin.active_eq_length_sub_codegree
#print axioms Erdos77TwoPin.actual_codegree_surplus
