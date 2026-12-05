prelude
import RamseyCoherenceFinite

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant total_single)
open Erdos77PuncturedEnergy (total_sub)
open Erdos77WelchCells (phase)

/-- Actual common red-neighbor count of a pair in an unswitched finite
coloring whose red relation has no loops. -/
def FinColoring.commonRed {n : Nat} (A : FinColoring n) (i j : Fin n) : Int :=
  total n (fun x => if hx : x<n then (if A.entry i ⟨x,hx⟩ && A.entry j ⟨x,hx⟩ then 1 else 0) else 0)

private theorem base_degree_sum {n : Nat} (A : FinColoring n) (i : Fin n) :
    A.degree (fun _ => false) false i+A.degree (fun _ => false) true i=(n:Int)-1 := by
  unfold FinColoring.degree
  rw [←total_add]
  have pt (x : Nat) (hx : x<n) :
      (if i.val≠x ∧ A.switched (fun _ => false) i ⟨x,hx⟩=false then (1:Int) else 0)+
      (if i.val≠x ∧ A.switched (fun _ => false) i ⟨x,hx⟩=true then (1:Int) else 0)=
      1-(if i.val=x then 1 else 0) := by
    by_cases e : i.val=x <;> cases A.switched (fun _ => false) i ⟨x,hx⟩ <;> simp [e]
  have q:=total_congr (n:=n) (f:=fun x =>
      (if hx : x<n then (if i.val≠x ∧ A.switched (fun _ => false) i ⟨x,hx⟩=false then (1:Int) else 0) else 0)+
      (if hx : x<n then (if i.val≠x ∧ A.switched (fun _ => false) i ⟨x,hx⟩=true then (1:Int) else 0) else 0))
      (fun x hx => by rw [dif_pos hx,dif_pos hx]; exact pt x hx)
  rw [total_sub,total_constant,Int.mul_one,total_single,if_pos i.isLt] at q
  exact q

theorem gram_from_common {n : Nat} (A : FinColoring n) (loops : ∀i, A.entry i i=false) (i j : Fin n) :
    A.gram i j=(n:Int)-2*A.degree (fun _ => false) true i-2*A.degree (fun _ => false) true j+4*A.commonRed i j := by
  let bit (b : Bool) : Int:=if b then 1 else 0
  let X (u : Fin n) (x : Nat) : Int:=if hx : x<n then bit (A.entry u ⟨x,hx⟩) else 0
  let Y (x : Nat) : Int:=if hx : x<n then bit (A.entry i ⟨x,hx⟩ && A.entry j ⟨x,hx⟩) else 0
  have deg (u : Fin n) : A.degree (fun _ => false) true u=total n (X u) := by
    apply total_congr; intro x hx
    by_cases e : u.val=x
    · have eq : u=⟨x,hx⟩:=Fin.eq_of_val_eq e
      simp [X,FinColoring.switched,hx,e,←eq,loops,bit]
    · simp [X,FinColoring.switched,hx,e,bit]
  have pt (b c : Bool) : phase b*phase c=1-2*bit b-2*bit c+4*bit (b && c) := by cases b <;> cases c <;> rfl
  have sum : A.gram i j=total n (fun x => 1-2*X i x-2*X j x+4*Y x) := by
    apply total_congr
    intro x hx
    simp only [X,Y,dif_pos hx]
    rw [A.symmetric ⟨x,hx⟩ i,A.symmetric ⟨x,hx⟩ j]
    exact pt _ _
  rw [sum,total_add,total_sub,total_sub,total_scale,total_scale,total_scale,total_constant,Int.mul_one,deg i,deg j]
  rfl

/-- The conference parameters force coherence at most three. A switch that
keeps discrepancy four flips at most eighteen vertices in either relative
class, or that class is larger than a sixth of the entire graph. -/
theorem conference_switch_gap {n q : Nat} (order : n=4*q+1) (A : FinColoring n)
    (loops : ∀i, A.entry i i=false) (regular : ∀i, A.degree (fun _ => false) true i=2*(q:Int))
    (common : ∀i j : Fin n, i≠j → A.commonRed i j=if A.entry i j then (q:Int)-1 else q)
    (g : Fin n → Bool) (balance : A.balanced g 4) (e : Bool) :
    exceptionCount (fun _ => false) g e≤18 ∨ (n:Int)<6*exceptionCount (fun _ => false) g e := by
  have on : (n:Int)=4*(q:Int)+1 := by omega
  have d0 : A.balanced (fun _ => false) 0 := by
    intro i
    have h:=base_degree_sum A i
    have d:=regular i
    dsimp only; omega
  have G (i j : Fin n) (ne : i≠j) : -3≤A.gram i j ∧ A.gram i j≤3 := by
    rw [gram_from_common A loops i j,regular,regular,common i j ne]
    cases A.entry i j <;> simp <;> omega
  have h:=finite_switch_gap (n:=n) (by omega) A (fun _ => false) g e 0 4 3
    (by decide) (by decide) (by decide) d0 balance G
  omega

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.gram_from_common
#print axioms Erdos77HadamardSwitch.conference_switch_gap
