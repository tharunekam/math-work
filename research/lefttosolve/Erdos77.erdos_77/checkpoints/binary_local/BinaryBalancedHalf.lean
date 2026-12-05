prelude
import BinaryInducedBias

namespace Erdos77BalancedHalf

open Erdos77Binary (Cube origin)
open Erdos77BinarySwitch (dim entry color quadratic phase)
open Erdos77CubeEnum (decode total_decode)
open Erdos77SwitchedMatrix (order matrix)
open Erdos77BinaryInduced (selected card degree offdiag_degrees)

/-- Select the two prefixes 01 and 10. This set omits the zero vertex. -/
def half (t : Nat) (u : Cube (dim (t+1))) : Bool := u.1 ^^ u.2.1

def weight (t : Nat) (u : Cube (dim (t+1))) : Int := if half t u then 1 else 0

def indices (t i : Nat) : Bool := half t (decode (dim (t+1)) i)

private theorem zero_sum (m : Nat) : Erdos77Binary.total m (fun _ => 0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Erdos77Binary.total,ih,Int.add_zero]

private theorem select_weight (t i : Nat) :
    selected (indices t) i=weight t (decode (dim (t+1)) i) := by
  by_cases e : i=0
  · subst i
    rw [Erdos77SwitchedMatrix.first_vertex]
    rfl
  · unfold selected indices weight
    cases half t (decode (dim (t+1)) i) <;> simp [e]

theorem half_card (t : Nat) : 2*card (t+1) (indices t)=(order (t+1):Int) := by
  unfold card
  rw [funext (select_weight t),show order (t+1)=2^(dim (t+1)) from rfl,total_decode (dim (t+1)) (weight t)]
  change 2*((Erdos77Binary.total (dim t) (fun _ => 0)+Erdos77Binary.total (dim t) (fun _ => 1))+
    (Erdos77Binary.total (dim t) (fun _ => 1)+Erdos77Binary.total (dim t) (fun _ => 0)))=(2:Int)^(dim t+2)
  rw [zero_sum,Erdos77Binary.total_one]
  simp only [Int.pow_succ]
  omega

private theorem row_opposite (t : Nat) (p q : Bool) (u x : Cube (dim t)) (hne : p≠q) :
    entry (t+1) (p,q,u) (false,true,x)+entry (t+1) (p,q,u) (true,false,x)=0 := by
  unfold entry color
  simp only [quadratic,dim,Erdos77Binary.dot]
  cases p <;> cases q <;> cases quadratic t u <;> cases quadratic t x <;>
    cases Erdos77Binary.dot (dim t) u x <;> simp_all [phase]

theorem half_row_zero (t : Nat) (u : Cube (dim (t+1))) (sel : half t u=true) :
    Erdos77Binary.total (dim (t+1)) (fun x => entry (t+1) u x*weight t x)=0 := by
  rcases u with ⟨p,q,u⟩
  have ne : p≠q := by cases p <;> cases q <;> simp_all [half]
  change (Erdos77Binary.total (dim t) (fun x => entry (t+1) (p,q,u) (false,false,x)*0)+
    Erdos77Binary.total (dim t) (fun x => entry (t+1) (p,q,u) (false,true,x)*1))+
    (Erdos77Binary.total (dim t) (fun x => entry (t+1) (p,q,u) (true,false,x)*1)+
    Erdos77Binary.total (dim t) (fun x => entry (t+1) (p,q,u) (true,true,x)*0))=0
  simp only [Int.mul_zero,Int.mul_one,zero_sum,Int.zero_add,Int.add_zero]
  rw [←Erdos77BinarySwitch.sum_add,funext (fun x => row_opposite t p q u x ne),zero_sum]

/-- The actual loopless induced graph has degree difference exactly plus or minus
one at every retained vertex, although it has half the ambient cube order. -/
theorem half_degree_balance (t i : Nat) (hi : i<order (t+1)) (sel : selected (indices t) i=1) :
    degree (t+1) (indices t) i false-degree (t+1) (indices t) i true=1 ∨
    degree (t+1) (indices t) i false-degree (t+1) (indices t) i true= -1 := by
  have inHalf : half t (decode (dim (t+1)) i)=true := by
    rw [select_weight] at sel
    cases h : half t (decode (dim (t+1)) i) <;> simp_all [weight]
  have full : Erdos77TripleEnergy.correlation (order (t+1)) (matrix (t+1)) (selected (indices t)) i=0 := by
    unfold Erdos77TripleEnergy.correlation matrix
    rw [funext (select_weight t)]
    have eq:=total_decode (dim (t+1)) (fun x => entry (t+1) (decode (dim (t+1)) i) x*weight t x)
    exact eq.trans (half_row_zero t _ inHalf)
  have split:=Erdos77InducedBias.row_split (a:=matrix (t+1)) (v:=selected (indices t)) hi
  rw [full,sel,Int.mul_one,offdiag_degrees (indices t) hi sel] at split
  have vals:=Erdos77BinarySwitch.entry_sign (t+1) (decode (dim (t+1)) i) (decode (dim (t+1)) i)
  change matrix (t+1) i i=1 ∨ matrix (t+1) i i= -1 at vals
  omega

end Erdos77BalancedHalf

#print axioms Erdos77BalancedHalf.half_card
#print axioms Erdos77BalancedHalf.half_row_zero
#print axioms Erdos77BalancedHalf.half_degree_balance
