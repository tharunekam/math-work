prelude
import RamseyCoherenceConference

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant)
open Erdos77PuncturedEnergy (total_sub)

private theorem edge_parity (p r q s d : Bool) :
    (if (q ^^ s)= !(p ^^ r) then (1:Int) else 0)=
      (if ((p ^^ q) ^^ d)=true then 1 else 0)-(if ((r ^^ s) ^^ d)=true then 1 else 0)+
      2*(if ((p ^^ q) ^^ d)=false ∧ ((r ^^ s) ^^ d)=true then 1 else 0) := by
  cases p <;> cases r <;> cases q <;> cases s <;> cases d <;> decide

/-- The number of vertices across the switch from i has the same parity as
the change in its red degree, with both loops and the switch diagonal excluded. -/
theorem opposite_parity (n : Nat) (a : Nat → Nat → Bool) (f g : Nat → Bool) (i : Nat) (hi : i<n) :
    ∃k : Int, count n (fun x => f x ^^ g x) (!(f i ^^ g i))=
      degree n n a f true i-degree n n a g true i+2*k := by
  let gain (x : Nat) : Int:=if i≠x ∧ color a f i x=false ∧ color a g i x=true then 1 else 0
  refine ⟨total n gain,?_⟩
  unfold count degree
  rw [←total_sub,←total_scale,←total_add]
  apply total_congr
  intro x hx
  by_cases eq : i=x
  · subst x
    simp [gain]
  · simpa [gain,color,hi,Nat.ne_of_lt hi,Nat.ne_of_lt hx,eq] using edge_parity (f i) (g i) (f x) (g x) (a i x)

/-- On an odd-order graph, a Seidel switch preserving every labeled red
degree is trivial. No coherence or regularity assumption is needed. -/
theorem odd_equal_degrees (n : Nat) (odd : n%2=1) (a : Nat → Nat → Bool) (f g : Nat → Bool)
    (eq : ∀i, i<n → degree n n a f true i=degree n n a g true i) :
    ∃b : Bool, ∀i, i<n → (f i ^^ g i)=b := by
  let v (i : Nat):=f i ^^ g i
  refine ⟨v 0,?_⟩
  intro i hi
  have zero : 0<n := by omega
  obtain ⟨r,hr⟩:=opposite_parity n a f g 0 zero
  obtain ⟨s,hs⟩:=opposite_parity n a f g i hi
  rw [eq 0 zero,Int.sub_self,Int.zero_add] at hr
  rw [eq i hi,Int.sub_self,Int.zero_add] at hs
  change count n v (!(v 0))=2*r at hr
  change count n v (!(v i))=2*s at hs
  have pw (x : Nat) : (if v x=false then (1:Int) else 0)+(if v x=true then 1 else 0)=1 := by cases v x <;> rfl
  have countEq:=congrArg (total n) (funext pw)
  rw [total_add,total_constant,Int.mul_one] at countEq
  change count n v false+count n v true=(n:Int) at countEq
  change v i=v 0
  cases q : v 0 <;> cases t : v i <;> first | rfl | (rw [q] at hr; rw [t] at hs; simp only [Bool.not_false,Bool.not_true] at hr hs; omega)

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.opposite_parity
#print axioms Erdos77HadamardSwitch.odd_equal_degrees
