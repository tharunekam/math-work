prelude
import RamseySwitchOddDegree

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_constant)

private theorem count_partition (n : Nat) (v : Nat → Bool) :
    count n v false+count n v true=(n:Int) := by
  have pw (x : Nat) : (if v x=false then (1:Int) else 0)+(if v x=true then 1 else 0)=1 := by cases v x <;> rfl
  have h:=congrArg (total n) (funext pw)
  rw [total_add,total_constant,Int.mul_one] at h
  exact h

/-- In odd order, the change of labeled degree parity recovers every side of
the switching partition relative to any fixed vertex. In even order, all
labeled degree changes have the same parity. -/
theorem degree_change_parity (n : Nat) (a : Nat → Nat → Bool) (f g : Nat → Bool)
    (i j : Nat) (hi : i<n) (hj : j<n) :
    ((degree n n a f true i-degree n n a g true i)%2 =
     (degree n n a f true j-degree n n a g true j)%2) ↔
    n%2=0 ∨ (f i ^^ g i)=(f j ^^ g j) := by
  let v (x : Nat):=f x ^^ g x
  obtain ⟨r,hr⟩:=opposite_parity n a f g i hi
  obtain ⟨s,hs⟩:=opposite_parity n a f g j hj
  change count n v (!(v i))=_+2*r at hr
  change count n v (!(v j))=_+2*s at hs
  have ir:=congrArg (fun z : Int => z%2) hr
  have jr:=congrArg (fun z : Int => z%2) hs
  simp only [Int.add_emod,Int.mul_emod_right,Int.add_zero,Int.emod_emod] at ir jr
  have sum:=count_partition n v
  change _ ↔ n%2=0 ∨ v i=v j
  cases pi : v i <;> cases pj : v j <;>
    rw [pi] at hr ir <;> rw [pj] at hs jr <;>
    simp only [Bool.not_false,Bool.not_true] at hr hs ir jr <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,or_false,or_true,eq_self,iff_true] <;> omega

/-- If every degree in each of two switched graphs of even order belongs to
the same consecutive pair {p,p+1}, the two labeled degree vectors agree at
every vertex or exchange the two values at every vertex. -/
theorem even_two_degree_window (n : Nat) (even : n%2=0) (p : Int)
    (a : Nat → Nat → Bool) (f g : Nat → Bool)
    (hf : ∀i, i<n → degree n n a f true i=p ∨ degree n n a f true i=p+1)
    (hg : ∀i, i<n → degree n n a g true i=p ∨ degree n n a g true i=p+1) :
    (∀i, i<n → degree n n a f true i=degree n n a g true i) ∨
    (∀i, i<n → degree n n a f true i+degree n n a g true i=2*p+1) := by
  by_cases emp : n=0
  · left
    intro i hi
    omega
  have h0 : 0<n := by omega
  have base:=hf 0 h0
  have base':=hg 0 h0
  by_cases eq : degree n n a f true 0=degree n n a g true 0
  · left
    intro i hi
    have e:=(degree_change_parity n a f g i 0 hi h0).mpr (.inl even)
    have fi:=hf i hi
    have gi:=hg i hi
    omega
  · right
    intro i hi
    have e:=(degree_change_parity n a f g i 0 hi h0).mpr (.inl even)
    have fi:=hf i hi
    have gi:=hg i hi
    omega

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.degree_change_parity
#print axioms Erdos77HadamardSwitch.even_two_degree_window
