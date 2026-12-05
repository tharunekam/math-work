prelude
import RamseyCoherenceGap

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_congr total_constant)
open Erdos77InducedBias (sum_mono)

private theorem counts_add (n : Nat) (f : Nat → Bool) :
    count n f false+count n f true=(n:Int) := by
  have pt (x : Nat) : (if f x=false then (1:Int) else 0)+(if f x=true then 1 else 0)=1 := by cases f x <;> rfl
  unfold count
  rw [←total_add,funext pt,total_constant,Int.mul_one]

private theorem identical (p q r s b c : Bool) (h : (p ^^ r)≠b) (g : (q ^^ s)≠b) :
    ((p ^^ q) ^^ c)=((r ^^ s) ^^ c) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases b <;> cases c <;> simp_all

/-- At unit pair coherence the distant alternative is impossible for the
minority switch class. Removing at most (B+C+2)^2/2 actual vertices
therefore makes the two induced graphs agree edge for edge. -/
theorem unit_agreement (n : Nat) (hn : 0<n) (a : Nat → Nat → Bool) (f g : Nat → Bool) (B C : Int)
    (B0 : 0≤B) (C0 : 0≤C) (df : Balanced n a f B) (dg : Balanced n a g C)
    (coh : ∀x, x<n → ∀y, y<n → x≠y → -1≤gram n a x y ∧ gram n a x y≤1) :
    ∃e : Bool, 2*count n (fun x => f x ^^ g x) e≤(B+C+2)*(B+C+2) ∧
      ∀i j, (f i ^^ g i)≠e → (f j ^^ g j)≠e → ∀c, (Edge n n a f c i j ↔ Edge n n a g c i j) := by
  let v (x : Nat):=f x ^^ g x
  have cap:=counts_add n v
  have small : ∃e : Bool, 2*count n v e≤(n:Int) := by
    by_cases h : 2*count n v false≤(n:Int)
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨e,h⟩:=small
  have b:=switch_distance_gap n hn a f g e B C 1 B0 C0 (by decide) df dg coh
  change 2*count n v e≤_ ∨ (n:Int)<2*((1:Int)*count n v e) at b
  rw [Int.one_mul] at b
  refine ⟨e,by change 2*count n v e≤_; omega,?_⟩
  intro i j hi hj c
  have eq : color a f i j=color a g i j := identical _ _ _ _ e _ hi hj
  unfold Edge; rw [eq]

/-- The integral gap improves the coefficient from one half to one quarter
when the order exceeds the fourth power of the degree threshold. -/
theorem large_unit_agreement (n : Nat) (hn : 0<n) (a : Nat → Nat → Bool) (f g : Nat → Bool) (B C : Int)
    (B0 : 0≤B) (C0 : 0≤C) (df : Balanced n a f B) (dg : Balanced n a g C)
    (coh : ∀x, x<n → ∀y, y<n → x≠y → -1≤gram n a x y ∧ gram n a x y≤1)
    (wide : ((B+C+2)*(B+C+2))*((B+C+2)*(B+C+2))<(n:Int)) :
    ∃e : Bool, 4*count n (fun x => f x ^^ g x) e≤(B+C+2)*(B+C+2) ∧
      ∀i j, (f i ^^ g i)≠e → (f j ^^ g j)≠e → ∀c, (Edge n n a f c i j ↔ Edge n n a g c i j) := by
  obtain ⟨e,half,induced⟩:=unit_agreement n hn a f g B C B0 C0 df dg coh
  let T:=(B+C+2)*(B+C+2)
  let t:=count n (fun x => f x ^^ g x) e
  change 2*t≤T at half
  change T*T<(n:Int) at wide
  have t0 : 0≤t := by
    have q:=sum_mono (n:=n) (fun x _ => show (0:Int)≤(if (f x ^^ g x)=e then 1 else 0) by split <;> decide)
    rw [total_constant,Int.mul_zero] at q
    exact q
  have h:=switch_distance_bound n a f g e B C 1 B0 C0 df dg coh
  change 4*(((n:Int)+1)*t-1*(t*t))≤(n:Int)*T at h
  rw [Int.add_mul,Int.one_mul,Int.one_mul] at h
  have s1:=Int.mul_le_mul_of_nonneg_right half (show 0≤2*t by omega)
  have s2:=Int.mul_le_mul_of_nonneg_left half (show 0≤T by omega)
  have sq : (2*t)*(2*t)=4*(t*t) := by rw [show 2*t=t+t by omega,Int.add_mul,Int.mul_add]; omega
  rw [sq] at s1
  refine ⟨e,?_,induced⟩
  change 4*t≤T
  apply Classical.byContradiction
  intro no
  have bad:=Int.mul_le_mul_of_nonneg_left (show T+1≤4*t by omega) (show (0:Int)≤n by omega)
  rw [Int.mul_add,Int.mul_one,←Int.mul_assoc (n:Int) 4 t,Int.mul_comm (n:Int) 4,Int.mul_assoc] at bad
  omega

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.unit_agreement
#print axioms Erdos77HadamardSwitch.large_unit_agreement
