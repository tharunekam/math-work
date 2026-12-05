prelude
import RamseySwitchCount
import BinaryAntipodalFour

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin mass total total_one)
open Erdos77BinarySwitch (sum_add)
open Erdos77BinaryScale (cap exponent size)

theorem degree_sum (n : Nat) (f : Cube n → Bool) (u : Cube n) (hu : u≠origin n) :
    mass n (Edge n f false u)+mass n (Edge n f true u)=(2:Int)^n-2 := by
  classical
  have pt (x : Cube n) : indicator (Edge n f false u x)+indicator (Edge n f true u x)=
      (1-(if x=origin n then 1 else 0))-(if x=u then 1 else 0) := by
    by_cases z : x=origin n
    · subst x
      simp [indicator,Edge,Ne.symm hu]
    by_cases eq : x=u
    · subst x
      simp [indicator,Edge,hu]
    cases col : shade n f u x <;> simp [indicator,Edge,hu,z,eq,Ne.symm eq,col]
  have h:=congrArg (total n) (funext pt)
  rw [sum_add,sum_diff,sum_diff,total_one,sum_single,sum_single] at h
  change mass n (Edge n f false u)+mass n (Edge n f true u)=(2:Int)^n-1-1 at h
  omega

theorem upper_first_cap (j : Nat) : cap (12*4^j-1) (12*4^j)≤2^(9*4^j-1)+2 := by
  have pos : 0<(4:Nat)^j := Nat.pow_pos (by decide)
  have eh:=Erdos77BinaryScale.exponent_bounds (12*4^j-1)
  have ex : exponent (12*4^j-1)≤9*4^j-1 := by omega
  have sz:=Nat.pow_le_pow_of_le (a:=2) (by decide) ex
  have grows (m : Nat) (hm : 3≤m) : 2*m+1≤2^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases big : 3≤m
      · have h:=ih big
        rw [Nat.pow_succ]
        omega
      · have h : m=2 := by omega
        subst m
        decide
  have g:=grows (9*4^j-1) (by omega)
  unfold cap
  rw [Nat.min_eq_left (show 12*4^j-1≤12*4^j by omega),
    Nat.max_eq_right (show 12*4^j-1≤12*4^j by omega)]
  change (if 12*4^j-1≤1 then 12*4^j-1 else max (12*4^j)
    (min (2^(exponent (12*4^j-1))+(if 3≤12*4^j-1 then 2 else 0)) (size _)))≤_
  rw [if_neg (show ¬12*4^j-1≤1 by omega),if_pos (show 3≤12*4^j-1 by omega)]
  omega

/-- At each large upper scale, every Seidel switch of the punctured Walsh
graph meeting the two genuine first-predecessor degree constraints has an
actual blue four-clique violating the fourth predecessor capacity. -/
theorem high_switch_breaks_cap (j : Nat) (hj : 1≤j) :
    let k:=12*4^j
    let m:=9*4^j-5
    ∀f : Cube (m+5) → Bool,
      (∀u, u≠origin (m+5) → ∀c, mass (m+5) (Edge (m+5) f c u)≤(cap (k-1) k:Int)-1) →
      ∃w : Cube m, w≠origin m ∧
      (∀a b c d, (a,b)≠(c,d) → Edge (m+5) f false (planePin m w a b) (planePin m w c d)) ∧
      (cap (k-4) k:Int)-1<mass (m+5) (commonBlue m f w) := by
  let a:=4^j
  let m:=9*a-5
  have AP : 4≤a := Nat.pow_le_pow_of_le (a:=4) (by decide) hj
  intro _ _ f deg
  have c1 : cap (12*a-1) (12*a)≤2^(9*a-1)+2 := upper_first_cap j
  have c4 : cap (12*a-4) (12*a)≤2^(9*a-4)+2 := Erdos77Antipodal.upper_fourth_cap j
  have p1 : 9*a-1=m+4 := by dsimp [m]; omega
  have p4 : 9*a-4=m+1 := by dsimp [m]; omega
  rw [p1] at c1
  rw [p4] at c4
  have e1 : (2:Int)^(m+5)=2*(2:Int)^(m+4) := by rw [Int.pow_succ]; omega
  have e4 : (2:Int)^(m+5)=16*(2:Int)^(m+1) := by simp only [Int.pow_succ]; omega
  have dcap : (cap (12*a-1) (12*a):Int)≤(2:Int)^(m+4)+2 := Int.ofNat_le.mpr c1
  have fcap : (cap (12*a-4) (12*a):Int)≤(2:Int)^(m+1)+2 := Int.ofNat_le.mpr c4
  have degrees (u : Cube (m+5)) (hu : u≠origin (m+5)) :
      let d:=mass (m+5) (Edge (m+5) f false u)-mass (m+5) (Edge (m+5) f true u)
      ((-4:Int)≤d ∧ d≤4) := by
    have h:=degree_sum (m+5) f u hu
    have l : mass (m+5) (Edge (m+5) f false u)≤(cap (12*a-1) (12*a):Int)-1:=deg u hu false
    have r : mass (m+5) (Edge (m+5) f true u)≤(cap (12*a-1) (12*a):Int)-1:=deg u hu true
    dsimp only
    omega
  have high : 10≤m+5 := by dsimp [m]; omega
  have natbound:=Nat.pow_le_pow_of_le (a:=2) (by decide) high
  have lb : (1024:Int)≤(2:Int)^(m+5) := Int.ofNat_le.mpr natbound
  obtain ⟨w,nw,cl,ex⟩:=switch_forces_internal_four m f 4 (by decide) degrees (by omega)
  refine ⟨w,nw,cl,?_⟩
  change (cap (12*a-4) (12*a):Int)-1<mass (m+5) (commonBlue m f w)
  omega

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.degree_sum
#print axioms Erdos77SwitchRigidity.upper_first_cap
#print axioms Erdos77SwitchRigidity.high_switch_breaks_cap
