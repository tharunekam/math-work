prelude
import RamseySwitchPlane
import BinaryTriplePatterns

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot total mass total_mono)
open Erdos77BinarySwitch (sum_add)

private def twin (n : Nat) (P : Cube n → Prop) (x : Cube (n+2)) : Prop := x.1=x.2.1 ∧ P x.2.2

private def raw (m : Nat) (w : Cube m) : Cube (m+5) → Prop :=
  twin (m+3) (twin (m+1) (fun t => false=dot (m+1) (evenTail m w) t))

def commonBlue (m : Nat) (f : Cube (m+5) → Bool) (w : Cube m) (x : Cube (m+5)) : Prop :=
  Edge (m+5) f false (planePin m w false false) x ∧ Edge (m+5) f false (planePin m w false true) x ∧
  Edge (m+5) f false (planePin m w true false) x ∧ Edge (m+5) f false (planePin m w true true) x

private theorem empty_mass (n : Nat) : mass n (fun _ => False)=0 := by
  change total n (fun _ => @ite Int False (Classical.propDecidable _) 1 0)=0
  simp only [if_false,sum_const,Int.mul_zero]

private theorem twin_mass (n : Nat) (P : Cube n → Prop) : mass (n+2) (twin n P)=2*mass n P := by
  change (mass n (fun x => false=false ∧ P x)+mass n (fun x => false=true ∧ P x))+
    (mass n (fun x => true=false ∧ P x)+mass n (fun x => true=true ∧ P x))=_
  simp only [true_and,Bool.false_eq_true,Bool.true_eq_false,false_and,empty_mass]
  change (mass n P+0)+(0+mass n P)=2*mass n P
  omega

private theorem raw_count (m : Nat) (w : Cube m) (nw : w≠origin m) :
    8*mass (m+5) (raw m w)=(2:Int)^(m+5) := by
  have ne : evenTail m w≠origin (m+1) := fun h => nw (congrArg Prod.snd h)
  have fiber:=Erdos77Binary.single_fiber (m+1) (evenTail m w) ne false
  have pt (x : Cube (m+1)) : indicator (false=dot (m+1) (evenTail m w) x)=
      Erdos77Binary.ind false (dot (m+1) (evenTail m w) x) := by
    cases dot (m+1) (evenTail m w) x <;> simp [indicator,Erdos77Binary.ind]
  have massFiber : 2*mass (m+1) (fun x => false=dot (m+1) (evenTail m w) x)=(2:Int)^(m+1) := by
    change 2*total (m+1) (fun x => indicator (false=dot (m+1) (evenTail m w) x))=_
    rw [funext pt]; exact fiber
  unfold raw
  rw [twin_mass,twin_mass]
  have ex : (2:Int)^(m+5)=(2:Int)^(m+1)*16 := by simp only [Int.pow_succ]; omega
  rw [ex]
  omega

private theorem raw_dot {m : Nat} {w : Cube m} {x : Cube (m+5)} (h : raw m w x) (a b : Bool) :
    dot (m+5) (planePin m w a b) x=false := by
  rcases x with ⟨p,q,r,s,t⟩
  change p=q ∧ r=s ∧ false=dot (m+1) (evenTail m w) t at h
  rcases h with ⟨pq,rs,ht⟩
  subst q
  subst s
  change ((a && p) ^^ ((a && p) ^^ ((b && r) ^^ ((b && r) ^^ dot (m+1) (evenTail m w) t))))=false
  rw [←ht]
  cases (a && p) <;> cases (b && r) <;> rfl

private theorem restrict_mass (n : Nat) (P Q : Cube n → Prop) :
    mass n P≤mass n (fun x => P x ∧ ¬Q x)+mass n Q := by
  have pt (x : Cube n) : indicator (P x)≤indicator (P x ∧ ¬Q x)+indicator (Q x) := by
    by_cases a : P x <;> by_cases b : Q x <;> simp [indicator,a,b]
  have h:=total_mono n pt
  rw [sum_add] at h
  exact h

private theorem same_of_avoid {a b c : Bool} (h : a≠c) (g : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Every majority plane has at least q/8 minus the exceptions, the origin,
and its four vertices as genuine common blue neighbors after switching. -/
theorem blue_lower {m : Nat} (f : Cube (m+5) → Bool) (e : Bool) (w : Cube m) (nw : w≠origin m)
    (clean : ∀a b, f (planePin m w a b)≠e) :
    (2:Int)^(m+5)≤8*(mass (m+5) (commonBlue m f w)+count (m+5) f e+5) := by
  classical
  let n:=m+5
  let P (x : Cube n) := raw m w x ∧ x≠origin n
  let Q (x : Cube n) := P x ∧ f x≠e
  have first:=restrict_mass n (raw m w) (fun x => x=origin n)
  have one : mass n (fun x => x=origin n)=1 := sum_single n (origin n) 1
  rw [one] at first
  change mass n (raw m w)≤mass n P+1 at first
  have second:=restrict_mass n P (fun x => f x=e)
  have bit_eq (x : Cube n) : indicator (f x=e)=(if f x=e then 1 else 0) := by
    by_cases h : f x=e <;> simp [indicator,h]
  have count_eq : mass n (fun x => f x=e)=count n f e := by
    change total n (fun x => indicator (f x=e))=_
    rw [funext bit_eq]; rfl
  rw [count_eq] at second
  change mass n P≤mass n Q+count n f e at second
  have inc (x : Cube n) (hx : Q x) (a b : Bool) (ne : x≠planePin m w a b) :
      Edge (m+5) f false (planePin m w a b) x := by
    refine ⟨pin_nonzero nw a b,hx.1.2,Ne.symm ne,?_⟩
    unfold shade
    rw [same_of_avoid (clean a b) hx.2,raw_dot hx.1.1 a b]
    cases f x <;> rfl
  have cut:=Erdos77Binary.mass_puncture_four n Q (commonBlue m f w)
    (planePin m w false false) (planePin m w false true) (planePin m w true false) (planePin m w true true)
    (fun x h p q r s => ⟨inc x h false false p,inc x h false true q,inc x h true false r,inc x h true true s⟩)
  have en:=raw_count m w nw
  change 8*mass n (raw m w)=(2:Int)^(m+5) at en
  change (2:Int)^(m+5)≤8*(mass n (commonBlue m f w)+count n f e+5)
  omega

/-- Every arbitrary switch preserving bounded degrees has a real blue K4
whose genuine common blue neighborhood exceeds q/16+1 at every large order. -/
theorem switch_forces_internal_four (m : Nat) (f : Cube (m+5) → Bool) (B : Int) (B0 : 0≤B)
    (degrees : ∀u, u≠origin (m+5) →
      let d:=mass (m+5) (Edge (m+5) f false u)-mass (m+5) (Edge (m+5) f true u)
      (-B≤d ∧ d≤B))
    (large : 16*((B+2)*(B+2))+96<(2:Int)^(m+5)) :
    ∃w : Cube m, w≠origin m ∧
      (∀a b c d, (a,b)≠(c,d) → Edge (m+5) f false (planePin m w a b) (planePin m w c d)) ∧
      (2:Int)^(m+5)+16<16*mass (m+5) (commonBlue m f w) := by
  obtain ⟨e,small⟩:=actual_switch_sparse (m+5) f B B0 degrees
  have ex : (2:Int)^(m+5)=32*(2:Int)^m := by simp only [Int.pow_succ]; omega
  have cut : count (m+5) f e<(2:Int)^m-1 := by omega
  obtain ⟨w,nw,clean⟩:=find_plane m f e cut
  have sq0:=Int.mul_nonneg (show 0≤B+2 by omega) (show 0≤B+2 by omega)
  have h:=blue_lower f e w nw clean
  exact ⟨w,nw,matching_blue_clique f e w nw clean,by omega⟩

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.blue_lower
#print axioms Erdos77SwitchRigidity.switch_forces_internal_four
