prelude
import RamseySwitchGraph

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot total total_one total_mono vertices mass)
open Erdos77BinarySwitch (sum_add)

/-- Append a parity bit making the suffix have even self-dot product. -/
def evenTail (m : Nat) (w : Cube m) : Cube (m+1) := (dot m w w,w)

def planePin (m : Nat) (w : Cube m) (a b : Bool) : Cube (m+5) :=
  (a,a,b,b,evenTail m w)

theorem even_self (m : Nat) (w : Cube m) : dot (m+1) (evenTail m w) (evenTail m w)=false := by
  unfold evenTail; simp only [dot]; cases dot m w w <;> rfl

theorem pin_nonzero {m : Nat} {w : Cube m} (nw : w≠origin m) (a b : Bool) :
    planePin m w a b≠origin (m+5) :=
  fun h => nw (congrArg (fun z : Cube (m+5) => z.2.2.2.2.2) h)

private theorem pin_distinct {m : Nat} (w : Cube m) {a b c d : Bool} (ne : (a,b)≠(c,d)) :
    planePin m w a b≠planePin m w c d :=
  fun h => ne (congrArg (fun z : Cube (m+5) => (z.1,z.2.2.1)) h)

theorem pin_dot (m : Nat) (w : Cube m) (a b c d : Bool) :
    dot (m+5) (planePin m w a b) (planePin m w c d)=false := by
  unfold planePin
  change ((a && c) ^^ ((a && c) ^^ ((b && d) ^^ ((b && d) ^^ dot (m+1) (evenTail m w) (evenTail m w)))))=false
  rw [even_self]
  cases (a && c) <;> cases (b && d) <;> rfl

private theorem nonneg_total (n : Nat) (F : Cube n → Int) (h : ∀x,0≤F x) : 0≤total n F := by
  have hh:=total_mono n h
  rwa [sum_const,Int.mul_zero] at hh

private theorem diag_le (n : Nat) (F : Cube (n+2) → Int) (h : ∀x,0≤F x) :
    total n (fun x => F (false,false,x))+total n (fun x => F (true,true,x))≤total (n+2) F := by
  have p:=nonneg_total n (fun x => F (false,true,x)) (fun x => h _)
  have q:=nonneg_total n (fun x => F (true,false,x)) (fun x => h _)
  change _≤(total n (fun x => F (false,false,x))+total n (fun x => F (false,true,x)))+
    (total n (fun x => F (true,false,x))+total n (fun x => F (true,true,x)))
  omega

private theorem parity_le (m : Nat) (F : Cube (m+1) → Int) (h : ∀x,0≤F x) :
    total m (fun x => F (evenTail m x))≤total (m+1) F := by
  have pt (x : Cube m) : F (evenTail m x)≤F (false,x)+F (true,x) := by
    have a:=h (false,x)
    have b:=h (true,x)
    unfold evenTail
    cases dot m x x <;> omega
  have hh:=total_mono m pt
  rwa [sum_add] at hh

private theorem packing (m : Nat) (F : Cube (m+5) → Int) (h : ∀x,0≤F x) :
    let g (a b : Bool) := total m (fun w => F (planePin m w a b))
    (g false false+g false true)+(g true false+g true true)≤total (m+5) F := by
  let g (a b : Bool) := total m (fun w => F (planePin m w a b))
  let u (a b : Bool) := total (m+1) (fun t => F (a,a,b,b,t))
  let v (a : Bool) := total (m+3) (fun t => F (a,a,t))
  have e (a b : Bool) : g a b≤u a b := parity_le m (fun t => F (a,a,b,b,t)) (fun t => h _)
  have d (a : Bool) : u a false+u a true≤v a := diag_le (m+1) (fun t => F (a,a,t)) (fun t => h _)
  have z : v false+v true≤total (m+5) F := diag_le (m+3) F h
  exact Int.le_trans (Int.add_le_add (Int.le_trans (Int.add_le_add (e false false) (e false true)) (d false))
    (Int.le_trans (Int.add_le_add (e true false) (e true true)) (d true))) z

/-- Fewer exceptions than nonzero suffixes leave one entire four-point
affine plane untouched. The planes are counted on the actual cube. -/
theorem find_plane (m : Nat) (f : Cube (m+5) → Bool) (e : Bool)
    (small : count (m+5) f e < (2:Int)^m-1) :
    ∃w : Cube m, w≠origin m ∧ ∀a b, f (planePin m w a b)≠e := by
  classical
  let F (x : Cube (m+5)) : Int:=if f x=e then 1 else 0
  let g (a b : Bool) (w : Cube m):=F (planePin m w a b)
  have f0 (x : Cube (m+5)) : 0≤F x := by unfold F; split <;> decide
  apply Classical.byContradiction
  intro no
  have pt (w : Cube m) :
      indicator (w≠origin m)≤(g false false w+g false true w)+(g true false w+g true true w) := by
    have h00 : 0≤g false false w := f0 _
    have h01 : 0≤g false true w := f0 _
    have h10 : 0≤g true false w := f0 _
    have h11 : 0≤g true true w := f0 _
    by_cases wz : w=origin m
    · rw [indicator,if_neg (fun n => n wz)]
      omega
    · have hit : ∃a b, f (planePin m w a b)=e := by
        apply Classical.byContradiction
        intro nev
        exact no ⟨w,wz,fun a b eq => nev ⟨a,b,eq⟩⟩
      obtain ⟨a,b,eq⟩:=hit
      have one : g a b w=1 := if_pos eq
      rw [indicator,if_pos wz]
      cases a <;> cases b <;> omega
  have h:=total_mono m pt
  rw [sum_add,sum_add,sum_add] at h
  have eq : total m (fun w => indicator (w≠origin m))=(2:Int)^m-1 := vertices m
  rw [eq] at h
  have final:=packing m F f0
  change _≤count (m+5) f e at final
  exact (Int.not_lt.mpr (Int.le_trans h final)) small

/-- On a plane outside the exception set, all six internal edges really are
blue in the switched, punctured, loopless graph. -/
theorem matching_blue_clique {m : Nat} (f : Cube (m+5) → Bool) (e : Bool) (w : Cube m)
    (nw : w≠origin m) (clean : ∀a b, f (planePin m w a b)≠e) (a b c d : Bool) (ne : (a,b)≠(c,d)) :
    Edge (m+5) f false (planePin m w a b) (planePin m w c d) := by
  refine ⟨pin_nonzero nw a b,pin_nonzero nw c d,pin_distinct w ne,?_⟩
  unfold shade
  rw [pin_dot]
  have h:=clean a b
  have k:=clean c d
  have same (x y z : Bool) (hx : x≠z) (hy : y≠z) : x=y := by cases x <;> cases y <;> cases z <;> simp_all
  rw [same _ _ e h k]
  cases f (planePin m w c d) <;> rfl

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.even_self
#print axioms Erdos77SwitchRigidity.pin_dot
#print axioms Erdos77SwitchRigidity.find_plane
#print axioms Erdos77SwitchRigidity.matching_blue_clique
