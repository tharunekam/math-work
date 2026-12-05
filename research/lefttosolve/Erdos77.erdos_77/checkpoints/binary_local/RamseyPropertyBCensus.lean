prelude
import RamseySlicedDensity

namespace Erdos77PropertyB

open Erdos77Binary (Cube total total_one)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77ExtensionRows (Mask size)
open Erdos77Face (fixedCell fiber_population has_face)
open Erdos77Anchor (sum_at_le)
open Erdos77Harris (population)
open Erdos77CycleGap (bit)

/-- Number (with list multiplicity) of edges in the prescribed vertex
color class for the binary coloring x. -/
def hits (n : Nat) (c : Bool) (F : List Mask) (x : Cube n) : Int :=
  match F with
  | [] => 0
  | s::ss => bit (fixedCell n s c x)+hits n c ss x

def constantWord : (n : Nat) → Bool → Cube n
  | 0,_ => ()
  | n+1,c => (c,constantWord n c)

private theorem fixed_constant (n : Nat) (s : Mask) (c : Bool) :
    fixedCell n s c (constantWord n c)=true := by
  induction n with
  | zero => rfl
  | succ n ih => cases c <;> simp [fixedCell,constantWord,ih]

theorem hits_constant (n : Nat) (c : Bool) (F : List Mask) :
    hits n c F (constantWord n c)=(F.length:Int) := by
  induction F with
  | nil => rfl
  | cons s ss ih => simp [hits,fixed_constant,bit,ih]; omega

private theorem hits_nonneg (n : Nat) (c : Bool) (F : List Mask) (x : Cube n) : 0≤hits n c F x := by
  induction F with
  | nil => exact Int.le_refl _
  | cons s ss ih => simp only [hits]; cases fixedCell n s c x <;> simp only [bit] <;> omega

private theorem cell_count (n : Nat) (s : Mask) (c : Bool) :
    population n (fixedCell n s c)=(2:Int)^(n-size n s) := by
  obtain ⟨d,⟨face⟩,eq⟩:=has_face n s
  have h:=fiber_population c face (fun _ => true)
  have dim:n-size n s=d:=by omega
  rw [dim]
  have one : population d (fun _ => true)=(2:Int)^d := total_one d
  simpa only [Bool.and_true,one] using h

theorem hits_total (n k : Nat) (c : Bool) (F : List Mask) (uniform : ∀s∈F,size n s=k) :
    total n (hits n c F)=(F.length:Int)*(2:Int)^(n-k) := by
  induction F with
  | nil =>
    have zero:=sum_scale n 0 (fun _ => 1)
    simpa [hits] using zero
  | cons s ss ih =>
    have tail:=ih (fun t ht => uniform t (List.mem_cons_of_mem s ht))
    have card:=uniform s (List.Mem.head _)
    change total n (fun x => bit (fixedCell n s c x)+hits n c ss x)=_
    rw [sum_add,tail]
    change population n (fixedCell n s c)+_=_
    rw [cell_count,card]
    simp only [List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,Int.add_mul,Int.one_mul]
    omega

/-- Cover every binary vertex coloring of N=n+1 vertices with either
a complete red vertex-class edge from the r-uniform F or a complete
blue vertex-class edge from the s-uniform H. The constant words
contribute at least |F|+|H|-2 repeated coverings. -/
theorem propertyB_census (n r s : Nat) (F H : List Mask)
    (red : ∀e∈F,size (n+1) e=r) (blue : ∀e∈H,size (n+1) e=s)
    (cover : ∀x,1≤hits (n+1) true F x+hits (n+1) false H x) :
    (2:Int)^(n+1)+(F.length:Int)+(H.length:Int)-2≤
      (F.length:Int)*(2:Int)^(n+1-r)+(H.length:Int)*(2:Int)^(n+1-s) := by
  let N:=n+1
  let m (x : Cube N):=hits N true F x+hits N false H x
  let slack (x : Cube N):=m x-1
  have nonnegative (x : Cube N):0≤slack x:=by have h : 1≤m x:=cover x; unfold slack; omega
  have z:=sum_at_le n (fun y => slack (false,y)) (fun y => nonnegative _) (constantWord n false)
  have o:=sum_at_le n (fun y => slack (true,y)) (fun y => nonnegative _) (constantWord n true)
  have endpoints : slack (constantWord N false)+slack (constantWord N true)≤total N slack := Int.add_le_add z o
  have zl : (H.length:Int)-1≤slack (constantWord N false) := by
    unfold slack m; rw [hits_constant]; have h:=hits_nonneg N true F (constantWord N false); omega
  have ol : (F.length:Int)-1≤slack (constantWord N true) := by
    unfold slack m; rw [hits_constant]; have h:=hits_nonneg N false H (constantWord N true); omega
  have split : total N m=total N slack+(2:Int)^N := by
    simpa only [slack,Int.sub_add_cancel,total_one] using sum_add N slack (fun _ => 1)
  have count : total N m=(F.length:Int)*(2:Int)^(N-r)+(H.length:Int)*(2:Int)^(N-s) := by
    unfold m
    rw [sum_add,hits_total N r true F red,hits_total N s false H blue]
  change (2:Int)^N+(F.length:Int)+(H.length:Int)-2≤(F.length:Int)*2^(N-r)+(H.length:Int)*2^(N-s)
  rw [←count,split]
  omega

end Erdos77PropertyB

#print axioms Erdos77PropertyB.hits_constant
#print axioms Erdos77PropertyB.hits_total
#print axioms Erdos77PropertyB.propertyB_census
