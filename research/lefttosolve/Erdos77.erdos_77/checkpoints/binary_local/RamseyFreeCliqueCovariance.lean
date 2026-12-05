prelude
import RamseyActualConditional

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total)
open Erdos77ExtensionRows (Table Mask Monochrome)
open Erdos77CliqueIndependence (monoFamily monoHit)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)

def invert : (n : Nat) → Cube n → Cube n
  | 0,_ => ()
  | n+1,(b,x) => (!b,invert n x)

private theorem total_invert (n : Nat) (f : Cube n → Int) :
    total n (fun x => f (invert n x))=total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => f (true,invert n x))+total n (fun x => f (false,invert n x))=_
    rw [ih (fun x => f (true,x)),ih (fun x => f (false,x))]
    exact Int.add_comm _ _

theorem difference_invert (n : Nat) (f : Cube n → Int) (i : Nat) :
    childDifference n (fun x => f (invert n x)) i= -childDifference n f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases top:i=n
    · subst i
      simp only [childDifference,if_true,invert,Bool.not_true,Bool.not_false]
      rw [total_invert n (fun x => f (false,x)),total_invert n (fun x => f (true,x))]; omega
    · simp only [childDifference,if_neg top,invert,Bool.not_true,Bool.not_false]
      rw [ih (fun x => f (true,x)),ih (fun x => f (false,x))]; omega

private theorem cell_invert (n : Nat) (s : Mask) (c : Bool) (x : Cube n) :
    fixedCell n s c (invert n x)=fixedCell n s (!c) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩:=x
    cases b <;> cases c <;> simp only [fixedCell,invert,ih] <;> rfl

private theorem family_invert (n : Nat) (F : List Mask) (x : Cube n) :
    monoFamily n F (invert n x)=monoFamily n F x := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    simp only [monoFamily,monoHit,cell_invert,Bool.not_true,Bool.not_false,ih]
    omega

/-- None of the pinned vertices belongs to any member of the family. -/
def Unpinned (n : Nat) (pin : Mask) (F : List Mask) :=
  ∀e∈F,∀i,i<n → e i=true → pin i=false

private theorem cell_free (n : Nat) (s pin value : Mask) (c : Bool) (x : Cube n)
    (free : ∀i,i<n → s i=true → pin i=false) :
    fixedCell n s c (recode n (pinRule pin value) x)=fixedCell n s c x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩:=x
    have tail:=ih x (fun i hi => free i (by omega))
    cases on:s n with
    | false => simp [recode,fixedCell,on,tail]
    | true => simp [recode,fixedCell,on,pinRule,free n (by omega) on,tail]

theorem unpinned_family_score (n : Nat) (pin value : Mask) (F : List Mask) (x : Cube n)
    (free : Unpinned n pin F) :
    monoFamily n F (recode n (pinRule pin value) x)=monoFamily n F x := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    have a:=free e (List.Mem.head _)
    have tail:=ih (fun t ht => free t (List.mem_cons_of_mem _ ht))
    simp only [monoFamily,monoHit,cell_free n e pin value _ _ a,tail]

theorem unpinned_family_difference (n : Nat) (pin value : Mask) (F : List Mask) (i : Nat)
    (free : Unpinned n pin F) :
    childDifference n (fun x => monoFamily n F (recode n (pinRule pin value) x)) i=0 := by
  have eq:(fun x => monoFamily n F (recode n (pinRule pin value) x))=monoFamily n F :=
    funext (fun x => unpinned_family_score n pin value F x free)
  rw [eq]
  have neg:=difference_invert n (monoFamily n F) i
  rw [funext (family_invert n F)] at neg
  omega

private theorem vertices_zero (n : Nat) (f : Nat → Int) (z : ∀i,f i=0) :
    overVertices n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [overVertices,ih,z,Int.add_zero]

/-- A family of graph cliques disjoint from all pins has zero covariance
with the entire opposite clique family, even when the latter meets many pins. -/
theorem unpinned_clique_covariance (n : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,Monochrome n G true e) (blue : ∀e∈H,Monochrome n G false e)
    (pin value : Mask) (free : Unpinned n pin F ∨ Unpinned n pin H) :
    let Z:=recode n (pinRule pin value)
    let X:=fun x => monoFamily n F (Z x)
    let Y:=fun x => monoFamily n H (Z x)
    (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y := by
  have h:=clique_child_covariance n G F H red blue pin value
  dsimp only at h ⊢
  rw [vertices_zero,Int.add_zero] at h
  · exact h
  · intro i
    rcases free with f|g
    · simp [unpinned_family_difference n pin value F i f]
    · simp [unpinned_family_difference n pin value H i g]

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.difference_invert
#print axioms Erdos77LocalWalsh.unpinned_family_score
#print axioms Erdos77LocalWalsh.unpinned_family_difference
#print axioms Erdos77LocalWalsh.unpinned_clique_covariance
