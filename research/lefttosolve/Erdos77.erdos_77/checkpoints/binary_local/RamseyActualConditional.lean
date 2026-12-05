prelude
import RamseyConditionalTest
import RamseyCliqueFamily

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total)
open Erdos77ExtensionRows (Table Mask Monochrome)
open Erdos77CliqueIndependence (monoHit monoFamily)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)

private theorem local_const (n : Nat) (s : Mask) (v : Int) : Local n s (fun _ => v) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,ih,fun _ => rfl⟩

private theorem local_add (n : Nat) (s : Mask) (f g : Cube n → Int)
    (lf : Local n s f) (lg : Local n s g) : Local n s (fun x => f x+g x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih _ _ lf.1 lg.1,ih _ _ lf.2.1 lg.2.1,?_⟩
    intro off
    funext x
    change f (false,x)+g (false,x)=f (true,x)+g (true,x)
    exact calc
      _ = f (true,x)+g (false,x) := congrArg (fun v => v+g (false,x)) (congrFun (lf.2.2 off) x)
      _ = _ := congrArg (fun v => f (true,x)+v) (congrFun (lg.2.2 off) x)

private theorem local_cell (n : Nat) (s : Mask) (c : Bool) :
    Local n s (fun x => bit (fixedCell n s c x)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have zero:=local_const n s 0
    cases on:s n <;> cases c
    all_goals simp only [Local,fixedCell,on,Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,
      Bool.false_beq,Bool.true_beq,Bool.true_and,Bool.false_and]
    all_goals first
    | exact ⟨ih,ih,by trivial⟩
    | exact ⟨ih,zero,fun bad => by cases bad⟩
    | exact ⟨zero,ih,fun bad => by cases bad⟩

theorem local_clique_count (n : Nat) (e : Mask) : Local n e (monoHit n e) :=
  local_add n e _ _ (local_cell n e true) (local_cell n e false)

def cliqueTerms (n : Nat) (F : List Mask) : List (Term n) := F.map (fun e => ⟨e,monoHit n e⟩)

private theorem terms_valid (n : Nat) (G : Table) (c : Bool) (F : List Mask)
    (cliques : ∀e∈F,Monochrome n G c e) : InColor n G c (cliqueTerms n F) := by
  intro t ht
  obtain ⟨e,he,same⟩:=List.mem_map.mp ht
  subst t
  exact ⟨cliques e he,local_clique_count n e⟩

private theorem terms_sum (n : Nat) (F : List Mask) (x : Cube n) :
    sumScores n (cliqueTerms n F) x=monoFamily n F x := by
  induction F with
  | nil => rfl
  | cons e es ih =>
    change monoHit n e x+sumScores n (cliqueTerms n es) x=monoHit n e x+monoFamily n es x
    rw [ih]

/-- Literal conditional child-sum identity for the actual two lists
of opposite edge-color graph cliques. -/
theorem clique_child_covariance (n : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,Monochrome n G true e) (blue : ∀f∈H,Monochrome n G false f) (pin value : Mask) :
    let Z:=recode n (pinRule pin value)
    let X:=fun x => monoFamily n F (Z x)
    let Y:=fun x => monoFamily n H (Z x)
    (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y+
      overVertices n (fun i => if pin i then 0 else childDifference n X i*childDifference n Y i) := by
  have h:=exact_child_covariance n G (cliqueTerms n F) (cliqueTerms n H)
    (terms_valid n G true F red) (terms_valid n G false H blue) pin value
  simpa only [terms_sum] using h

/-- A negative certificate for two actual graph clique families yields
a completed vertex coloring in which one family has zero witnesses. -/
theorem clique_negative_certificate (n : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,Monochrome n G true e) (blue : ∀f∈H,Monochrome n G false f) (pin value : Mask)
    (neg : certificate n pin (fun x => monoFamily n F (recode n (pinRule pin value) x))
      (fun x => monoFamily n H (recode n (pinRule pin value) x))<0) :
    ∃x : Cube n,monoFamily n F (recode n (pinRule pin value) x)<1 ∨
      monoFamily n H (recode n (pinRule pin value) x)<1 := by
  have h:=negative_certificate_witness n G (cliqueTerms n F) (cliqueTerms n H)
    (terms_valid n G true F red) (terms_valid n G false H blue) pin value (by simpa only [terms_sum] using neg)
  simpa only [terms_sum] using h

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.local_clique_count
#print axioms Erdos77LocalWalsh.clique_child_covariance
#print axioms Erdos77LocalWalsh.clique_negative_certificate
