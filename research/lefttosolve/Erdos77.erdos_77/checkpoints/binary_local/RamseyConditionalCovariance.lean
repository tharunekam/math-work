prelude
import RamseyCliqueLocal

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total)
open Erdos77ExtensionRows (Table Mask Monochrome)

/-- Arbitrarily recode each vertex bit separately. A coordinate can
be held fixed, flipped, or left free. -/
def recode : (n : Nat) → (Nat → Bool → Bool) → Cube n → Cube n
  | 0,_,_ => ()
  | n+1,h,(b,x) => (h n b,recode n h x)

def pinRule (pin value : Mask) (i : Nat) (b : Bool) := if pin i then value i else b

theorem local_recode (n : Nat) (s : Mask) (f : Cube n → Int) (h : Nat → Bool → Bool)
    (valid : Local n s f) : Local n s (fun x => f (recode n h x)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have side (b : Bool) : Local n s (fun x => f (b,recode n h x)) := by
      cases b
      · exact ih _ valid.1
      · exact ih _ valid.2.1
    refine ⟨side _,side _,?_⟩
    intro absent
    have equal:=valid.2.2 absent
    funext x
    change f (h n false,recode n h x)=f (h n true,recode n h x)
    cases l:h n false <;> cases r:h n true
    · rfl
    · exact congrFun equal _
    · exact (congrFun equal _).symm
    · rfl

def transformed (n : Nat) (h : Nat → Bool → Bool) (e : Term n) : Term n :=
  ⟨e.mask,fun x => e.score (recode n h x)⟩

private theorem transformed_valid (n : Nat) (G : Table) (c : Bool) (L : List (Term n))
    (h : Nat → Bool → Bool) (valid : InColor n G c L) : InColor n G c (L.map (transformed n h)) := by
  intro e he
  obtain ⟨d,hd,eq⟩:=List.mem_map.mp he
  subst e
  exact ⟨(valid d hd).1,local_recode n d.mask d.score h (valid d hd).2⟩

private theorem transformed_sum (n : Nat) (h : Nat → Bool → Bool) (L : List (Term n)) (x : Cube n) :
    sumScores n (L.map (transformed n h)) x=sumScores n L (recode n h x) := by
  induction L with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,sumScores,transformed,ih]

/-- The first-order covariance identity survives every partial vertex
color assignment, for arbitrary integer-valued clique-local scores.
Summation over the redundant fair bits at pinned coordinates cancels
under the displayed normalization. -/
theorem every_partial_covariance (n : Nat) (G : Table) (F H : List (Term n))
    (red : InColor n G true F) (blue : InColor n G false H) (pin value : Mask) :
    let Z:=recode n (pinRule pin value)
    let X:=fun x => sumScores n F (Z x)
    let Y:=fun x => sumScores n H (Z x)
    (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y+
      firstOrder n (fun w => walsh n X w*walsh n Y w) := by
  let h:=pinRule pin value
  have equality:=clique_local_covariance n G (F.map (transformed n h)) (H.map (transformed n h))
    (transformed_valid n G true F h red) (transformed_valid n G false H h blue)
  have f : sumScores n (F.map (transformed n h))=(fun x => sumScores n F (recode n h x)) :=
    funext (transformed_sum n h F)
  have g : sumScores n (H.map (transformed n h))=(fun x => sumScores n H (recode n h x)) :=
    funext (transformed_sum n h H)
  rw [f,g] at equality
  exact equality

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.local_recode
#print axioms Erdos77LocalWalsh.every_partial_covariance
