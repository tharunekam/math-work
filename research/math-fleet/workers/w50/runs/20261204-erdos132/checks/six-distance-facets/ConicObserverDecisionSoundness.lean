import ConicObserverDecisionTree
import ConicObserverForestSoundness
import ConicObserverPruningSoundness

namespace Erdos132.ConicForest
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (Anchor Pencil GoodPalette evalP line anchor obeys)
open Erdos132.RealRootCover (Coeffs val val_agree agree)

private theorem reject_false (t : ℝ) (p : Coeffs) (root : val t p=0) (cert : agree p [1]=true) : False := by
  have one:=val_agree t _ _ cert
  rw [root] at one
  simpa [val] using one

theorem tree_sound (F : Family) (C : Diagram) (A : Anchor) (bank : List Leaf)
    (t z : ℝ) (physical : GoodPalette C t)
    (circle : val t A.c₀+val t A.c₁*z+val t A.c₂*z^2=0)
    (labels : Nat → Nat) (bounded : ∀ n,n<7 → labels n<6)
    (spokes : ∀ n,n<7 → evalP t z (line F C A n (labels n))=0)
    (remaining : List Nat) (hist : List Pencil) (k : Nat) (p : Coeffs) (tree : Tree)
    (sites : ∀ n∈remaining,n<7) (seen : ∀ L∈hist,evalP t z L=0)
    (checked : gradeTree F C A bank remaining hist k p tree=true) (root : val t p=0) :
    ∃ b∈bank,b.1=finalKey k labels remaining ∧ val t b.2=0 := by
  induction remaining generalizing hist k p tree with
  | nil =>
    cases tree with
    | reject => exact False.elim (reject_false t p root checked)
    | keep =>
      obtain ⟨b,m,valid⟩:=List.any_eq_true.mp checked
      obtain ⟨key,polynomial⟩:=Bool.and_eq_true_iff.mp valid
      exact ⟨b,m,of_decide_eq_true key,(val_agree t _ _ polynomial).trans root⟩
    | split cs => simp [gradeTree] at checked
  | cons n ns ih =>
    cases tree with
    | reject => exact False.elim (reject_false t p root checked)
    | keep => simp [gradeTree] at checked
    | split cs =>
      let h:=labels n
      let L:=line F C A n h
      let child:=cs.getD h ([],Tree.reject)
      have nlt:=sites n (.head _)
      have entry:=List.all_eq_true.mp checked h (List.mem_range.mpr (bounded n nlt))
      obtain ⟨path,subtree⟩:=Bool.and_eq_true_iff.mp entry
      have measured : evalP t z L=0:=spokes n nlt
      have old : ∀ q∈hist++[L],evalP t z q=0 := by
        intro q m
        rcases List.mem_append.mp m with a|b
        · exact seen _ a
        · have eq : q=L:=by simpa using b
          rw [eq]
          exact measured
      have next:=steps_sound t (badList C) (blocker_nonzero C t physical) child.1 p
        (constraints A L hist) path root (constraints_sound t z A L hist circle measured seen)
      exact ih (hist++[L]) (extend k n h) (last p child.1) child.2
        (fun j mj=>sites j (.tail _ mj)) old subtree next

theorem chart_sound (F : Family) (C : Diagram) (T : ChartClaim)
    (cert : chartGrade F C T=true) (t z x y : ℝ) (physical : GoodPalette C t)
    (labels : Nat → Nat) (bounded : ∀ n,n<7 → labels n<6)
    (actual : obeys F C t z x y labels) (sites : ∀ n∈T.other,n<7)
    (ei : labels (originalSite F 0)=T.i) (ej : labels (originalSite F 1)=T.j)
    (ek : labels (originalSite F 2)=T.k) :
    ∃ b∈T.bank,b.1=finalKey (anchorKey F T.i T.j T.k) labels T.other ∧ val t b.2=0 := by
  obtain ⟨start,tree⟩:=Bool.and_eq_true_iff.mp cert
  let A:=anchor C T.i T.j T.k
  unfold obeys at actual
  simp only [ei,ej,ek] at actual
  obtain ⟨_,_,_,circle,spokes⟩:=actual
  have q:=step_sound t (badList C) (blocker_nonzero C t physical) [] (initial A) T.start
    start rfl (initial_sound t z A circle)
  exact tree_sound F C A T.bank t z physical circle labels bounded spokes T.other []
    (anchorKey F T.i T.j T.k) T.start.out T.paths sites (by simp) tree q

end Erdos132.ConicForest
#print axioms Erdos132.ConicForest.tree_sound
#print axioms Erdos132.ConicForest.chart_sound
