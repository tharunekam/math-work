import PhysicalObserverExtensionCore

namespace Erdos132.ObserverPatterns

def edgeTallies (color : Observer → Observer → Nat) (a : Observer) (prior : List Observer)
    (counts : List Nat) : List Nat :=
  prior.foldl (fun cs b=>bump cs (color a b)) counts

def finalTallies (color : Observer → Observer → Nat) :
    List Observer → List Observer → List Nat → List Nat
  | [], _, cs => cs
  | a::xs, prior, cs =>
    finalTallies color xs (a::prior) (edgeTallies color a prior (addSpokes cs a.word))

theorem fits_before_bump (cap : Nat) (counts : List Nat) (c : Nat)
    (after : fits cap (bump counts c)=true) : fits cap counts=true := by
  induction counts generalizing c with
  | nil => rfl
  | cons a as ih =>
    cases c with
    | zero =>
      have ps : decide (a+1≤cap)=true ∧ fits cap as=true := Bool.and_eq_true_iff.mp after
      have aa : a+1≤cap := of_decide_eq_true ps.1
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),ps.2⟩
    | succ c =>
      obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp after
      exact Bool.and_eq_true_iff.mpr ⟨h,ih c t⟩

theorem fits_before_additions {α : Type} (cap : Nat) (ls : List α) (color : α → Nat)
    (tally : List Nat) (after : fits cap (ls.foldl (fun n x=>bump n (color x)) tally)=true) :
    fits cap tally=true := by
  induction ls generalizing tally with
  | nil => exact after
  | cons a as ih => exact fits_before_bump cap tally (color a) (ih _ after)

theorem fits_before_final (color : Observer → Observer → Nat) (cap : Nat) (xs prior : List Observer)
    (cs : List Nat) (after : fits cap (finalTallies color xs prior cs)=true) : fits cap cs=true := by
  induction xs generalizing prior cs with
  | nil => exact after
  | cons a xs ih =>
    have last:=ih (a::prior) (edgeTallies color a prior (addSpokes cs a.word)) after
    exact fits_before_additions cap vertices (spoke a.word) cs
      (fits_before_additions cap prior (color a) (addSpokes cs a.word) last)

theorem chosen_tail {α : Type} (a : α) (chosen pool : List α) (sub : (a::chosen).Sublist pool) :
    ∃ rest, (a,rest)∈tails pool ∧ chosen.Sublist rest := by
  induction pool with
  | nil => simp at sub
  | cons b bs ih =>
    rcases List.sublist_cons_iff.mp sub with later|⟨other,eq,left⟩
    · obtain ⟨rest,inside,sub'⟩:=ih later
      exact ⟨rest,.tail _ inside,sub'⟩
    · obtain ⟨eqA,eqC⟩:=List.cons.inj eq
      subst b
      subst other
      exact ⟨bs,.head _,left⟩

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.fits_before_final
#print axioms Erdos132.ObserverPatterns.chosen_tail
