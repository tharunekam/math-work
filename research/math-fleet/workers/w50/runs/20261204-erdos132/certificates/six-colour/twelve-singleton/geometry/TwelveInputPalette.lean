import TwelveSingletonCore

namespace Erdos132.TwelveSingleton

private theorem getD_small (xs : List Nat) (all : ∀ x ∈ xs, x<5) (j : Nat) :
    xs.getD j 0 < 5 := by
  induction xs generalizing j with
  | nil => cases j <;> decide
  | cons a xs ih =>
    cases j with
    | zero => exact all a (by simp)
    | succ j => exact ih (fun x hx => all x (by simp [hx])) j

private theorem corners_small {s h : Nat} (member : h ∈ corners s) : h<5 := by
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq | eq | eq | eq <;> subst h <;> exact Nat.mod_lt _ (by decide)

theorem chart_hues {c : Card} {tree : Tree} (checked : cardCheck tree c=true) (omit : Nat) :
    (∀ d ∈ coreHues (face c omit), d<5) ∧ (∀ d ∈ profile c omit, d<5) := by
  have tail := (Bool.and_eq_true_iff.mp checked).2
  have dims := of_decide_eq_true (Bool.and_eq_true_iff.mp tail).1
  have last : c.lastHue<5 := by rcases dims.2.2 with h|h <;> omega
  have rim := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tail).2).2
  have small (i j : Nat) : hue c i j<5 :=
    getD_small c.rim (fun x hx => of_decide_eq_true (List.all_eq_true.mp rim x hx)) _
  constructor
  · intro d hd
    simp only [coreHues,List.mem_append] at hd
    rcases hd with anchor | sig | edge
    · change d ∈ [0,1,2,3,2,c.lastHue] at anchor
      simp only [List.mem_cons,List.not_mem_nil,or_false] at anchor
      omega
    · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp sig
      exact corners_small hs
    · change d ∈ (retained omit).flatMap
          (fun j => ((retained omit).filter (fun i => decide (i<j))).map
            (fun i => hue c i j)) at edge
      obtain ⟨j,_,member⟩ := List.mem_flatMap.mp edge
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      exact small i j
  · intro d hd
    change d ∈ corners (c.signatures.getD omit 0) ++
      (retained omit).map (fun j => hue c j omit) at hd
    rcases List.mem_append.mp hd with h|h
    · exact corners_small h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact small j omit

theorem join_hues {c d : Card} {tree : Tree} (first : cardCheck tree c=true)
    (second : cardCheck tree d=true) (i j : Nat) :
    ∀ h ∈ glued (face c i) (profile c i) (profile d j), h<6 := by
  obtain ⟨core,left⟩ := chart_hues first i
  have right := (chart_hues second j).2
  intro h hh
  simp only [glued,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with m|m|m|m
  · exact Nat.lt_trans (core h m) (by decide)
  · exact Nat.lt_trans (left h m) (by decide)
  · exact Nat.lt_trans (right h m) (by decide)
  · omega

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.chart_hues
#print axioms Erdos132.TwelveSingleton.join_hues
