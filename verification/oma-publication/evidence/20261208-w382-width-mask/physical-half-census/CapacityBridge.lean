import Packing
import PhysicalEdges
import Init.Data.List.Count

namespace Erdős142.PhysicalEdges

private theorem partition_count (s : Nat → Bool) (xs : List Nat) :
    (xs.filter (fun i => !s i)).length + xs.countP s = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : s a <;> simp [h, List.countP_cons] <;> omega

def chosenCount (s : Nat → Bool) (width right : Nat) : Nat :=
  (List.range right).countP (fun j => s (width+j))

theorem missing_add_chosen (s : Nat → Bool) (width right : Nat) :
    (missing s width right).length + chosenCount s width right = right := by
  simpa only [missing,chosenCount,List.length_range] using
    partition_count (fun j => s (width+j)) (List.range right)

private def packCut (_ : Unit) (budget : Nat) (rows : Hitting.Rows) : Bool :=
  decide (budget < (Hitting.packing [] rows).length)

/-- The proof-producing decision procedure combines the deletion branching
principle and the disjoint-constraint lower bound. -/
def rejects (budget : Nat) (rows : Hitting.Rows) : Bool :=
  Hitting.reject (fun (_ : Unit) _ => ()) packCut budget () rows

theorem rejects_sound {budget : Nat} {rows : Hitting.Rows} {removed : List Nat}
    (rejected : rejects budget rows = true) (short : removed.length ≤ budget)
    (hits : Hitting.Hits removed rows) : False := by
  apply Hitting.reject_sound (fun (_ : Unit) _ => ()) packCut
      (fun _ _ => True) (fun _ _ _ _ _ => True.intro) ?_
      budget () rows removed rejected short True.intro hits
  intro _ n es xs over bound _ holds
  exact Hitting.packing_cutoff (of_decide_eq_true over) bound holds

/-- An accepted finite search directly bounds the number of physically chosen
sites to the right of a fixed left part. -/
theorem physical_capacity {s : Nat → Bool} {width right k : Nat}
    {progressions : List (Nat × Nat)} (hf : Free s (width + right))
    (kFits : k ≤ right)
    (valid : ∀ e ∈ progressions, 0 < e.2 ∧ e.1+3*e.2 < width+right ∧
      ∀ j ∈ terms e.1 e.2, j < width → s j = true)
    (rejected : rejects (right-k)
      (progressions.map (fun e => rightRow width e.1 e.2)) = true) :
    chosenCount s width right < k := by
  have partition := missing_add_chosen s width right
  by_cases enough : k ≤ chosenCount s width right
  · exact False.elim (rejects_sound rejected (by omega) (missing_hits hf valid))
  · omega

example : rejects 0 [[0,1,2,3]] = true := by decide +kernel
example : rejects 1 [[0,1,2,3]] = false := by decide +kernel

end Erdős142.PhysicalEdges
