import Init.Data.List.Count
import Init.Data.List.Sublist
import Lean.Elab.Tactic.Omega

namespace Erdős142.ProfileSearch

/-- Retain the remaining positions compatible with the last insertion. The seed
    and the accepted leaves may use any representation of a partial board. -/
def search {Board : Type} (insert : Board → Nat → Board) (allowed : Board → Nat → Bool)
    (accept : Board → Bool) : Nat → List Nat → Nat → Board → Bool
  | _, _, 0, board => accept board
  | 0, _, _+1, _ => false
  | _+1, [], _+1, _ => true
  | fuel+1, pivot::rest, need+1, board =>
    decide (rest.length < need) ||
      (search insert allowed accept fuel rest (need+1) board &&
       (!allowed board pivot ||
        let larger := insert board pivot
        search insert allowed accept fuel (rest.filter (allowed larger)) need larger))

private theorem count_filter_of_allowed (chosen keep : Nat → Bool) (xs : List Nat)
    (held : ∀ j ∈ xs, chosen j = true → keep j = true) :
    (xs.filter keep).countP chosen = xs.countP chosen := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun j hj on => held j (List.mem_cons_of_mem a hj) on)
    cases h : keep a with
    | true => simp [List.filter_cons, h, List.countP_cons, tail]
    | false =>
      have absent : chosen a = false := by
        cases c : chosen a with
        | false => rfl
        | true =>
          have contradiction := held a (List.mem_cons_self) c
          simp [h] at contradiction
      simp [List.filter_cons, h, List.countP_cons, absent, tail]

/-- A physical completion with enough selected positions reaches a checked leaf.
    Filtering after an insertion can discard only positions that the genuine
    completion does not select. The two Boolean branches cover both pivot states. -/
theorem reaches_checked_board {Board : Type} (insert : Board → Nat → Board)
    (allowed : Board → Nat → Bool) (accept : Board → Bool)
    (chosen : Nat → Bool) (Known : Board → Prop)
    (insertKnown : ∀ b, Known b → ∀ j, chosen j = true → Known (insert b j))
    (compatible : ∀ b, Known b → ∀ j, chosen j = true → allowed b j = true)
    (fuel : Nat) (positions : List Nat) (need : Nat) (board : Board)
    (room : positions.length ≤ fuel) (enough : need ≤ positions.countP chosen)
    (held : Known board) (ok : search insert allowed accept fuel positions need board = true) :
    ∃ terminal, Known terminal ∧ accept terminal = true := by
  induction fuel generalizing positions need board with
  | zero =>
    cases need with
    | zero => exact ⟨board, held, by simpa only [search] using ok⟩
    | succ k => simp [search] at ok
  | succ fuel ih =>
    cases need with
    | zero => exact ⟨board, held, by simpa only [search] using ok⟩
    | succ k =>
      cases positions with
      | nil => simp at enough
      | cons j rest =>
        have roomRest : rest.length ≤ fuel := by simpa using room
        have popBound : rest.countP chosen ≤ rest.length := List.countP_le_length
        have total := enough
        rw [List.countP_cons] at total
        have canFit : ¬ rest.length < k := by
          cases h : chosen j <;> simp [h] at total <;> omega
        simp only [search, canFit, decide_false, Bool.false_or, Bool.and_eq_true] at ok
        cases picked : chosen j with
        | false =>
          have enoughRest : k+1 ≤ rest.countP chosen := by simpa [picked] using total
          exact ih rest (k+1) board roomRest enoughRest held ok.1
        | true =>
          have more := insertKnown board held j picked
          have permitted := compatible board held j picked
          have keep : (rest.filter (allowed (insert board j))).countP chosen =
              rest.countP chosen :=
            count_filter_of_allowed chosen _ rest
              (fun x _ on => compatible (insert board j) more x on)
          have enoughRest : k ≤ (rest.filter (allowed (insert board j))).countP chosen := by
            rw [keep]
            simpa [picked] using total
          have smaller : (rest.filter (allowed (insert board j))).length ≤ rest.length :=
            List.Sublist.length_le List.filter_sublist
          have checked : search insert allowed accept fuel
              (rest.filter (allowed (insert board j))) k (insert board j) = true := by
            simpa only [permitted, Bool.not_true, Bool.false_or] using ok.2
          exact ih _ k _ (Nat.le_trans smaller roomRest) enoughRest more checked

private def insertBit (board j : Nat) := board ||| (1 <<< j)

example : search insertBit (fun _ j => j != 1) (fun board => board == 5) 3 [0, 1, 2] 2 0 = true := by
  decide +kernel

example : search insertBit (fun _ j => j != 1) (fun board => board == 4) 3 [0, 1, 2] 2 0 = false := by
  decide +kernel

end Erdős142.ProfileSearch

