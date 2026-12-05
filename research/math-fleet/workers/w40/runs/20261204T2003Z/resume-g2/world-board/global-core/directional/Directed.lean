import Common

namespace W40Directed
open W40PackedBoard

def visit (snapshot : Board) (rowMask : Nat) : List Lit → List Lit → Nat → Board → Board
  | _, [], _, state => state
  | seen, x :: xs, directions, state =>
    if directions = 0 then state else
    let next := if directions.testBit 0 then
      put state x (intersectFalse snapshot rowMask (seen ++ xs))
    else state
    visit snapshot rowMask (x :: seen) xs (directions / 2) next

theorem visit_good {v : Nat → Bool} {r u : Nat} {snapshot : Board}
    (hg : Good v r snapshot) (seen xs : List Lit) (directions : Nat) (state : Board)
    (hs : Good v r state) (hc : modelsClause v (seen ++ xs)) :
    Good v r (visit snapshot u seen xs directions state) := by
  induction xs generalizing seen directions state with
  | nil => exact hs
  | cons x xs ih =>
    unfold visit
    split
    · exact hs
    · obtain ⟨l, hl, hv⟩ := hc
      have either : l = x ∨ l ∈ seen ++ xs := by
        simpa [List.mem_append, or_left_comm, or_assoc] using hl
      apply ih (x :: seen)
      · split
        · apply put_good hs
          intro hb
          rcases either with e | e
          · simpa [←e] using hv
          · exact False.elim (all_false hg _ hb l e hv)
        · exact hs
      · refine ⟨l, ?_, hv⟩
        simpa [List.mem_append, or_left_comm, or_assoc] using hl

def sweep (rows : List Nat) (payload : Nat → List Lit) (dest : Nat → Nat) (u : Nat) :
    Nat → Board → Board :=
  fun start board => loop start board rows
where
  loop (offset : Nat) (state : Board) : List Nat → Board
    | [] => state
    | i :: rest => loop (offset+1) (visit state u [] (payload i) (dest offset) state) rest

theorem sweep_good {v : Nat → Bool} {r u : Nat} (rows : List Nat) (payload : Nat → List Lit)
    (dest : Nat → Nat) (start : Nat) (b : Board) (hg : Good v r b)
    (hf : ∀ i, modelsClause v (payload i)) : Good v r (sweep rows payload dest u start b) := by
  induction rows generalizing b start with
  | nil => exact hg
  | cons i is ih =>
    apply ih (start+1)
    exact visit_good hg [] (payload i) (dest start) b hg (hf i)

end W40Directed
#print axioms W40Directed.sweep_good
