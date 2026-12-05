import RankedRows

namespace W40ProbeRules
open W40MaskSolver W40GuardedRows W40Coloring W40Rules W40Reflection W40PairCheck

inductive Operation where
  | units (rows : List Nat)
  | forced (lit : Nat) (rows : List Nat)

def run (row : Nat → Nat) (s : Nat) : Operation → Option Nat
  | .units ids => sweep (ids.map row) s
  | .forced i ids =>
    if (sweep (ids.map row) (s ||| 2^i)).isNone then some (s ||| 2^(flip i)) else some s

theorem run_valid {v : Nat → Bool} (row : Nat → Nat) (modeled : ∀ i, Models v (row i))
    {s : Nat} (good : Good v s) (op : Operation) : Invariant v (run row s op) := by
  have rows (ids : List Nat) : ∀ r ∈ ids.map row, Models v r := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact modeled i
  cases op with
  | units ids => exact sweep_valid _ (rows ids) good
  | forced i ids =>
    change Invariant v (if (sweep (ids.map row) (s ||| 2^i)).isNone then some (s ||| 2^(flip i)) else some s)
    split
    next probe =>
      apply insert good
      intro opposite_true
      have localGood := insert good ((opposite v i).mp opposite_true)
      have inconsistent := sweep_valid _ (rows ids) localGood
      cases he : sweep (List.map row ids) (s ||| 2 ^ i) with
      | none => simp only [he,Invariant] at inconsistent
      | some _ => simp [he] at probe
    next => exact good

def evaluate (row : Nat → Nat) : List Operation → Nat → Option Nat
  | [],s => some s
  | op::ops,s => (run row s op).bind (evaluate row ops)

theorem eval_valid {v : Nat → Bool} (row : Nat → Nat) (modeled : ∀ i, Models v (row i))
    (ops : List Operation) (s : Nat) (good : Good v s) : Invariant v (evaluate row ops s) := by
  induction ops generalizing s with
  | nil => exact good
  | cons op ops ih =>
    have active := run_valid row modeled good op
    cases he : run row s op with
    | none => simpa [evaluate,he] using (show False from by simp only [he,Invariant] at active)
    | some next =>
      simpa [evaluate,he] using ih next (show Good v next from by simpa only [he,Invariant] using active)

theorem geometric {p q : Cube} {ops : List Operation}
    (closed : (evaluate rankedRow ops (seed (given p q))).isNone = true)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  have good := seeded h (given p q) (by
    intro l hl
    rcases List.mem_append.mp hl with a | b
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp a
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp b
      exact hq e he)
  have ok := eval_valid rankedRow (ranked_models pk no (fixedUnits_hold c1 c2 c3 c4)) ops _ good
  cases he : evaluate rankedRow ops (seed (given p q)) with
  | none => simp only [he,Invariant] at ok
  | some x => simp [he] at closed
end W40ProbeRules
#print axioms W40ProbeRules.geometric
