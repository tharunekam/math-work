import SharedGeometry

namespace W40DirectedWorlds
open W40PackedBoard W40SharedWorlds

/-- Bit k selects the kth original clause literal as a consequence. The remaining
clause literals are still checked in the same pre-update world table. -/
def visit (snapshot : Board) (mask : Nat) : List Lit → List Lit → Nat → Board → Board
  | _, [], _, b => b
  | seen, x::xs, directions, b =>
    if directions=0 then b else
    let next := if directions.testBit 0 then put b x (intersectFalse snapshot mask (seen++xs)) else b
    visit snapshot mask (x::seen) xs (directions>>>1) next

theorem visit_good {v : Nat → Bool} {r u : Nat} {a : Board}
    (good : Good v r a) (seen xs : List Lit) (directions : Nat) (b : Board)
    (ok : Good v r b) (modeled : modelsClause v (seen++xs)) :
    Good v r (visit a u seen xs directions b) := by
  induction xs generalizing seen b directions with
  | nil => exact ok
  | cons x xs ih =>
    simp only [visit]
    split
    next => exact ok
    next =>
      obtain ⟨l,hl,hv⟩ := modeled
      have mem : l=x ∨ l∈seen++xs := by simpa [List.mem_append,or_left_comm,or_assoc] using hl
      apply ih
      · split
        next =>
          apply put_good ok
          intro bit
          rcases mem with h|other
          · simpa [← h] using hv
          · exact False.elim (all_false good _ bit l other hv)
        next => exact ok
      · refine ⟨l,?_,hv⟩
        simpa [List.mem_append,or_left_comm,or_assoc] using hl

def applyRows (read : Nat → List Lit) (mask : Nat) : List (Nat × Nat) → Board → Board
  | [],b => b
  | (j,dirs)::xs,b => applyRows read mask xs (visit b mask [] (read j) dirs b)

theorem apply_good {v : Nat → Bool} {r : Nat} (read : Nat → List Lit)
    (modeled : ∀ i, modelsClause v (read i)) (mask : Nat) (rows : List (Nat × Nat)) (b : Board)
    (good : Good v r b) : Good v r (applyRows read mask rows b) := by
  induction rows generalizing b with
  | nil => exact good
  | cons pair rest ih =>
    rcases pair with ⟨j,dirs⟩
    exact ih _ (visit_good good [] (read j) dirs _ good (modeled j))

def check (regions : List Region) (read : Nat → List Lit) (program : List (Nat × Nat)) (vars : Nat) :=
  let width := W40SharedWorlds.size regions
  let live := 2^width-1
  let b := applyRows read live program (populate regions 0 ⟨width,0⟩)
  (conflicts b vars &&& live) == live

theorem impossible (regions : List Region) (read : Nat → List Lit) (program : List (Nat × Nat))
    (vars : Nat) (closed : check regions read program vars = true) {v : Nat → Bool}
    (modeled : ∀ j, modelsClause v (read j)) (c : Region) (hc : c∈regions) (assign : holds v c) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world regions hc assign 0
  let live := 2^(W40SharedWorlds.size regions)-1
  let b := applyRows read live program (populate regions 0 ⟨W40SharedWorlds.size regions,0⟩)
  have empty : Good v r ⟨W40SharedWorlds.size regions,0⟩ := by
    intro l bit
    simp [col] at bit
  have good : Good v r b := apply_good read modeled live program _ (populate_good regions v r 0 _ empty legal)
  have hit : live.testBit r = true := by simpa [live] using hi
  have eq : (conflicts b vars &&& live) = live := by simpa only [check,b,live,beq_iff_eq] using closed
  have bit := congrArg (fun x : Nat => x.testBit r) eq
  simp [Nat.testBit_and,conflicts_clear good vars,hit] at bit

theorem target {p q : W40Reflection.Cube} {t : Tree} (regions : List Region) (program : List (Nat × Nat))
    (vars : Nat) (hc : W40SharedGeometry.region p q t ∈ regions)
    (done : check regions W40SharedGeometry.rule program vars = true) {h : W40Coloring.Coloring}
    (a : W40Reflection.Holds h p) (b : W40Reflection.Holds (W40Reflection.mirror h) q) : W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  exact impossible regions _ program vars done (W40SharedGeometry.rule_ok pk hn (W40Rules.fixedUnits_hold x y z w)) _
    hc (W40SharedGeometry.compatible t a b)
end W40DirectedWorlds

#print axioms W40DirectedWorlds.target
