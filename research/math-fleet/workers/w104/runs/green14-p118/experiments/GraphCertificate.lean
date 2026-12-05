import CommonMasks

namespace Green14Packed.Sweep.RowExclusions

structure BoardRow where
  start : Nat
  distance : Nat
  positive : 0 < distance
  inside : start+14*distance<218

def boardRow (a d : Nat) : BoardRow :=
  if h : 0 < d ∧ a + 14*d < 218 then ⟨a,d,h.1,h.2⟩
  else ⟨0,1,by decide,by decide⟩

def pinsState : List (Fin 218 × Bool) → GraphState
  | [] => ⟨0,fun _ => 0⟩
  | (p,true)::rest => chooseRed (pinsState rest) p.val
  | (p,false)::rest => chooseBlue (pinsState rest) p.val

theorem pinsState_valid {c : Nat → Bool} (nr : NoRedTriples c)
    (pins : List (Fin 218 × Bool)) (colors : Iteration.agrees c pins) : (pinsState pins).Valid c := by
  induction pins with
  | nil =>
    constructor
    · intro p h;simp [pinsState] at h
    · intro p q h;simp [pinsState] at h
  | cons pc tail ih =>
    rcases pc with ⟨p,v⟩
    have rest : Iteration.agrees c tail := fun x hx => colors x (List.mem_cons_of_mem _ hx)
    have pin := colors (p,v) (by simp)
    cases v with
    | true => exact chooseRed_valid nr (ih rest) pin
    | false => exact chooseBlue_valid (ih rest) pin

inductive GraphTrace where
  | conflict (row : BoardRow)
  | singleton (row : BoardRow) (p : Nat) (tail : GraphTrace)
  | learn (row : BoardRow) (tail : GraphTrace)
  | forbid (row : BoardRow) (tail : GraphTrace)
  | branch (p : Nat) (red blue : GraphTrace)

def GraphTrace.check : GraphTrace → GraphState → Bool
  | .conflict row, s => possibleMask s.blue (progression row.start row.distance) == 0
  | .singleton row p tail, s =>
    (possibleMask s.blue (progression row.start row.distance) == 1 <<< p) && tail.check (chooseRed s p)
  | .learn row tail, s => tail.check (learnRow s row.start row.distance)
  | .forbid row tail, s => tail.check (excludeRowNeighbors s row.start row.distance)
  | .branch p red blue, s => red.check (chooseRed s p) && blue.check (chooseBlue s p)

theorem GraphTrace.sound {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (t : GraphTrace) (s : GraphState) (valid : s.Valid c) (closed : t.check s = true) : False := by
  induction t generalizing s with
  | conflict row =>
    exact rowConflict nb valid row.start row.distance row.positive row.inside (beq_iff_eq.mp closed)
  | singleton row p tail ih =>
    rw [GraphTrace.check,Bool.and_eq_true] at closed
    have red := rowSingleton nb valid row.start row.distance p row.positive row.inside (beq_iff_eq.mp closed.1)
    exact ih _ (chooseRed_valid nr valid red) closed.2
  | learn row tail ih =>
    exact ih _ (learnRow_valid nr nb valid row.start row.distance row.positive row.inside) closed
  | forbid row tail ih =>
    exact ih _ (excludeRowNeighbors_valid nb valid row.start row.distance row.positive row.inside) closed
  | branch p red blue yes no =>
    rw [GraphTrace.check,Bool.and_eq_true] at closed
    cases value : c p with
    | false => exact no _ (chooseBlue_valid valid value) closed.2
    | true => exact yes _ (chooseRed_valid nr valid value) closed.1

theorem graphTrace_solves (pins : List (Fin 218 × Bool)) (t : GraphTrace)
    (closed : t.check (pinsState pins) = true) : Iteration.SolvedPins pins := by
  intro c nr nb fixed
  exact t.sound nr nb _ (pinsState_valid nr pins fixed) closed

#print axioms graphTrace_solves
end Green14Packed.Sweep.RowExclusions
