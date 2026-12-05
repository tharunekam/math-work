import Combined

namespace W40ColumnCarry
open W40PackedBoard

abbrev Log := List (Lit × Nat)
abbrev Recorded := Board × Log

/-- Newest effective update is at the head. Untouched paths come from the old board. -/
def replay (base : Board) : Log → Board
  | [] => base
  | (l, incoming) :: rest => put (replay base rest) l incoming

def addLog (b : Board) (log : Log) (l : Lit) (incoming : Nat) : Log :=
  if incoming = 0 then log
  else if incoming &&& col b l = incoming then log
  else (l, incoming) :: log

def mark (s : Recorded) (l : Lit) (incoming : Nat) : Recorded :=
  (put s.1 l incoming, addLog s.1 s.2 l incoming)

def Valid (base : Board) (s : Recorded) : Prop := replay base s.2 = s.1

private theorem mark_valid {base : Board} (s : Recorded) (ok : Valid base s) (l : Lit) (n : Nat) :
    Valid base (mark s l n) := by
  rcases s with ⟨b, log⟩
  change replay base log = b at ok
  change replay base (addLog b log l n) = put b l n
  by_cases z : n = 0
  · simp [addLog, put, z, ok]
  · by_cases h : n &&& col b l = n
    · simp [addLog, put, z, h, ok]
    · simp only [addLog, if_neg z, if_neg h, replay, ok]

def recordVisit (snapshot : Board) (mask : Nat) : List Lit → List Lit → Recorded → Recorded
  | _, [], s => s
  | seen, x :: xs, s =>
    recordVisit snapshot mask (x :: seen) xs
      (mark s x (intersectFalse snapshot mask (seen ++ xs)))

private theorem visit_first (snapshot : Board) (mask : Nat) (seen xs : List Lit) (s : Recorded) :
    (recordVisit snapshot mask seen xs s).1 = visit snapshot mask seen xs s.1 := by
  induction xs generalizing seen s with
  | nil => rfl
  | cons x xs ih =>
    simp only [recordVisit, visit, ih, mark]

private theorem visit_valid {base : Board} (snapshot : Board) (mask : Nat)
    (seen xs : List Lit) (s : Recorded) (ok : Valid base s) :
    Valid base (recordVisit snapshot mask seen xs s) := by
  induction xs generalizing seen s with
  | nil => exact ok
  | cons x xs ih => exact ih _ _ (mark_valid _ ok _ _)

def run (mask : Nat) (rows : List (List Lit)) (s : Recorded) : Recorded :=
  rows.foldl (fun p clause => recordVisit p.1 mask [] clause p) s

private theorem run_first (mask : Nat) (rows : List (List Lit)) (s : Recorded) :
    (run mask rows s).1 = sweep rows mask s.1 := by
  induction rows generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (run mask cs (recordVisit s.1 mask [] c s)).1 =
      sweep cs mask (visit s.1 mask [] c s.1)
    rw [ih, visit_first]

private theorem run_valid {base : Board} (mask : Nat) (rows : List (List Lit))
    (s : Recorded) (ok : Valid base s) : Valid base (run mask rows s) := by
  induction rows generalizing s with
  | nil => exact ok
  | cons c cs ih => exact ih _ (visit_valid _ _ _ _ _ ok)

def changes (rows : List (List Lit)) (mask : Nat) (b : Board) :=
  (run mask rows (b, [])).2

theorem replay_changes (rows : List (List Lit)) (mask : Nat) (b : Board) :
    replay b (changes rows mask b) = sweep rows mask b := by
  exact (run_valid mask rows (b, []) (show Valid b (b, []) from rfl)).trans
    (run_first mask rows (b, []))

def carry {rs : List W40SharedWorlds.Region} (old : W40WaveTape.State rs) (page length : Nat)
    (patch : {p : Log // changes ((W40RiceTape.span page length).map W40Joint.read)
        W40WaveTape.mask old.val = p}) : W40WaveTape.State rs :=
  W40WaveTape.advance old page length ⟨replay old.val patch.val, by
    rw [← patch.property, replay_changes]⟩

end W40ColumnCarry

#print axioms W40ColumnCarry.replay_changes
#print axioms W40ColumnCarry.carry
