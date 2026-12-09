import Mathlib

namespace OeisA271648.Scanner

/-- None connects the new row and column. In a pair of choices the first chooses
an earlier row for the new column, the second an earlier column for the new
row. An absent choice leaves the corresponding new endpoint open. -/
abbrev Letter := Option (Option (Fin 4) × Option (Fin 4))

/-- A retained endpoint stores its required opposite rank minus the current time.
A surplus endpoint has demand none. -/
abbrev Demand := Option ℤ

structure Mark where
  usedRows : Nat
  usedCols : Nat
  rows : List Demand
  cols : List Demand
  deriving DecidableEq, Repr, Inhabited

def start : Mark := ⟨0, 0, [], []⟩

def rank (extra : Bool) (used : Nat) : Demand :=
  if extra then none else some (-(used : ℤ))

def demand (extra odd : Bool) (used : Nat) : Demand :=
  if extra then none else
    some (-(used : ℤ) + if odd != (used % 2 == 1) then 1 else -1)

def lower (x : Demand) : Demand := x.map fun d => d - 1

def fresh (usedOpposite : Nat) (x : Demand) : Bool :=
  match x with
  | none => true
  | some d => decide (-(usedOpposite : ℤ) < d)

def consume (xs : List Demand) (i : Option (Fin 4)) (partner : Demand) :
    Option (List Demand) :=
  match i with
  | none => some xs
  | some k => if xs[k.val]? == some partner then some (xs.eraseIdx k.val) else none

/-- Advance one diagonal cut with guessed surplus status for the new row and
column. The odd flag gives the parity of the new time, starting with true. -/
def advance (s : Mark) (odd : Bool) (e : Letter) (extraRow extraCol : Bool) :
    Option Mark := do
  let nr := s.usedRows + extraRow.toNat
  let nc := s.usedCols + extraCol.toNat
  if 3 < nr || 3 < nc then none else
    let rows := s.rows.map lower
    let cols := s.cols.map lower
    let rowRank := rank extraRow s.usedRows
    let colRank := rank extraCol s.usedCols
    let rd := demand extraRow odd s.usedRows
    let cd := demand extraCol odd s.usedCols
    let (rr, cc) ← match e with
      | none => if rd == colRank then some (rows, cols) else none
      | some (i, j) => do
        let xr ← consume rows i colRank
        let xc ← consume cols j rowRank
        pure (if j.isNone then xr ++ [rd] else xr,
              if i.isNone then xc ++ [cd] else xc)
    if rr.length ≤ 4 && rr.all (fresh nc) && cc.all (fresh nr) then
      some ⟨nr, nc, rr, cc⟩
    else none

def finalMark : Mark := ⟨3, 3, [], []⟩

/-- The nondeterministic choice of surplus points witnesses pattern containment. -/
def acceptsFrom (s : Mark) (nextOdd : Bool) : List Letter → Prop
  | [] => s = finalMark ∧ nextOdd = false
  | e :: es => ∃ er ec : Bool, ∃ dest : Mark,
      advance s nextOdd e er ec = some dest ∧ acceptsFrom dest (!nextOdd) es

def Recognized (word : List Letter) : Prop := acceptsFrom start true word

/-- Count uncolored words, irrespective of the number of successful markings. -/
noncomputable def countWords (N : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun word : Fin N → Letter => Recognized (List.ofFn word)).card

end OeisA271648.Scanner
