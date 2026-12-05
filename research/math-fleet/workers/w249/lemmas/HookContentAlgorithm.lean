import HookContentSlides

/-!
# The bounded hook–content forward and backward algorithms

The scans follow Krattenthaler's Algorithms HC and HC* in column-major order.
An unsuccessful reverse scan returns `none`, making the path-existence
obligation explicit.
-/

namespace TableauFleet

abbrev HCGrid := Cell → ℤ

def hcColumnOrder (s : Finset Cell) : List Cell :=
  (List.range (s.sup Prod.snd + 1)).flatMap fun j =>
    ((List.range (s.sup Prod.fst + 1)).filter fun i => decide ((i, j) ∈ s)).map fun i => (i, j)

def hcRank (c : Cell) : ℕ := c.1 + c.2

def hcFuel (s : Finset Cell) : ℕ := s.sup hcRank + 1

def hcRead (s : Finset Cell) (t : HCGrid) (c : Cell) : Option ℤ :=
  if c ∈ s then some (t c) else none

def hcRight (c : Cell) : Cell := (c.1, c.2 + 1)
def hcDown (c : Cell) : Cell := (c.1 + 1, c.2)

theorem hc_ne_right (c : Cell) : c ≠ hcRight c := by
  intro h
  have hh := congrArg Prod.snd h
  change c.2 = c.2 + 1 at hh
  omega

theorem hc_ne_down (c : Cell) : c ≠ hcDown c := by
  intro h
  have hh := congrArg Prod.fst h
  change c.1 = c.1 + 1 at hh
  omega

/-- Forward modified jeu de taquin. The fuel need only exceed the longest
southeast path. The full scan uses the maximum coordinate sum plus one. -/
def hcForwardWalk (s : Finset Cell) : ℕ → HCGrid → Cell → HCGrid × Cell
  | 0, t, c => (t, c)
  | fuel+1, t, c =>
      match hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
      | .stop => (t, c)
      | .right =>
          hcForwardWalk s fuel (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 t) (hcRight c)
      | .down =>
          hcForwardWalk s fuel (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) t) (hcDown c)

def hcInsert (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    HCGrid × HCGrid :=
  let (t, last) := hcForwardWalk s (hcFuel s) state.1 pivot
  (t, fun c => if c.2 = pivot.2 then
       hcRecord pivot.1 last.1 ((last.2 : ℤ) - pivot.2) (fun i => state.2 (i, pivot.2)) c.1
     else state.2 c)

def hcForward (s : Finset Cell) (content : HCGrid) : HCGrid × HCGrid :=
  (hcColumnOrder s).reverse.foldl (hcInsert s) (content, fun _ => 0)

/-- A backwards path depends only on the input grid. Its earlier vertices lie
strictly to the right or below any neighbors whose values are compared next. -/
def hcBackPath (s : Finset Cell) (t : HCGrid) (pivot : Cell) :
    ℕ → Cell → Option (List Cell)
  | 0, c => if c = pivot then some [c] else none
  | fuel+1, c =>
      if c = pivot then some [c]
      else if c.1 < pivot.1 ∨ c.2 < pivot.2 then none
      else
        let left := if pivot.2 < c.2 then hcRead s t (c.1, c.2 - 1) else none
        let above := if 0 < c.1 then hcRead s t (c.1 - 1, c.2) else none
        match hcBackwardChoice left above with
        | .stop => none
        | .right => (hcBackPath s t pivot fuel (c.1, c.2 - 1)).map (c :: ·)
        | .down => (hcBackPath s t pivot fuel (c.1 - 1, c.2)).map (c :: ·)

/-- On paths read outward from the pivot, a right edge precedes the end,
which precedes a down edge. This also compares two paths when one extends
the other. -/
def hcPathKeyAux : List Cell → List ℕ
  | a :: b :: tail => (if a.1 = b.1 then 0 else 2) :: hcPathKeyAux (b :: tail)
  | _ => [1]

def hcPathKey (path : List Cell) : List ℕ := hcPathKeyAux path.reverse

def hcEarlierPath (p q : List Cell) : List Cell :=
  if compare (hcPathKey p) (hcPathKey q) = .gt then q else p

/-- The candidates are obtained from the nonpositive offsets in the pivot
column. A candidate that misses the pivot makes the algorithm fail. -/
def hcPickPath (s : Finset Cell) (t h : HCGrid) (pivot : Cell) : Option (List Cell) := do
  let candidates := (hcColumnOrder s).filter fun c =>
    decide (c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0)
  let paths ← candidates.mapM fun c =>
    let start := (c.1, pivot.2 + (-(h c)).toNat)
    if start ∈ s then hcBackPath s t pivot (s.card + 1) start else none
  match paths with
  | [] => none
  | p :: ps => return ps.foldl hcEarlierPath p

/-- Undo the integer exchanges along the selected backward path. -/
def hcUndoPath : List Cell → HCGrid → HCGrid
  | c :: prev :: rest, t =>
      let d : ℤ := if prev.1 = c.1 then 1 else -1
      let u : HCGrid := fun x => if x = prev then t c else if x = c then t prev - d else t x
      hcUndoPath (prev :: rest) u
  | _, t => t

def hcExtract (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    Option (HCGrid × HCGrid) := do
  let path ← hcPickPath s state.1 state.2 pivot
  let last ← path.head?
  return (hcUndoPath path state.1, fun c => if c.2 = pivot.2 then
      hcUnrecord pivot.1 last.1 (fun i => state.2 (i, pivot.2)) c.1 else state.2 c)

def hcBackward (s : Finset Cell) (t h : HCGrid) : Option (HCGrid × HCGrid) :=
  (hcColumnOrder s).foldlM (hcExtract s) (t, h)

end TableauFleet
