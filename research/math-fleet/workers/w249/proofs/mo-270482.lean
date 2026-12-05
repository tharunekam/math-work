import OMAStatements.S_mo_270482
import Mathlib

/-!
A fixed-shape bijection for tableaux inside a rectangle. The bounded slides follow
Christian Krattenthaler's direct hook-content algorithm (arXiv:math/9807068).
Its separated integer labels give the ordinary distinct-label correspondence.
The final maps compare hook-length fibers, split a rectangle labeling, and cancel
a common finite decoration by a matching supported on the original equivalence.
The registered question is due to Piotr Śniady and Greta Panova (arXiv:1705.07604).
-/

namespace TableauFleet

open OMA.S_mo_270482

abbrev Cell := ℕ × ℕ

def hookLength (s : Finset Cell) (c : Cell) : ℕ :=
  1 + (s.filter fun u => u.1 = c.1 ∧ c.2 < u.2).card +
    (s.filter fun u => u.2 = c.2 ∧ c.1 < u.1).card

def contentLength (k : ℕ) (c : Cell) : ℕ :=
  k + c.2 - c.1

def rotateCell (m n : ℕ) (c : Cell) : Cell :=
  (m - 1 - c.1, n - 1 - c.2)

def rotComplement (m n : ℕ) (s : Finset Cell) : Finset Cell :=
  ((rectangle m n) \ s).image (rotateCell m n)

def hookMultiset (s : Finset Cell) : Multiset ℕ :=
  s.val.map (hookLength s)

def contentMultiset (k : ℕ) (s : Finset Cell) : Multiset ℕ :=
  s.val.map (contentLength k)

abbrev HookTabloid (s : Finset Cell) := (c : ↥s) → Fin (hookLength s c.val)

abbrev ContentTabloid (k : ℕ) (s : Finset Cell) :=
  (c : ↥s) → Fin (contentLength k c.val)

abbrev Labeling (s : Finset Cell) := ↥s ≃ Fin s.card

theorem hookLength_pos (s : Finset Cell) (c : Cell) : 0 < hookLength s c := by
  unfold hookLength
  omega

end TableauFleet

/-!
# Integer coordinates for bounded hook–content sliding

Christian Krattenthaler's Algorithms HC and HC* use entries between
`1 + row - column` and the alphabet bound for a content tabloid and entries
between the negative arm and the leg for a hook tabloid. The functions below
translate these intervals pointwise to the registered natural-number objects.
Source: C. Krattenthaler, J. Combin. Theory Ser. A 88 (1999), 66–92,
Sections 2–3, https://arxiv.org/abs/math/9807068.
-/

namespace TableauFleet

open OMA.S_mo_270482

def hcArm (s : Finset Cell) (c : Cell) : ℕ :=
  (s.filter fun u => u.1 = c.1 ∧ c.2 < u.2).card

def hcLeg (s : Finset Cell) (c : Cell) : ℕ :=
  (s.filter fun u => u.2 = c.2 ∧ c.1 < u.1).card

abbrev HCInterval (lo hi : ℤ) := {z : ℤ // lo ≤ z ∧ z ≤ hi}

/-- Translation by the left endpoint, including the empty interval case. -/
def hcIntervalEquiv (n : ℕ) (lo hi : ℤ) (hn : (n : ℤ) = hi - lo + 1) :
    Fin n ≃ HCInterval lo hi where
  toFun u := ⟨lo + u.val, by have := u.isLt; constructor <;> omega⟩
  invFun z := ⟨(z.val - lo).toNat, by obtain ⟨hl, hu⟩ := z.property; omega⟩
  left_inv u := by apply Fin.ext; dsimp; omega
  right_inv z := by
    apply Subtype.ext
    dsimp
    obtain ⟨hl, hu⟩ := z.property
    omega

abbrev HCSignedHook (s : Finset Cell) :=
  (c : ↥s) → HCInterval (-(hcArm s c.val : ℤ)) (hcLeg s c.val : ℤ)

abbrev HCSignedContent (k : ℕ) (s : Finset Cell) :=
  (c : ↥s) → HCInterval (1 + (c.val.1 : ℤ) - (c.val.2 : ℤ)) (k : ℤ)

def hookToSigned (s : Finset Cell) : HookTabloid s ≃ HCSignedHook s :=
  Equiv.piCongrRight fun c =>
    hcIntervalEquiv _ _ _ (by
      change ((1 + hcArm s c.val + hcLeg s c.val : ℕ) : ℤ) = _
      omega)

def contentToSigned (k : ℕ) (s : Finset Cell) (hr : ∀ c ∈ s, c.1 < k) :
    ContentTabloid k s ≃ HCSignedContent k s :=
  Equiv.piCongrRight fun c =>
    hcIntervalEquiv _ _ _ (by
      have := hr c.val c.property
      change ((k + c.val.2 - c.val.1 : ℕ) : ℤ) = _
      omega)

/-- Integer entries as in Algorithm HC. The default off the diagram is one,
which is the image of Mathlib's off-diagram default zero. -/
structure HCTableau (shape : YoungDiagram) (k : ℕ) where
  entry : ℕ → ℕ → ℤ
  positive : ∀ i j, 1 ≤ entry i j
  bounded : ∀ i j, (i, j) ∈ shape → entry i j ≤ k
  rows : ∀ {i j₁ j₂}, j₁ < j₂ → (i, j₂) ∈ shape → entry i j₁ ≤ entry i j₂
  cols : ∀ {i₁ i₂ j}, i₁ < i₂ → (i₂, j) ∈ shape → entry i₁ j < entry i₂ j
  outside : ∀ i j, (i, j) ∉ shape → entry i j = 1

theorem HCTableau.ext {shape : YoungDiagram} {k : ℕ} {T U : HCTableau shape k}
    (entries : T.entry = U.entry) : T = U := by
  cases T
  cases U
  cases entries
  rfl

def toHCTableau {shape : YoungDiagram} {k : ℕ}
    (T : BoundedTableau shape k) : HCTableau shape k where
  entry i j := (T.val i j : ℤ) + 1
  positive i j := by omega
  bounded i j h := by
    have hu := T.property (i, j) h
    change T.val i j < k at hu
    omega
  rows {i j₁ j₂} h hc := by have := T.val.row_weak h hc; omega
  cols {i₁ i₂ j} h hc := by have := T.val.col_strict h hc; omega
  outside i j h := by simp [T.val.zeros h]

def ofHCTableau {shape : YoungDiagram} {k : ℕ}
    (T : HCTableau shape k) : BoundedTableau shape k :=
  ⟨{ entry := fun i j => (T.entry i j - 1).toNat
     row_weak' := by
       intro i j₁ j₂ h hc
       have := T.rows h hc
       omega
     col_strict' := by
       intro i₁ i₂ j h hc
       have := T.cols h hc
       have := T.positive i₁ j
       omega
     zeros' := by
       intro i j h
       simp [T.outside i j h] }, by
    rintro ⟨i,j⟩ h
    change (T.entry i j - 1).toNat < k
    have := T.positive i j
    have := T.bounded i j h
    omega⟩

def boundedTableauToSigned (shape : YoungDiagram) (k : ℕ) :
    BoundedTableau shape k ≃ HCTableau shape k where
  toFun := toHCTableau
  invFun := ofHCTableau
  left_inv T := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    change ((T.val i j : ℤ) + 1 - 1).toNat = T.val i j
    simp
  right_inv T := by
    apply HCTableau.ext
    funext i j
    change (((T.entry i j - 1).toNat : ℕ) : ℤ) + 1 = T.entry i j
    have := T.positive i j
    omega

/-- Pass from a signed hook–content bijection to the exact registered factors. -/
def hcCoordinates {shape : YoungDiagram} {k : ℕ}
    (hr : ∀ c ∈ shape.cells, c.1 < k)
    (e : HCSignedContent k shape.cells ≃ HCTableau shape k × HCSignedHook shape.cells) :
    BoundedTableau shape k × HookTabloid shape.cells ≃ ContentTabloid k shape.cells :=
  ((boundedTableauToSigned shape k).prodCongr (hookToSigned shape.cells)).trans
    (e.symm.trans (contentToSigned k shape.cells hr).symm)

end TableauFleet

/-!
# Reversible local operations of the integer hook–content slide

The horizontal and vertical modified jeu-de-taquin moves move the distinguished
entry unchanged and adjust its neighbor by one. The hook recorder shifts a
column segment and records the final horizontal displacement in its last row.
-/

namespace TableauFleet

inductive HCDirection where
  | stop | right | down
  deriving DecidableEq, Repr

/-- Absent neighbors are handled directly, so no artificial infinity is needed. -/
def hcForwardChoice (s : ℤ) : Option ℤ → Option ℤ → HCDirection
  | none, none => .stop
  | some x, none => if s ≤ x then .stop else .right
  | none, some y => if s < y then .stop else .down
  | some x, some y =>
      if s ≤ x ∧ s < y then .stop else if x + 1 < y then .right else .down

/-- At an interior cell the backwards rule selects the left neighbor iff
its value minus one exceeds the upper neighbor. Protected and absent neighbors
are handled directly. The directions refer to the original forward edge. -/
def hcBackwardChoice : Option ℤ → Option ℤ → HCDirection
  | none, none => .stop
  | some _, none => .right
  | none, some _ => .down
  | some x, some y => if x - 1 > y then .right else .down

/-- A horizontal move takes displacement +1; a vertical move takes −1.
The inverse recovers the two integer entries without a choice operation. -/
def hcSlideEdge {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b) (d : ℤ) :
    (ι → ℤ) ≃ (ι → ℤ) where
  toFun f c := if c = a then f b + d else if c = b then f a else f c
  invFun f c := if c = a then f b else if c = b then f a - d else f c
  left_inv f := by
    funext c
    by_cases ha : c = a
    · subst c; simp [Ne.symm hab]
    by_cases hb : c = b
    · subst c; simp [Ne.symm hab]
    · simp [ha, hb]
  right_inv f := by
    funext c
    by_cases ha : c = a
    · subst c; simp [Ne.symm hab]
    by_cases hb : c = b
    · subst c; simp [Ne.symm hab]
    · simp [ha, hb]

/-- Roll the hook offsets in the start column towards the top and install the
negative horizontal displacement in the row of the path endpoint. -/
def hcRecord (first last : ℕ) (d : ℤ) (h : ℕ → ℤ) (r : ℕ) : ℤ :=
  if first ≤ r ∧ r ≤ last then
    if r = last then -d else h (r+1) + 1
  else h r

/-- Undo the recorder and restore the untouched hook offset at the pivot. -/
def hcUnrecord (first last : ℕ) (h : ℕ → ℤ) (r : ℕ) : ℤ :=
  if first ≤ r ∧ r ≤ last then
    if r = first then 0 else h (r-1) - 1
  else h r

theorem hcUnrecord_record (first last : ℕ) (hf : first ≤ last)
    (d : ℤ) (h : ℕ → ℤ) (hz : h first = 0) :
    hcUnrecord first last (hcRecord first last d h) = h := by
  funext r
  by_cases inside : first ≤ r ∧ r ≤ last
  · by_cases initial : r = first
    · subst r; simp [hcUnrecord, hf, hz]
    · have prev : first ≤ r-1 ∧ r-1 ≤ last := by omega
      have prevLast : r-1 ≠ last := by omega
      have step : r-1+1 = r := by omega
      simp [hcUnrecord, hcRecord, inside, initial, prev, prevLast, step]
  · simp [hcUnrecord, hcRecord, inside]

theorem hcRecord_unrecord (first last : ℕ) (hf : first ≤ last)
    (d : ℤ) (h : ℕ → ℤ) (he : h last = -d) :
    hcRecord first last d (hcUnrecord first last h) = h := by
  funext r
  by_cases inside : first ≤ r ∧ r ≤ last
  · by_cases finalCell : r = last
    · subst r; simp [hcRecord, hf, he]
    · have next : first ≤ r+1 ∧ r+1 ≤ last := by omega
      have nextFirst : r+1 ≠ first := by omega
      simp [hcRecord, hcUnrecord, inside, finalCell, next, nextFirst]
  · simp [hcRecord, hcUnrecord, inside]

end TableauFleet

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

/-! # Geometry, termination and distinguished-entry invariants of HC forward sliding -/

namespace TableauFleet

theorem hcSlideEdge_target {ι : Type*} [DecidableEq ι] (a b : ι) (hne : a ≠ b)
    (d : ℤ) (t : ι → ℤ) : hcSlideEdge a b hne d t b = t a := by
  simp [hcSlideEdge, Ne.symm hne]

theorem hcRightSupported (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .right) :
    hcRight c ∈ s := by
  by_contra bad
  have hr : hcRead s t (hcRight c) = none := by simp [hcRead, bad]
  rw [hr] at h
  cases hy : hcRead s t (hcDown c) with
  | none => simp [hy, hcForwardChoice] at h
  | some y =>
    by_cases csmall : t c < y <;> simp [hy, hcForwardChoice, csmall] at h

theorem hcDownSupported (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .down) :
    hcDown c ∈ s := by
  by_contra bad
  have hd : hcRead s t (hcDown c) = none := by simp [hcRead, bad]
  rw [hd] at h
  cases hx : hcRead s t (hcRight c) with
  | none => simp [hx, hcForwardChoice] at h
  | some x =>
    by_cases csmall : t c ≤ x <;> simp [hx, hcForwardChoice, csmall] at h

/-- For every amount of available fuel the distinguished entry remains in the
diagram and travels weakly southeast, without changing its integer value. -/
theorem hcWalk_preserves (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    let result := hcForwardWalk s fuel t c
    result.2 ∈ s ∧ c.1 ≤ result.2.1 ∧ c.2 ≤ result.2.2 ∧ result.1 result.2 = t c := by
  induction fuel generalizing t c with
  | zero => exact ⟨hc, le_rfl, le_rfl, rfl⟩
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simpa only [hcForwardWalk, ch] using
        (show c ∈ s ∧ c.1 ≤ c.1 ∧ c.2 ≤ c.2 ∧ t c = t c from ⟨hc, le_rfl, le_rfl, rfl⟩)
    | right =>
      simp only [hcForwardWalk, ch]
      obtain ⟨hm, hv, hh, hx⟩ := ih (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 t)
        (hcRight c) (hcRightSupported s t c ch)
      exact ⟨hm, hv, (Nat.le_succ c.2).trans hh,
        hx.trans (hcSlideEdge_target _ _ _ _ _)⟩
    | down =>
      simp only [hcForwardWalk, ch]
      obtain ⟨hm, hv, hh, hx⟩ := ih (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) t)
        (hcDown c) (hcDownSupported s t c ch)
      exact ⟨hm, (Nat.le_succ c.1).trans hv, hh,
        hx.trans (hcSlideEdge_target _ _ _ _ _)⟩

def hcSettled (s : Finset Cell) (result : HCGrid × Cell) : Prop :=
  hcForwardChoice (result.1 result.2)
    (hcRead s result.1 (hcRight result.2)) (hcRead s result.1 (hcDown result.2)) = .stop

/-- The forward loop stops on its order test before its explicit fuel bound.
This argument uses only strict growth of row plus column at each actual move. -/
theorem hcWalk_stops_of_room (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (c : Cell)
    (hc : c ∈ s) (room : s.sup hcRank < hcRank c + fuel) :
    hcSettled s (hcForwardWalk s fuel t c) := by
  induction fuel generalizing t c with
  | zero =>
    have ht : hcRank c ≤ s.sup hcRank := Finset.le_sup hc
    omega
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simp only [hcForwardWalk, ch, hcSettled]
    | right =>
      simp only [hcForwardWalk, ch]
      apply ih _ _ (hcRightSupported s t c ch)
      change s.sup hcRank < c.1 + (c.2 + 1) + n
      change s.sup hcRank < c.1 + c.2 + (n+1) at room
      omega
    | down =>
      simp only [hcForwardWalk, ch]
      apply ih _ _ (hcDownSupported s t c ch)
      change s.sup hcRank < c.1 + 1 + c.2 + n
      change s.sup hcRank < c.1 + c.2 + (n+1) at room
      omega

theorem hcWalk_stops (s : Finset Cell) (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    hcSettled s (hcForwardWalk s (hcFuel s) t c) := by
  apply hcWalk_stops_of_room _ _ _ _ hc
  unfold hcFuel
  omega

end TableauFleet

/-! # Bounds for the hook tabloid recorded by a southeast slide -/

namespace TableauFleet

theorem hcArm_rowLen (shape : YoungDiagram) (i j : ℕ) :
    hcArm shape.cells (i, j) = shape.rowLen i - (j + 1) := by
  have eq : (shape.cells.filter fun u => u.1 = i ∧ j < u.2) =
      (Finset.Ico (j + 1) (shape.rowLen i)).image (fun k => (i, k)) := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨h, rfl, hj⟩
      exact ⟨b, ⟨by omega, YoungDiagram.mem_iff_lt_rowLen.mp h⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hw⟩, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hw, rfl, by omega⟩
  unfold hcArm
  change (shape.cells.filter fun u => u.1 = i ∧ j < u.2).card = _
  rw [eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

theorem hcLeg_colLen (shape : YoungDiagram) (i j : ℕ) :
    hcLeg shape.cells (i, j) = shape.colLen j - (i + 1) := by
  have eq : (shape.cells.filter fun u => u.2 = j ∧ i < u.1) =
      (Finset.Ico (i + 1) (shape.colLen j)).image (fun k => (k, j)) := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨h, rfl, hi⟩
      exact ⟨a, ⟨by omega, YoungDiagram.mem_iff_lt_colLen.mp h⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hw⟩, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hw, rfl, by omega⟩
  unfold hcLeg
  change (shape.cells.filter fun u => u.2 = j ∧ i < u.1).card = _
  rw [eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

def HCHookAdmissible (shape : YoungDiagram) (h : HCGrid) : Prop :=
  ∀ c ∈ shape.cells, -(hcArm shape.cells c : ℤ) ≤ h c ∧ h c ≤ (hcLeg shape.cells c : ℤ)

theorem hcZero_admissible (shape : YoungDiagram) :
    HCHookAdmissible shape (fun _ => 0) := by
  intro c _
  change -(hcArm shape.cells c : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ hcLeg shape.cells c
  constructor <;> omega

theorem hcRecord_admissible (shape : YoungDiagram) (h : HCGrid)
    (i j u v : ℕ) (_hij : i ≤ u) (hjv : j ≤ v) (huv : (u,v) ∈ shape)
    (hbound : HCHookAdmissible shape h) :
    HCHookAdmissible shape (fun c => if c.2 = j then
      hcRecord i u ((v : ℤ) - j) (fun r => h (r,j)) c.1 else h c) := by
  rintro ⟨r,col⟩ hcell
  by_cases hj : col = j
  · subst col
    change -(hcArm shape.cells (r,j) : ℤ) ≤ (if j = j then _ else _) ∧
      (if j = j then _ else _) ≤ (hcLeg shape.cells (r,j) : ℤ)
    rw [if_pos (rfl : j = j)]
    by_cases hin : i ≤ r ∧ r ≤ u
    · by_cases he : r = u
      · subst r
        have wide : v < shape.rowLen u := YoungDiagram.mem_iff_lt_rowLen.mp huv
        rw [hcArm_rowLen, hcLeg_colLen]
        rw [hcRecord, if_pos hin, if_pos (rfl : u = u)]
        constructor <;> omega
      · have hm : (r+1,j) ∈ shape := shape.up_left_mem (by omega) hjv huv
        have more := hbound (r+1,j) hm
        have rlen := shape.rowLen_anti r (r+1) (by omega)
        have colLen : r+1 < shape.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hm
        have rowLen : j < shape.rowLen (r+1) := YoungDiagram.mem_iff_lt_rowLen.mp hm
        rw [hcArm_rowLen, hcLeg_colLen] at more ⊢
        rw [hcRecord, if_pos hin, if_neg he]
        change -(↑(shape.rowLen r - (j+1)) : ℤ) ≤ h (r+1,j) + 1 ∧
          h (r+1,j) + 1 ≤ (↑(shape.colLen j - (r+1)) : ℤ)
        constructor <;> omega
    · rw [hcRecord, if_neg hin]
      exact hbound (r,j) hcell
  · simpa only [hj, if_false] using hbound (r,col) hcell

/-- Every individual HC insertion preserves the true hook intervals. -/
theorem hcInsert_hook_admissible (shape : YoungDiagram) (t h : HCGrid) (c : Cell)
    (hc : c ∈ shape.cells) (hh : HCHookAdmissible shape h) :
    HCHookAdmissible shape (hcInsert shape.cells (t,h) c).2 := by
  obtain ⟨hm, hi, hj, _⟩ := hcWalk_preserves shape.cells (hcFuel shape.cells) t c hc
  exact hcRecord_admissible shape h c.1 c.2 _ _ hi hj hm hh

end TableauFleet

/-! # Content bounds preserved throughout the bounded hook–content algorithm -/

namespace TableauFleet

def hcFloor (c : Cell) : ℤ := 1 + (c.1 : ℤ) - c.2

def HCContentAdmissible (s : Finset Cell) (k : ℕ) (t : HCGrid) : Prop :=
  ∀ c ∈ s, hcFloor c ≤ t c ∧ t c ≤ (k : ℤ)

theorem hcForward_right_lt (s x : ℤ) (down : Option ℤ)
    (h : hcForwardChoice s (some x) down = .right) : x < s := by
  cases down with
  | none =>
    by_contra! hn
    simp [hcForwardChoice, hn] at h
  | some y =>
    by_contra! hn
    by_cases hy : s < y
    · simp [hcForwardChoice, hn, hy] at h
    · have bad : ¬ x + 1 < y := by omega
      simp [hcForwardChoice, hn, hy, bad] at h

theorem hcForward_down_le (s y : ℤ) (right : Option ℤ)
    (h : hcForwardChoice s right (some y) = .down) : y ≤ s := by
  cases right with
  | none =>
    by_contra! hn
    simp [hcForwardChoice, hn] at h
  | some x =>
    by_contra! hn
    by_cases hx : s ≤ x
    · simp [hcForwardChoice, hn, hx] at h
    · have small : x + 1 < y := by omega
      simp [hcForwardChoice, hn, hx, small] at h

private theorem hcRight_bounds {s : Finset Cell} {k : ℕ} {t : HCGrid} {c : Cell}
    (hc : c ∈ s) (hr : hcRight c ∈ s) (hlt : t (hcRight c) < t c)
    (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 t) := by
  have hp := hb c hc
  have hx := hb (hcRight c) hr
  have floorRight : hcFloor (hcRight c) = hcFloor c - 1 := by
    simp [hcFloor, hcRight]
    omega
  intro z hz
  by_cases he : z = c
  · subst z
    simp only [hcSlideEdge, Equiv.coe_fn_mk]
    omega
  by_cases he' : z = hcRight c
  · subst z
    rw [hcSlideEdge_target]
    omega
  · simpa [hcSlideEdge, he, he'] using hb z hz

private theorem hcDown_bounds {s : Finset Cell} {k : ℕ} {t : HCGrid} {c : Cell}
    (hc : c ∈ s) (hd : hcDown c ∈ s) (hle : t (hcDown c) ≤ t c)
    (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) t) := by
  have hp := hb c hc
  have hy := hb (hcDown c) hd
  have floorDown : hcFloor (hcDown c) = hcFloor c + 1 := by
    simp [hcFloor, hcDown]
    omega
  intro z hz
  by_cases he : z = c
  · subst z
    simp only [hcSlideEdge, Equiv.coe_fn_mk]
    omega
  by_cases he' : z = hcDown c
  · subst z
    rw [hcSlideEdge_target]
    omega
  · simpa [hcSlideEdge, he, he'] using hb z hz

/-- A forward slide preserves both integer bounds at every cell, even before
the order conditions of a semistandard tableau have been established. -/
theorem hcWalk_content_admissible (s : Finset Cell) (k fuel : ℕ) (t : HCGrid) (c : Cell)
    (hc : c ∈ s) (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcForwardWalk s fuel t c).1 := by
  induction fuel generalizing t c with
  | zero => exact hb
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simpa only [hcForwardWalk, ch] using hb
    | right =>
      have hr := hcRightSupported s t c ch
      have hx : hcRead s t (hcRight c) = some (t (hcRight c)) := if_pos hr
      have small := hcForward_right_lt _ _ _ (hx ▸ ch)
      simp only [hcForwardWalk, ch]
      exact ih _ _ hr (hcRight_bounds hc hr small hb)
    | down =>
      have hd := hcDownSupported s t c ch
      have hy : hcRead s t (hcDown c) = some (t (hcDown c)) := if_pos hd
      have small := hcForward_down_le _ _ _ (hy ▸ ch)
      simp only [hcForwardWalk, ch]
      exact ih _ _ hd (hcDown_bounds hc hd small hb)

theorem hcColumnOrder_mem {s : Finset Cell} {c : Cell} :
    c ∈ hcColumnOrder s ↔ c ∈ s := by
  rcases c with ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨col, _, row⟩ := List.mem_flatMap.mp h
    obtain ⟨r, enrolled, pair⟩ := List.mem_map.mp row
    have atCell : (r,col) ∈ s := of_decide_eq_true (List.mem_filter.mp enrolled).2
    exact pair ▸ atCell
  · intro h
    have hi : i ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) h
    have hj : j ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_map.mpr
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true h⟩, rfl⟩

/-- Both classes of true interval bounds survive the entire forward scan. -/
theorem hcForward_admissible (shape : YoungDiagram) (k : ℕ) (content : HCGrid)
    (hb : HCContentAdmissible shape.cells k content) :
    HCContentAdmissible shape.cells k (hcForward shape.cells content).1 ∧
      HCHookAdmissible shape (hcForward shape.cells content).2 := by
  have fold (cells : List Cell) (included : ∀ c ∈ cells, c ∈ shape.cells)
      (t h : HCGrid) (ht : HCContentAdmissible shape.cells k t)
      (hh : HCHookAdmissible shape h) :
      let out := cells.foldl (hcInsert shape.cells) (t,h)
      HCContentAdmissible shape.cells k out.1 ∧ HCHookAdmissible shape out.2 := by
    induction cells generalizing t h with
    | nil => exact ⟨ht,hh⟩
    | cons a tail ih =>
      have ha := included a (by simp)
      apply ih (fun c hc => included c (by simp [hc]))
      · exact hcWalk_content_admissible shape.cells k (hcFuel shape.cells) t a ha ht
      · exact hcInsert_hook_admissible shape t h a ha hh
  exact fold _ (fun _ hc => hcColumnOrder_mem.mp (List.mem_reverse.mp hc)) _ _ hb
    (hcZero_admissible shape)

end TableauFleet

/-!
# The local order invariant for bounded hook–content slides

Subtracting the row index from each integer entry turns weak rows and strict
columns into two weak inequalities. The hole is the sole vertex whose
outgoing edges may violate weak increase. At its incoming vertices the
replaced value must lie above every predecessor.
-/

namespace TableauFleet

def hcNormal (t : HCGrid) (c : Cell) : ℤ := t c - (c.1 : ℤ)

def hcEdge (a b : Cell) : Prop := b = hcRight a ∨ b = hcDown a

theorem hcEdge_ne {a b : Cell} (h : hcEdge a b) : a ≠ b := by
  rcases h with rfl | rfl
  · exact hc_ne_right _
  · exact hc_ne_down _

def HCOrderedExcept (active : Set Cell) (u : HCGrid) (hole : Cell) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, hcEdge a b → a ≠ hole → u a ≤ u b

def HCPredecessorBound (active : Set Cell) (u : HCGrid) (hole : Cell) : Prop :=
  ∀ a ∈ active, hcEdge a hole →
    (hcRight hole ∈ active → u a ≤ u (hcRight hole) + 1) ∧
    (hcDown hole ∈ active → u a ≤ u (hcDown hole))

def hcReplacePair (u : HCGrid) (a b : Cell) (x y : ℤ) (c : Cell) : ℤ :=
  if c = a then x else if c = b then y else u c

/-- All edges other than those leaving the new hole remain ordered after a
two-cell replacement satisfying the local comparison tests. -/
theorem hcOrdered_move {active : Set Cell} {u : HCGrid} {a b : Cell}
    (hne : a ≠ b) (hb : b ∈ active) (old : HCOrderedExcept active u a)
    (fill special : ℤ) (hfs : fill ≤ special) (hbs : u b ≤ special)
    (incoming : ∀ p ∈ active, hcEdge p a → u p ≤ fill)
    (outgoing : ∀ q ∈ active, hcEdge a q → q ≠ b → fill ≤ u q) :
    HCOrderedExcept active (hcReplacePair u a b fill special) b := by
  intro p hp q hq edge pn
  by_cases pa : p = a
  · subst p
    by_cases qb : q = b
    · subst q
      simpa [hcReplacePair, hne, Ne.symm hne] using hfs
    · have qa : q ≠ a := Ne.symm (hcEdge_ne edge)
      simpa [hcReplacePair, qa, qb] using outgoing q hq edge qb
  by_cases qa : q = a
  · subst q
    simpa [hcReplacePair, pa, pn] using incoming p hp edge
  by_cases qb : q = b
  · subst q
    have pBelow := old p hp b hb edge pa
    simpa [hcReplacePair, pa, pn, Ne.symm hne] using pBelow.trans hbs
  · simpa [hcReplacePair, pa, pn, qa, qb] using old p hp q hq edge pa

/-- The two upcoming comparison bounds depend only on the last inserted
value and the two successors of the new hole. -/
theorem hcPredecessor_move {active : Set Cell} {u : HCGrid} {a b : Cell}
    (step : hcEdge a b) (hb : b ∈ active) (old : HCOrderedExcept active u a)
    (fill special : ℤ) (hbf : u b ≤ fill)
    (hr : hcRight b ∈ active → fill ≤ u (hcRight b) + 1)
    (hd : hcDown b ∈ active → fill ≤ u (hcDown b)) :
    HCPredecessorBound active (hcReplacePair u a b fill special) b := by
  have rankStep : hcRank a + 1 = hcRank b := by
    rcases step with rfl | rfl <;> simp [hcRank, hcRight, hcDown] <;> omega
  have ra : hcRight b ≠ a := by
    intro h
    have := congrArg hcRank h
    simp [hcRank, hcRight] at *
    omega
  have da : hcDown b ≠ a := by
    intro h
    have := congrArg hcRank h
    simp [hcRank, hcDown] at *
    omega
  have rb := Ne.symm (hc_ne_right b)
  have db := Ne.symm (hc_ne_down b)
  intro p hp edge
  have pb := hcEdge_ne edge
  have hpBound : hcReplacePair u a b fill special p ≤ fill := by
    by_cases pa : p = a
    · simp [hcReplacePair, pa]
    · simpa [hcReplacePair, pa, pb] using (old p hp b hb edge pa).trans hbf
  constructor
  · intro hr'
    simpa [hcReplacePair, ra, rb] using hpBound.trans (hr hr')
  · intro hd'
    simpa [hcReplacePair, da, db] using hpBound.trans (hd hd')

theorem hcRight_normal (t : HCGrid) (a : Cell) :
    hcNormal (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t) =
      hcReplacePair (hcNormal t) a (hcRight a) (hcNormal t (hcRight a) + 1) (hcNormal t a) := by
  funext c
  by_cases ha : c = a
  · subst c
    simp [hcNormal, hcSlideEdge, hcReplacePair, hcRight]
    omega
  by_cases hb : c = hcRight a
  · subst c
    have ne : (a.1,a.2+1) ≠ a := ha
    simp [hcNormal, hcSlideEdge, hcReplacePair, ne, hcRight]
  · simp [hcNormal, hcSlideEdge, hcReplacePair, ha, hb]

theorem hcDown_normal (t : HCGrid) (a : Cell) :
    hcNormal (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t) =
      hcReplacePair (hcNormal t) a (hcDown a) (hcNormal t (hcDown a)) (hcNormal t a - 1) := by
  funext c
  by_cases ha : c = a
  · subst c
    simp [hcNormal, hcSlideEdge, hcReplacePair, hcDown]
    omega
  by_cases hb : c = hcDown a
  · subst c
    have ne : (a.1+1,a.2) ≠ a := ha
    simp [hcNormal, hcSlideEdge, hcReplacePair, ne, hcDown]
    omega
  · simp [hcNormal, hcSlideEdge, hcReplacePair, ha, hb]

end TableauFleet

/-! # The two directional steps of a forward slide preserve the hole invariant -/

namespace TableauFleet

structure HCActiveRegion (s : Finset Cell) (active : Set Cell) : Prop where
  subset : ∀ c ∈ active, c ∈ s
  next : ∀ a ∈ active, ∀ b ∈ s, hcEdge a b → b ∈ active
  southwest : ∀ a, hcDown (hcRight a) ∈ s → hcDown a ∈ s

private theorem hcRightCompare (v x y : ℤ)
    (h : hcForwardChoice v (some x) (some y) = .right) : x + 1 < y := by
  by_contra bad
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, bad] at h

private theorem hcDownCompare (v x y : ℤ)
    (h : hcForwardChoice v (some x) (some y) = .down) : y ≤ x + 1 := by
  by_contra! bad
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, bad] at h

theorem hcAdvance_right {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a)
    (ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .right) :
    let v := hcNormal (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t)
    HCOrderedExcept active v (hcRight a) ∧ HCPredecessorBound active v (hcRight a) := by
  have hr := hcRightSupported s t a ch
  have ar := R.next a ha _ hr (Or.inl rfl)
  have readR : hcRead s t (hcRight a) = some (t (hcRight a)) := if_pos hr
  have orderX := hcForward_right_lt (t a) (t (hcRight a)) (hcRead s t (hcDown a)) (readR ▸ ch)
  have hfs : hcNormal t (hcRight a) + 1 ≤ hcNormal t a := by
    change t (hcRight a) - (a.1 : ℤ) + 1 ≤ t a - (a.1 : ℤ)
    omega
  have other (hd : hcDown a ∈ active) : hcNormal t (hcRight a) + 1 ≤ hcNormal t (hcDown a) := by
    have readD : hcRead s t (hcDown a) = some (t (hcDown a)) := if_pos (R.subset _ hd)
    have compare := hcRightCompare _ _ _ (readD ▸ readR ▸ ch)
    change t (hcRight a) - (a.1 : ℤ) + 1 ≤ t (hcDown a) - ((a.1 + 1 : ℕ) : ℤ)
    omega
  dsimp only
  rw [hcRight_normal]
  constructor
  · apply hcOrdered_move (hc_ne_right a) ar ord _ _ hfs (by omega)
    · intro p hp edge
      exact (pred p hp edge).1 ar
    · intro q hq edge neq
      rcases edge with he | he
      · exact False.elim (neq he)
      · subst q; exact other hq
  · apply hcPredecessor_move (Or.inl rfl) ar ord _ _ (by omega)
    · intro hh
      have o := ord _ ar _ hh (Or.inl rfl) (hc_ne_right a).symm
      omega
    · intro hh
      have downS := R.southwest a (R.subset _ hh)
      have downA := R.next a ha _ downS (Or.inr rfl)
      have side := ord (hcDown a) downA (hcDown (hcRight a)) hh
        (Or.inl rfl) (hc_ne_down a).symm
      exact (other downA).trans side

theorem hcAdvance_down {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a)
    (ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .down) :
    let v := hcNormal (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t)
    HCOrderedExcept active v (hcDown a) ∧ HCPredecessorBound active v (hcDown a) := by
  have hd := hcDownSupported s t a ch
  have ad := R.next a ha _ hd (Or.inr rfl)
  have readD : hcRead s t (hcDown a) = some (t (hcDown a)) := if_pos hd
  have orderY := hcForward_down_le (t a) (t (hcDown a)) (hcRead s t (hcRight a)) (readD ▸ ch)
  have hfs : hcNormal t (hcDown a) ≤ hcNormal t a - 1 := by
    change t (hcDown a) - ((a.1 + 1 : ℕ) : ℤ) ≤ t a - (a.1 : ℤ) - 1
    omega
  have other (hr : hcRight a ∈ active) : hcNormal t (hcDown a) ≤ hcNormal t (hcRight a) := by
    have readR : hcRead s t (hcRight a) = some (t (hcRight a)) := if_pos (R.subset _ hr)
    have compare := hcDownCompare _ _ _ (readR ▸ readD ▸ ch)
    change t (hcDown a) - ((a.1+1 : ℕ) : ℤ) ≤ t (hcRight a) - (a.1 : ℤ)
    omega
  dsimp only
  rw [hcDown_normal]
  constructor
  · apply hcOrdered_move (hc_ne_down a) ad ord _ _ hfs hfs
    · intro p hp edge; exact (pred p hp edge).2 ad
    · intro q hq edge neq
      rcases edge with he | he
      · subst q; exact other hq
      · exact False.elim (neq he)
  · apply hcPredecessor_move (Or.inr rfl) ad ord _ _ (le_refl _)
    · intro hh
      have o := ord _ ad _ hh (Or.inl rfl) (hc_ne_down a).symm
      omega
    · intro hh
      exact ord _ ad _ hh (Or.inr rfl) (hc_ne_down a).symm

end TableauFleet

/-! # An HC insertion makes the whole active southeast region semistandard -/

namespace TableauFleet

def HCOrdered (active : Set Cell) (u : HCGrid) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, hcEdge a b → u a ≤ u b

theorem hcWalk_order_except {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (fuel : ℕ) (t : HCGrid) (a : Cell)
    (ha : a ∈ active) (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    let out := hcForwardWalk s fuel t a
    out.2 ∈ active ∧ HCOrderedExcept active (hcNormal out.1) out.2 ∧
      HCPredecessorBound active (hcNormal out.1) out.2 := by
  induction fuel generalizing t a with
  | zero => exact ⟨ha, ord, pred⟩
  | succ n ih =>
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop =>
      simpa only [hcForwardWalk, ch] using
        (show a ∈ active ∧ HCOrderedExcept active (hcNormal t) a ∧
          HCPredecessorBound active (hcNormal t) a from ⟨ha, ord, pred⟩)
    | right =>
      have hs := hcRightSupported s t a ch
      obtain ⟨o,p⟩ := hcAdvance_right R t a ha ord pred ch
      simp only [hcForwardWalk, ch]
      exact ih _ _ (R.next a ha _ hs (Or.inl rfl)) o p
    | down =>
      have hs := hcDownSupported s t a ch
      obtain ⟨o,p⟩ := hcAdvance_down R t a ha ord pred ch
      simp only [hcForwardWalk, ch]
      exact ih _ _ (R.next a ha _ hs (Or.inr rfl)) o p

private theorem hcStop_right (v x : ℤ) (down : Option ℤ)
    (h : hcForwardChoice v (some x) down = .stop) : v ≤ x := by
  by_contra! bad
  cases down with
  | none => simp [hcForwardChoice, not_le.mpr bad] at h
  | some y =>
    by_cases pick : x + 1 < y <;> simp [hcForwardChoice, not_le.mpr bad, pick] at h

private theorem hcStop_down (v y : ℤ) (right : Option ℤ)
    (h : hcForwardChoice v right (some y) = .stop) : v < y := by
  by_contra! bad
  cases right with
  | none => simp [hcForwardChoice, not_lt.mpr bad] at h
  | some x =>
    by_cases pick : x + 1 < y <;> simp [hcForwardChoice, not_lt.mpr bad, pick] at h

theorem hcWalk_ordered {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active) (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    HCOrdered active (hcNormal (hcForwardWalk s (hcFuel s) t a).1) := by
  let out := hcForwardWalk s (hcFuel s) t a
  obtain ⟨_, ho, _⟩ := hcWalk_order_except R (hcFuel s) t a ha ord pred
  have stop := hcWalk_stops s t a (R.subset a ha)
  change hcForwardChoice (out.1 out.2) (hcRead s out.1 (hcRight out.2))
    (hcRead s out.1 (hcDown out.2)) = .stop at stop
  intro p hp q hq edge
  by_cases he : p = out.2
  · subst p
    rcases edge with rfl | rfl
    · have rd : hcRead s out.1 (hcRight out.2) = some (out.1 (hcRight out.2)) := if_pos (R.subset _ hq)
      have hu := hcStop_right _ _ _ (by simpa only [rd] using stop)
      change out.1 out.2 - (out.2.1 : ℤ) ≤ out.1 (hcRight out.2) - (out.2.1 : ℤ)
      omega
    · have rd : hcRead s out.1 (hcDown out.2) = some (out.1 (hcDown out.2)) := if_pos (R.subset _ hq)
      have hu := hcStop_down _ _ _ (by simpa only [rd] using stop)
      change out.1 out.2 - (out.2.1 : ℤ) ≤ out.1 (hcDown out.2) - ((out.2.1 + 1 : ℕ) : ℤ)
      omega
  · exact ho p hp q hq edge he

/-- Column-major order, with row number breaking ties. -/
def hcBefore (a b : Cell) : Prop := a.2 < b.2 ∨ a.2 = b.2 ∧ a.1 < b.1

theorem hcBefore_asymm {a b : Cell} (h : hcBefore a b) : ¬ hcBefore b a := by
  unfold hcBefore at *
  omega

theorem hcEdge_before {a b : Cell} (edge : hcEdge a b) : hcBefore a b := by
  rcases edge with rfl | rfl <;> simp [hcBefore, hcRight, hcDown]

theorem hcColumnOrder_pairwise (s : Finset Cell) :
    (hcColumnOrder s).Pairwise hcBefore := by
  unfold hcColumnOrder
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    exact ((List.pairwise_lt_range.filter _)).imp (fun h => Or.inr ⟨rfl,h⟩)
  · apply List.pairwise_lt_range.imp
    intro i j hij x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact Or.inl hij

private theorem hcScan_sortedSuffix (shape : YoungDiagram) (t h : HCGrid) (cells : List Cell)
    (hs : cells.Pairwise hcBefore) (incl : ∀ a ∈ cells, a ∈ shape.cells)
    (closed : ∀ a ∈ cells, ∀ b ∈ shape.cells, hcEdge a b → b ∈ cells) :
    HCOrdered {c | c ∈ cells}
      (hcNormal (cells.foldr (fun c st => hcInsert shape.cells st c) (t,h)).1) := by
  induction cells with
  | nil => simp [HCOrdered]
  | cons a tail ih =>
    obtain ⟨ahead, tailSort⟩ := List.pairwise_cons.mp hs
    have tailClosed (p : Cell) (hp : p ∈ tail) (q : Cell) (hq : q ∈ shape.cells)
        (e : hcEdge p q) : q ∈ tail := by
      have m := closed p (by simp [hp]) q hq e
      rcases List.mem_cons.mp m with rfl | hq'
      · exact False.elim ((hcBefore_asymm (ahead p hp)) (hcEdge_before e))
      · exact hq'
    let state := tail.foldr (fun c st => hcInsert shape.cells st c) (t,h)
    have prev := ih tailSort (fun x hx => incl x (by simp [hx])) tailClosed
    let active : Set Cell := {c | c ∈ a :: tail}
    have R : HCActiveRegion shape.cells active := {
      subset := incl
      next := closed
      southwest := fun p hm => shape.up_left_mem (le_refl _) (Nat.le_succ p.2) hm }
    have ord : HCOrderedExcept active (hcNormal state.1) a := by
      intro p hp q hq e pn
      have pt : p ∈ tail := (List.mem_cons.mp hp).resolve_left pn
      exact prev p pt q (tailClosed p pt q (incl q hq) e) e
    have pred : HCPredecessorBound active (hcNormal state.1) a := by
      intro p hp e
      rcases List.mem_cons.mp hp with rfl | pt
      · exact False.elim (hcEdge_ne e rfl)
      · exact False.elim ((hcBefore_asymm (ahead p pt)) (hcEdge_before e))
    exact hcWalk_ordered R state.1 a (by simp [active]) ord pred

theorem hcForward_ordered (shape : YoungDiagram) (t : HCGrid) :
    HCOrdered (↑shape.cells : Set Cell) (hcNormal (hcForward shape.cells t).1) := by
  let cells := hcColumnOrder shape.cells
  have incl : ∀ c ∈ cells, c ∈ shape.cells := fun _ h => hcColumnOrder_mem.mp h
  have closed : ∀ a ∈ cells, ∀ b ∈ shape.cells, hcEdge a b → b ∈ cells :=
    fun _ _ _ hb _ => hcColumnOrder_mem.mpr hb
  have sorted := hcScan_sortedSuffix shape t (fun _ => 0) cells
    (hcColumnOrder_pairwise _) incl closed
  intro a ha b hb edge
  have h := sorted a (hcColumnOrder_mem.mpr ha) b (hcColumnOrder_mem.mpr hb) edge
  simpa only [hcForward, List.foldl_reverse, cells] using h

end TableauFleet

/-! # Signed-grid interface for both directions of bounded hook–content sliding -/

namespace TableauFleet

def hcContentGrid {shape : YoungDiagram} {k : ℕ}
    (content : HCSignedContent k shape.cells) (c : Cell) : ℤ :=
  if hc : c ∈ shape.cells then (content ⟨c,hc⟩).val else 1

def hcHookGrid {shape : YoungDiagram} (hook : HCSignedHook shape.cells) (c : Cell) : ℤ :=
  if hc : c ∈ shape.cells then (hook ⟨c,hc⟩).val else 0

def hcTableauGrid {shape : YoungDiagram} {k : ℕ} (t : HCTableau shape k) (c : Cell) : ℤ :=
  t.entry c.1 c.2

/-- Both coordinates of the actual algorithms, including their behavior
off the shape and the hook reset in the inverse direction. -/
structure HCTraceEquiv (shape : YoungDiagram) (k : ℕ) where
  equiv : HCSignedContent k shape.cells ≃ HCTableau shape k × HCSignedHook shape.cells
  forward : ∀ content, hcForward shape.cells (hcContentGrid content) =
    (hcTableauGrid (equiv content).1, hcHookGrid (equiv content).2)
  backward : ∀ (t : HCTableau shape k) (hook : HCSignedHook shape.cells),
    hcBackward shape.cells (hcTableauGrid t) (hcHookGrid hook) =
      some (hcContentGrid (equiv.symm (t,hook)), fun _ => 0)

end TableauFleet

/-! # Typed bounded-tableau and hook output of the actual forward scan -/

namespace TableauFleet

private theorem hcRow_le (shape : YoungDiagram) (u : HCGrid)
    (ord : HCOrdered (↑shape.cells : Set Cell) u) (i j₁ j₂ : ℕ)
    (hj : j₁ ≤ j₂) (hc : (i,j₂) ∈ shape.cells) : u (i,j₁) ≤ u (i,j₂) := by
  revert hc
  induction j₂, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hc
    have prev : (i,k) ∈ shape.cells := shape.up_left_mem (le_refl _) (Nat.le_succ _) hc
    exact (ih prev).trans (ord _ prev _ hc (Or.inl rfl))

private theorem hcCol_le (shape : YoungDiagram) (u : HCGrid)
    (ord : HCOrdered (↑shape.cells : Set Cell) u) (i₁ i₂ j : ℕ)
    (hi : i₁ ≤ i₂) (hc : (i₂,j) ∈ shape.cells) : u (i₁,j) ≤ u (i₂,j) := by
  revert hc
  induction i₂, hi using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hc
    have prev : (k,j) ∈ shape.cells := shape.up_left_mem (Nat.le_succ _) (le_refl _) hc
    exact (ih prev).trans (ord _ prev _ hc (Or.inr rfl))

theorem hcInput_content_admissible {shape : YoungDiagram} {k : ℕ}
    (c : HCSignedContent k shape.cells) : HCContentAdmissible shape.cells k (hcContentGrid c) := by
  intro x hx
  simpa [hcContentGrid, hx, hcFloor] using (c ⟨x,hx⟩).property

/-- The output is an actual registered finite-alphabet tableau (in one-based
coordinates) paired with an actual hook tabloid. -/
def hcForwardTyped {shape : YoungDiagram} {k : ℕ} (c : HCSignedContent k shape.cells) :
    HCTableau shape k × HCSignedHook shape.cells := by
  let final := hcForward shape.cells (hcContentGrid c)
  let t := final.1
  have ord : HCOrdered (↑shape.cells : Set Cell) (hcNormal t) := hcForward_ordered _ _
  have bounds := hcForward_admissible shape k (hcContentGrid c) (hcInput_content_admissible c)
  have hb := bounds.1
  have hh := bounds.2
  change HCContentAdmissible shape.cells k t at hb
  change HCHookAdmissible shape final.2 at hh
  refine ⟨{
    entry i j := if (i,j) ∈ shape.cells then t (i,j) else 1
    positive := ?_
    bounded := ?_
    rows := ?_
    cols := ?_
    outside := ?_
  }, fun x => ⟨final.2 x.val, hh x.val x.property⟩⟩
  · intro i j
    by_cases mem : (i,j) ∈ shape.cells
    · have first : (i,0) ∈ shape.cells := shape.up_left_mem (le_refl _) (Nat.zero_le _) mem
      have lb := (hb (i,0) first).1
      have mono := hcRow_le shape (hcNormal t) ord i 0 j (Nat.zero_le _) mem
      change t (i,0) - (i : ℤ) ≤ t (i,j) - (i : ℤ) at mono
      change 1 + (i : ℤ) - (0 : ℕ) ≤ t (i,0) at lb
      simp only [if_pos mem]
      omega
    · simp [mem]
  · intro i j h
    change (i,j) ∈ shape.cells at h
    simpa [h] using (hb (i,j) h).2
  · intro i j₁ j₂ hj hm
    change (i,j₂) ∈ shape.cells at hm
    have hn : (i,j₁) ∈ shape.cells := shape.up_left_mem (le_refl _) hj.le hm
    have mono := hcRow_le shape (hcNormal t) ord i j₁ j₂ hj.le hm
    change t (i,j₁) - (i : ℤ) ≤ t (i,j₂) - (i : ℤ) at mono
    simp only [if_pos hm, if_pos hn]
    omega
  · intro i₁ i₂ j hi hm
    change (i₂,j) ∈ shape.cells at hm
    have hn : (i₁,j) ∈ shape.cells := shape.up_left_mem hi.le (le_refl _) hm
    have mono := hcCol_le shape (hcNormal t) ord i₁ i₂ j hi.le hm
    change t (i₁,j) - (i₁ : ℤ) ≤ t (i₂,j) - (i₂ : ℤ) at mono
    simp only [if_pos hm, if_pos hn]
    omega
  · intro i j hm
    change (i,j) ∉ shape.cells at hm
    simp [hm]

end TableauFleet

namespace TableauFleet

/-- Change only the off-diagram values of a grid. -/
def gridPad (s : Finset Cell) (outside t : HCGrid) (c : Cell) : ℤ :=
  if c ∈ s then t c else outside c

theorem hcRead_gridPad (s : Finset Cell) (outside t : HCGrid) (c : Cell) :
    hcRead s (gridPad s outside t) c = hcRead s t c := by
  by_cases hc : c ∈ s <;> simp [hcRead, gridPad, hc]

theorem hcSlideEdge_gridPad (s : Finset Cell) (outside t : HCGrid) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (d : ℤ) :
    hcSlideEdge a b hab d (gridPad s outside t) = gridPad s outside (hcSlideEdge a b hab d t) := by
  funext i
  by_cases hi : i ∈ s
  · simp [gridPad, hcSlideEdge, hi, ha, hb]
  · have hia : i ≠ a := fun he => hi (he ▸ ha)
    have hib : i ≠ b := fun he => hi (he ▸ hb)
    simp [gridPad, hcSlideEdge, hi, hia, hib]

theorem forwardChoice_right_mem (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .right) :
    hcRight c ∈ s := by
  by_contra hn
  rw [show hcRead s t (hcRight c) = none by simp [hcRead, hn]] at h
  cases v : hcRead s t (hcDown c) with
  | none => simp [v, hcForwardChoice] at h
  | some y => by_cases hh : t c < y <;> simp [v, hcForwardChoice, hh] at h

theorem forwardChoice_down_mem (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .down) :
    hcDown c ∈ s := by
  by_contra hn
  rw [show hcRead s t (hcDown c) = none by simp [hcRead, hn]] at h
  cases v : hcRead s t (hcRight c) with
  | none => simp [v, hcForwardChoice] at h
  | some y => by_cases hh : t c ≤ y <;> simp [v, hcForwardChoice, hh] at h

theorem hcForwardWalk_gridPad (s : Finset Cell) (outside : HCGrid) (fuel : ℕ)
    (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    hcForwardWalk s fuel (gridPad s outside t) c =
      ((gridPad s outside (hcForwardWalk s fuel t c).1), (hcForwardWalk s fuel t c).2) := by
  induction fuel generalizing t c with
  | zero => rfl
  | succ fuel ih =>
    rw [hcForwardWalk, hcForwardWalk]
    simp only [hcRead_gridPad, show gridPad s outside t c = t c by simp [gridPad, hc]]
    cases h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => rfl
    | right =>
      have hr := forwardChoice_right_mem s t c h
      rw [hcSlideEdge_gridPad s outside t c (hcRight c) hc hr (hc_ne_right c) 1]
      exact ih _ _ hr
    | down =>
      have hd := forwardChoice_down_mem s t c h
      rw [hcSlideEdge_gridPad s outside t c (hcDown c) hc hd (hc_ne_down c) (-1)]
      exact ih _ _ hd

def gridPadState (s : Finset Cell) (outside : HCGrid) (state : HCGrid × HCGrid) :=
  (gridPad s outside state.1, state.2)

theorem hcInsert_gridPad (s : Finset Cell) (outside : HCGrid) (st : HCGrid × HCGrid)
    (pivot : Cell) (hp : pivot ∈ s) :
    hcInsert s (gridPadState s outside st) pivot = gridPadState s outside (hcInsert s st pivot) := by
  unfold gridPadState hcInsert
  dsimp only
  rw [hcForwardWalk_gridPad s outside (hcFuel s) st.1 pivot hp]

theorem hcInsert_fold_gridPad (s : Finset Cell) (outside : HCGrid)
    (pivots : List Cell) (hp : ∀ c ∈ pivots, c ∈ s) (st : HCGrid × HCGrid) :
    pivots.foldl (hcInsert s) (gridPadState s outside st) =
      gridPadState s outside (pivots.foldl (hcInsert s) st) := by
  induction pivots generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, hcInsert_gridPad s outside st p (hp p (by simp))]
    exact ih (fun i hi => hp i (by simp [hi])) _

theorem hcForward_gridPad (s : Finset Cell) (outside t : HCGrid) :
    hcForward s (gridPad s outside t) = gridPadState s outside (hcForward s t) := by
  apply hcInsert_fold_gridPad s outside (hcColumnOrder s).reverse _ (t, fun _ => 0)
  intro c hc
  exact hcColumnOrder_mem.mp (List.mem_reverse.mp hc)

end TableauFleet

namespace TableauFleet

/-- The lower-left rectangle supplied by the Young property contains at
least as many cells as the number of vertices on a shortest monotone path. -/
theorem hcRank_succ_le_card {μ : YoungDiagram} {c : Cell} (h : c ∈ μ) :
    hcRank c + 1 ≤ μ.cells.card := by
  obtain ⟨i,j⟩ := c
  let box := (Finset.range (i+1)).product (Finset.range (j+1))
  have sub : box ⊆ μ.cells := by
    rintro ⟨r,k⟩ hz
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp hz
    exact μ.up_left_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h
  have hb := Finset.card_le_card sub
  have hc : box.card = (i+1)*(j+1) := by
    calc
      box.card = (Finset.range (i+1)).card * (Finset.range (j+1)).card := Finset.card_product _ _
      _ = _ := by simp
  rw [hc] at hb
  change i+j+1 ≤ μ.cells.card
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hb
  omega

/-- Reverse-slide direction with the same protected left boundary as HC*. -/
def hcBackDir (s : Finset Cell) (t : HCGrid) (pivot c : Cell) : HCDirection :=
  hcBackwardChoice
    (if pivot.2 < c.2 then hcRead s t (c.1,c.2-1) else none)
    (if 0 < c.1 then hcRead s t (c.1-1,c.2) else none)

theorem hcBackDir_left {s : Finset Cell} {t : HCGrid} {p c : Cell}
    (h : hcBackDir s t p c = .right) : p.2 < c.2 := by
  by_contra hn
  simp only [hcBackDir, if_neg hn] at h
  cases he : (if 0 < c.1 then hcRead s t (c.1-1,c.2) else none) <;>
    simp [he, hcBackwardChoice] at h

theorem hcBackDir_up {s : Finset Cell} {t : HCGrid} {p c : Cell}
    (h : hcBackDir s t p c = .down) : 0 < c.1 := by
  by_contra hn
  simp only [hcBackDir, if_neg hn] at h
  cases he : (if p.2 < c.2 then hcRead s t (c.1,c.2-1) else none) <;>
    simp [he, hcBackwardChoice] at h

private theorem hcBackDir_advances {μ : YoungDiagram} {t : HCGrid} {p c : Cell}
    (hc : c ∈ μ) (hj : p.2 ≤ c.2) (hi : p.1 ≤ c.1) (hne : c ≠ p) :
    hcBackDir μ.cells t p c ≠ .stop := by
  have left : (c.1,c.2-1) ∈ μ.cells := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc
  have up : (c.1-1,c.2) ∈ μ.cells := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
  have readLeft : hcRead μ.cells t (c.1,c.2-1) = some (t (c.1,c.2-1)) := if_pos left
  have readUp : hcRead μ.cells t (c.1-1,c.2) = some (t (c.1-1,c.2)) := if_pos up
  by_cases col : p.2 < c.2
  · by_cases row : 0 < c.1
    · simp only [hcBackDir, if_pos col, if_pos row, readLeft, readUp, hcBackwardChoice]
      split <;> decide
    · simp [hcBackDir,col,row,readLeft,hcBackwardChoice]
  · have eqc : c.2 = p.2 := by omega
    have row : 0 < c.1 := by
      by_contra h
      apply hne
      exact Prod.ext (by omega) eqc
    simp [hcBackDir,col,row,readUp,hcBackwardChoice]

/-- A reverse path may move to smaller columns. If it is sitting on a
column's lower row bound, it must move left or finish. This is the barrier
condition used after a previous reverse slide. -/
structure HCBackBarrier (μ : YoungDiagram) (t : HCGrid) (pivot : Cell)
    (maxCol : ℕ) (floor : ℕ → ℕ) : Prop where
  mono : Monotone floor
  base : floor pivot.2 = pivot.1
  no_up : ∀ c ∈ μ, pivot.2 ≤ c.2 → c.2 ≤ maxCol → c.1 = floor c.2 →
    c ≠ pivot → hcBackDir μ.cells t pivot c ≠ .down

/-- Enforce the barrier on the actual optional reverse algorithm, proving
that it succeeds and that every vertex stays on its permitted side. -/
theorem hcBackPath_in_barrier {μ : YoungDiagram} {t : HCGrid} {pivot : Cell}
    {maxCol : ℕ} {floor : ℕ → ℕ} (bar : HCBackBarrier μ t pivot maxCol floor)
    (fuel : ℕ) (start : Cell) (hc : start ∈ μ)
    (lo : pivot.2 ≤ start.2) (hi : start.2 ≤ maxCol) (hr : floor start.2 ≤ start.1)
    (room : hcRank start ≤ fuel) :
    ∃ path, hcBackPath μ.cells t pivot fuel start = some path ∧
      ∀ c ∈ path, c ∈ μ ∧ pivot.2 ≤ c.2 ∧ c.2 ≤ maxCol ∧ floor c.2 ≤ c.1 := by
  induction fuel generalizing start with
  | zero =>
    have hp : pivot.1 ≤ start.1 := bar.base ▸ ((bar.mono lo).trans hr)
    have rank : start.1 + start.2 ≤ 0 := room
    have hit : start = pivot := Prod.ext (by omega) (by omega)
    refine ⟨[start],by simp [hcBackPath,hit],?_⟩
    intro c hm
    have : c = start := List.mem_singleton.mp hm
    subst c
    exact ⟨hc,lo,hi,hr⟩
  | succ n ih =>
    by_cases hit : start = pivot
    · refine ⟨[start],by simp [hcBackPath,hit],?_⟩
      intro c hm
      have : c = start := List.mem_singleton.mp hm
      subst c
      exact ⟨hc,lo,hi,hr⟩
    have hp : pivot.1 ≤ start.1 := bar.base ▸ ((bar.mono lo).trans hr)
    have good : ¬ (start.1 < pivot.1 ∨ start.2 < pivot.2) := by omega
    have rank : start.1+start.2 ≤ n+1 := room
    cases dir : hcBackDir μ.cells t pivot start with
    | stop => exact ((hcBackDir_advances hc lo hp hit) dir).elim
    | right =>
      have step := hcBackDir_left dir
      let b : Cell := (start.1,start.2-1)
      have hb : b ∈ μ := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc
      have blo : pivot.2 ≤ b.2 := by dsimp [b]; omega
      have dec : b.2 ≤ start.2 := Nat.sub_le _ _
      have br : floor b.2 ≤ b.1 := (bar.mono dec).trans hr
      have room' : hcRank b ≤ n := by dsimp [hcRank,b]; omega
      obtain ⟨tail,ht,hw⟩ := ih b hb blo (dec.trans hi) br room'
      refine ⟨start :: tail,?_,?_⟩
      · unfold hcBackDir at dir
        change hcBackPath μ.cells t pivot n (start.1,start.2-1) = some tail at ht
        simp only [hcBackPath,if_neg hit,if_neg good,dir,ht,Option.map_some]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hc,lo,hi,hr⟩
        · exact hw z hz
    | down =>
      have step := hcBackDir_up dir
      have strict : floor start.2 < start.1 := by
        by_contra hn
        exact (bar.no_up start hc lo hi (by omega) hit) dir
      let b : Cell := (start.1-1,start.2)
      have hb : b ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
      have br : floor b.2 ≤ b.1 := by dsimp [b]; omega
      have room' : hcRank b ≤ n := by dsimp [hcRank,b]; omega
      obtain ⟨tail,ht,hw⟩ := ih b hb lo hi br room'
      refine ⟨start :: tail,?_,?_⟩
      · unfold hcBackDir at dir
        change hcBackPath μ.cells t pivot n (start.1-1,start.2) = some tail at ht
        simp only [hcBackPath,if_neg hit,if_neg good,dir,ht,Option.map_some]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hc,lo,hi,hr⟩
        · exact hw z hz

/-- Every in-shape candidate weakly to the right of a top-row pivot has a
successful reverse path, with the exact fuel used by hcPickPath. -/
theorem hcBackPath_firstRow {μ : YoungDiagram} (t : HCGrid) (j : ℕ) (start : Cell)
    (hc : start ∈ μ) (hj : j ≤ start.2) :
    ∃ path, hcBackPath μ.cells t (0,j) (μ.cells.card + 1) start = some path := by
  have bar : HCBackBarrier μ t (0,j) start.2 (fun _ => 0) :=
    ⟨fun _ _ _ => le_rfl,rfl,by
      intro c _ _ _ he _ dir
      have h := hcBackDir_up dir
      omega⟩
  have bound := hcRank_succ_le_card hc
  obtain ⟨path,hs,_⟩ := hcBackPath_in_barrier bar (μ.cells.card+1) start hc hj le_rfl
    (Nat.zero_le _) (by omega)
  exact ⟨path,hs⟩

end TableauFleet

namespace TableauFleet

/-- Vertices of a backward slide, recorded from the marked cell to the pivot. -/
inductive HCBackTrace (p : Cell) : Cell → List Cell → Prop
  | done : HCBackTrace p p [p]
  | step {a b : Cell} {xs : List Cell} (edge : a = hcRight b ∨ a = hcDown b)
      (tail : HCBackTrace p b xs) : HCBackTrace p a (a :: xs)

theorem HCBackTrace.head {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs) :
    ∃ tail, xs = a :: tail := by
  cases h <;> exact ⟨_,rfl⟩

theorem HCBackTrace.le_start {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs)
    (c : Cell) (hc : c ∈ xs) : c.1 ≤ a.1 ∧ c.2 ≤ a.2 := by
  induction h with
  | done =>
    have := List.mem_singleton.mp hc
    subst c
    exact ⟨le_rfl,le_rfl⟩
  | @step a b xs edge _ ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨hr,hj⟩ := ih hm
      rcases edge with rfl | rfl <;> simp only [hcRight,hcDown] <;> exact ⟨by omega,by omega⟩

private theorem hcExtend_trace {s : Finset Cell} {t : HCGrid} {p a b : Cell}
    {n : ℕ} {xs : List Cell} (edge : a = hcRight b ∨ a = hcDown b)
    (h : (hcBackPath s t p n b).map (a :: ·) = some xs)
    (rec : ∀ ys, hcBackPath s t p n b = some ys → HCBackTrace p b ys) : HCBackTrace p a xs := by
  cases he : hcBackPath s t p n b with
  | none => simp [he] at h
  | some ys =>
    have heq : a :: ys = xs := by simpa [he] using h
    exact heq ▸ HCBackTrace.step edge (rec ys he)

theorem hcBackPath_trace (s : Finset Cell) (t : HCGrid) (p : Cell)
    (n : ℕ) (a : Cell) (xs : List Cell) (h : hcBackPath s t p n a = some xs) :
    HCBackTrace p a xs := by
  induction n generalizing a xs with
  | zero =>
    by_cases hit : a=p
    · subst a
      have heq : [p] = xs := by simpa [hcBackPath] using h
      exact heq ▸ HCBackTrace.done
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : a=p
    · subst a
      have heq : [p] = xs := by simpa [hcBackPath] using h
      exact heq ▸ HCBackTrace.done
    by_cases bad : a.1 < p.1 ∨ a.2 < p.2
    · simp [hcBackPath,hit,bad] at h
    cases dir : hcBackDir s t p a with
    | stop =>
      unfold hcBackDir at dir
      simp only [hcBackPath,if_neg hit,if_neg bad,dir] at h
      contradiction
    | right =>
      have col := hcBackDir_left dir
      let b : Cell := (a.1,a.2-1)
      have he : a = hcRight b := Prod.ext rfl (by change a.2 = a.2-1+1; omega)
      apply hcExtend_trace (b := b) (n := n) (Or.inl he) _ (ih b)
      unfold hcBackDir at dir
      simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h
    | down =>
      have row := hcBackDir_up dir
      let b : Cell := (a.1-1,a.2)
      have he : a = hcDown b := Prod.ext (by change a.1 = a.1-1+1; omega) rfl
      apply hcExtend_trace (b := b) (n := n) (Or.inr he) _ (ih b)
      unfold hcBackDir at dir
      simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h

def hcUndoEdge (a b : Cell) (t : HCGrid) (z : Cell) : ℤ :=
  if z = b then t a else if z = a then t b - (if b.1 = a.1 then 1 else -1) else t z

theorem hcUndoPath_peel {p b : Cell} {xs : List Cell} (tr : HCBackTrace p b xs)
    (a : Cell) (t : HCGrid) : hcUndoPath (a :: xs) t = hcUndoPath xs (hcUndoEdge a b t) := by
  obtain ⟨rest,rfl⟩ := tr.head
  rfl

theorem hcUndoPath_off (xs : List Cell) (t : HCGrid) (z : Cell) (h : z ∉ xs) :
    hcUndoPath xs t z = t z := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      have ha : z ≠ a := fun e => h (by simp [e])
      have hb : z ≠ b := fun e => h (by simp [e])
      have ht : z ∉ b :: rest := fun hm => h (List.mem_cons_of_mem _ hm)
      change hcUndoPath (b :: rest) (hcUndoEdge a b t) z = _
      rw [ih (hcUndoEdge a b t) ht]
      simp [hcUndoEdge,ha,hb]

end TableauFleet

namespace TableauFleet

/-- The west step from (i,j+1) to (i,j) occurs consecutively in the
backward vertex list. -/
inductive HCWestIn (i j : ℕ) : List Cell → Prop
  | here (rest : List Cell) : HCWestIn i j ((i,j+1) :: (i,j) :: rest)
  | later {xs : List Cell} (a : Cell) (h : HCWestIn i j xs) : HCWestIn i j (a :: xs)

theorem HCWestIn.high_mem {i j : ℕ} {xs : List Cell} (h : HCWestIn i j xs) :
    (i,j+1) ∈ xs := by
  induction h with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

theorem HCWestIn.low_mem {i j : ℕ} {xs : List Cell} (h : HCWestIn i j xs) :
    (i,j) ∈ xs := by
  induction h with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

/-- Once a west edge has been traversed, its former marked cell contains
the old value of its western neighbor minus one. The cell southwest of it
has retained its original entry through the entire inverse slide. -/
theorem hcUndoPath_west_entries {p a : Cell} {xs : List Cell} {i j : ℕ}
    (edge : HCWestIn i j xs) (tr : HCBackTrace p a xs) (t : HCGrid) :
    hcUndoPath xs t (i,j+1) = t (i,j) - 1 ∧
      hcUndoPath xs t (i+1,j) = t (i+1,j) := by
  induction edge generalizing p a t with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      obtain ⟨rest',hhead⟩ := tail.head
      have hb : b = (i,j) := (List.cons.inj hhead).1.symm
      subst b
      have high : (i,j+1) ∉ (i,j)::rest := by
        intro hm
        have hh := (tail.le_start (i,j+1) hm).2
        change j+1 ≤ j at hh
        omega
      have sw : (i+1,j) ∉ (i,j)::rest := by
        intro hm
        have hh := (tail.le_start (i+1,j) hm).1
        change i+1 ≤ i at hh
        omega
      rw [hcUndoPath_peel tail, hcUndoPath_off _ _ _ high, hcUndoPath_off _ _ _ sw]
      simp [hcUndoEdge]
  | @later xs c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ ab tail =>
      have bcol := (tail.le_start (i,j+1) edge.high_mem).2
      change j+1 ≤ b.2 at bcol
      have acol : b.2 ≤ c.2 := by
        rcases ab with rfl | rfl <;> simp [hcRight,hcDown]
      have diff (r : ℕ) (z : Cell) (hz : j < z.2) : (r,j) ≠ z := by
        intro e
        have h := congrArg Prod.snd e
        change j = z.2 at h
        omega
      have bLow := diff i b (by omega)
      have bSW := diff (i+1) b (by omega)
      have aLow := diff i c (by omega)
      have aSW := diff (i+1) c (by omega)
      rw [hcUndoPath_peel tail]
      simpa only [hcUndoEdge,if_neg bLow,if_neg bSW,if_neg aLow,if_neg aSW] using
        ih tail (hcUndoEdge c b t)

/-- Local noncrossing rule in Krattenthaler's Figure 7. Below a horizontal
step of the preceding path, strict increase of the previous column forces
the next reverse slide west and prevents it from crossing north. -/
theorem hcBackDir_below_west {μ : YoungDiagram} {p a next : Cell} {xs : List Cell}
    {i j : ℕ} (edge : HCWestIn i j xs) (tr : HCBackTrace p a xs) (t : HCGrid)
    (hj : next.2 < j+1) (hl : (i+1,j) ∈ μ) (hu : (i,j+1) ∈ μ)
    (strict : t (i,j) < t (i+1,j)) :
    hcBackDir μ.cells (hcUndoPath xs t) next (i+1,j+1) = .right := by
  obtain ⟨upper,left⟩ := hcUndoPath_west_entries edge tr t
  have hi : 0 < i+1 := Nat.zero_lt_succ i
  have test : hcUndoPath xs t (i+1,j) - 1 > hcUndoPath xs t (i,j+1) := by omega
  simp [hcBackDir,hj,hi,hcRead,hl,hu,hcBackwardChoice,test]

end TableauFleet

namespace TableauFleet

/-- One plus the row of the old path as it enters a column from the left.
The number of north steps in columns strictly left of the cut gives this
row without choosing an occurrence in the list. -/
def hcColumnFloor (p : Cell) : List Cell → ℕ → ℕ
  | a :: b :: tail, k =>
      hcColumnFloor p (b :: tail) k + if b.1 < a.1 ∧ b.2 < k then 1 else 0
  | _, _ => p.1 + 1

theorem hcColumnFloor_mono (p : Cell) (xs : List Cell) : Monotone (hcColumnFloor p xs) := by
  induction xs with
  | nil => exact fun _ _ _ => le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact fun _ _ _ => le_rfl
    | cons b rest =>
      intro j k hjk
      have h := ih hjk
      change hcColumnFloor p (b :: rest) j + _ ≤ hcColumnFloor p (b :: rest) k + _
      by_cases r : b.1 < a.1 <;> by_cases u : b.2 < j <;> by_cases v : b.2 < k <;>
        simp only [r,u,v,and_self,true_and,false_and,if_true,if_false] <;> omega

theorem HCBackTrace.pivot_le {p c : Cell} {xs : List Cell} (tr : HCBackTrace p c xs) :
    p.1 ≤ c.1 ∧ p.2 ≤ c.2 := by
  induction tr with
  | done => exact ⟨le_rfl,le_rfl⟩
  | step dir _ ih =>
    obtain ⟨hi,hj⟩ := ih
    rcases dir with rfl | rfl <;> simp only [hcRight,hcDown] <;> exact ⟨by omega,by omega⟩

private theorem hcColumnFloor_peel {p b : Cell} {xs : List Cell} (tr : HCBackTrace p b xs)
    (a : Cell) (k : ℕ) : hcColumnFloor p (a :: xs) k =
      hcColumnFloor p xs k + if b.1 < a.1 ∧ b.2 < k then 1 else 0 := by
  obtain ⟨rest,rfl⟩ := tr.head
  rfl

/-- The floor is constant to the left of the pivot and to the right of the
start. Between them its value is certified by an actual horizontal edge. -/
theorem hcColumnFloor_cuts {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    (∀ k ≤ p.2, hcColumnFloor p xs k = p.1+1) ∧
    (∀ k, a.2 < k → hcColumnFloor p xs k = a.1+1) ∧
    (∀ k, p.2 < k → k ≤ a.2 → ∃ i, HCWestIn i (k-1) xs ∧ hcColumnFloor p xs k = i+1) := by
  induction tr with
  | done =>
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro k h h'
    omega
  | @step a b xs dir tail ih =>
    obtain ⟨left,right,cut⟩ := ih
    have pb := tail.pivot_le
    rcases dir with rfl | rfl
    · have keep (k : ℕ) : hcColumnFloor p (hcRight b :: xs) k = hcColumnFloor p xs k := by
        rw [hcColumnFloor_peel tail]
        simp [hcRight]
      refine ⟨fun k hk => (keep k).trans (left k hk),?_,?_⟩
      · intro k hk
        apply (keep k).trans
        exact right k (by change b.2+1 < k at hk; omega)
      · intro k hk ha
        by_cases hb : k ≤ b.2
        · obtain ⟨i,edge,hi⟩ := cut k hk hb
          exact ⟨i,HCWestIn.later _ edge,(keep k).trans hi⟩
        · have he : k=b.2+1 := by change k ≤ b.2+1 at ha; omega
          subst k
          have hfloor := (keep (b.2+1)).trans (right _ (Nat.lt_succ_self _))
          refine ⟨b.1,?_,hfloor⟩
          obtain ⟨rest,rfl⟩ := tail.head
          simpa [hcRight] using (HCWestIn.here (i := b.1) (j := b.2) rest)
    · have inside (k : ℕ) (h : k ≤ b.2) :
          hcColumnFloor p (hcDown b :: xs) k = hcColumnFloor p xs k := by
        rw [hcColumnFloor_peel tail]
        simp [hcDown,Nat.not_lt.mpr h]
      refine ⟨?_,?_,?_⟩
      · intro k hk
        exact (inside k (hk.trans pb.2)).trans (left k hk)
      · intro k hk
        change b.2 < k at hk
        rw [hcColumnFloor_peel tail, right k hk]
        simp [hcDown,hk]
      · intro k hk ha
        change k ≤ b.2 at ha
        obtain ⟨i,edge,hi⟩ := cut k hk ha
        exact ⟨i,HCWestIn.later _ edge,(inside k ha).trans hi⟩

/-- A previous reverse path creates a genuine barrier for the next pivot
in the same column. Only strict column comparisons directly below its
horizontal steps are needed. -/
theorem hcBarrier_after_path {μ : YoungDiagram} {p a : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (t : HCGrid)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    HCBackBarrier μ (hcUndoPath xs t) (hcDown p) a.2 (hcColumnFloor p xs) := by
  obtain ⟨left,_,cut⟩ := hcColumnFloor_cuts tr
  refine ⟨hcColumnFloor_mono p xs,left _ le_rfl,?_⟩
  intro c hm lo hi eqrow hne
  have hcol : p.2 < c.2 := by
    change p.2 ≤ c.2 at lo
    by_contra hn
    have ee : c.2=p.2 := by omega
    have base := left c.2 (by omega)
    apply hne
    exact Prod.ext (by change c.1 = p.1+1; omega) ee
  obtain ⟨i,edge,hh⟩ := cut c.2 hcol hi
  let j := c.2-1
  have hj : j+1=c.2 := by dsimp [j]; omega
  have he : c=(i+1,j+1) := Prod.ext (by omega) hj.symm
  have hcell : (i+1,j+1) ∈ μ := he ▸ hm
  have hs : (i+1,j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ _) hcell
  have hu : (i,j+1) ∈ μ := μ.up_left_mem (Nat.le_succ _) le_rfl hcell
  have dir := hcBackDir_below_west (next := hcDown p) edge tr t
    (by change p.2 < j+1; omega) hs hu (strict _ _ edge hs)
  rw [he,dir]
  decide

end TableauFleet

namespace TableauFleet

/-- A reverse direction only inspects grid entries strictly northwest in
diagonal rank, an invariant under all later southeast forward moves. -/
theorem hcBackDir_lower_congr (s : Finset Cell) (pivot c : Cell) (f g : HCGrid)
    (agree : ∀ z, hcRank z < hcRank c → f z = g z) :
    hcBackDir s f pivot c = hcBackDir s g pivot c := by
  have read {z : Cell} (hr : hcRank z < hcRank c) : hcRead s f z = hcRead s g z := by
    simp only [hcRead, agree z hr]
  by_cases hcol : pivot.2 < c.2 <;> by_cases hrow : 0 < c.1
  all_goals simp only [hcBackDir, hcol, hrow, ↓reduceIte]
  all_goals try rw [read (z := (c.1,c.2-1)) (by simp only [hcRank]; omega)]
  all_goals try rw [read (z := (c.1-1,c.2)) (by simp only [hcRank]; omega)]

def hcStepSign (a b : Cell) : ℤ := if a.1 = b.1 then 1 else -1

theorem hcUndoEdge_apply {a b : Cell} (hne : a ≠ b) (t : HCGrid) :
    hcUndoEdge b a (hcSlideEdge a b hne (hcStepSign a b) t) = t :=
  (hcSlideEdge a b hne (hcStepSign a b)).symm_apply_apply t

/-- The recorded prefix can be read backwards in any future grid whose
lower diagonals agree. Its actual reverse exchanges restore the original grid. -/
structure HCSlideHistory (s : Finset Cell) (p : Cell) (initial current : HCGrid)
    (a : Cell) (path : List Cell) : Prop where
  trace : HCBackTrace p a path
  undo : hcUndoPath path current = initial
  readback : ∀ (g : HCGrid), (∀ z, hcRank z < hcRank a → g z = current z) →
    ∀ n, hcRank a ≤ n → hcBackPath s g p n a = some path

theorem hcSlideHistory_start (s : Finset Cell) (p : Cell) (t : HCGrid) :
    HCSlideHistory s p t t p [p] where
  trace := .done
  undo := rfl
  readback g _ n _ := by cases n <;> simp [hcBackPath]

theorem hcSlideHistory_step {s : Finset Cell} {p a b : Cell} {initial t : HCGrid}
    {xs : List Cell} (prev : HCSlideHistory s p initial t a xs) (edge : hcEdge a b)
    (back : hcBackDir s (hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t) p b =
      if b.1 = a.1 then .right else .down) :
    HCSlideHistory s p initial (hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t) b (b :: xs) := by
  let next := hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t
  have rank : hcRank b = hcRank a + 1 := by
    rcases edge with rfl | rfl <;> simp [hcRank, hcRight, hcDown] <;> omega
  refine ⟨.step edge prev.trace, ?_, ?_⟩
  · rw [hcUndoPath_peel prev.trace, hcUndoEdge_apply]
    exact prev.undo
  · intro g agree n room
    have dir := (hcBackDir_lower_congr s p b g next agree).trans back
    have past : ∀ z, hcRank z < hcRank a → g z = t z := by
      intro z hz
      have za : z ≠ a := fun he => by subst z; omega
      have zb : z ≠ b := fun he => by subst z; omega
      rw [agree z (by omega)]
      simp [hcSlideEdge,za,zb]
    have bounds := prev.trace.pivot_le
    cases n with
    | zero => omega
    | succ n =>
      have tail := prev.readback g past n (by omega)
      rcases edge with rfl | rfl
      · have hit : hcRight a ≠ p := fun he => by
          have := congrArg Prod.snd he
          change a.2+1 = p.2 at this
          omega
        have good : ¬ ((hcRight a).1 < p.1 ∨ (hcRight a).2 < p.2) := by
          simp only [hcRight]; omega
        have d : hcBackDir s g p (hcRight a) = .right := by simpa [hcRight] using dir
        unfold hcBackDir at d
        simp only [hcBackPath, if_neg hit, if_neg good, d]
        simp [hcRight, tail]
      · have hit : hcDown a ≠ p := fun he => by
          have := congrArg Prod.fst he
          change a.1+1 = p.1 at this
          omega
        have good : ¬ ((hcDown a).1 < p.1 ∨ (hcDown a).2 < p.2) := by
          simp only [hcDown]; omega
        have d : hcBackDir s g p (hcDown a) = .down := by simpa [hcDown] using dir
        unfold hcBackDir at d
        simp only [hcBackPath, if_neg hit, if_neg good, d]
        simp [hcDown, tail]

end TableauFleet

namespace TableauFleet

/-- The active region contains the column-major suffix beginning at the
pivot. In particular, it contains the competing predecessor at each bend. -/
def HCSuffixCovered (s : Finset Cell) (active : Set Cell) (p : Cell) : Prop :=
  ∀ c ∈ s, p.2 < c.2 ∨ p.2 = c.2 ∧ p.1 ≤ c.1 → c ∈ active

theorem hcBackDir_after_right {s : Finset Cell} {active : Set Cell} {p a : Cell}
    (t : HCGrid) (covered : HCSuffixCovered s active p)
    (ord : HCOrderedExcept active (hcNormal t) a) (ha : a ∈ s)
    (hb : hcRight a ∈ active) (col : p.2 ≤ a.2) :
    hcBackDir s (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t) p (hcRight a) = .right := by
  let z : Cell := (a.1-1,a.2+1)
  have hcol : p.2 < (hcRight a).2 := by change p.2 < a.2 + 1; omega
  have hleft : ((hcRight a).1,(hcRight a).2 - 1) = a := by simp [hcRight]
  by_cases row : 0 < a.1
  · have hrow : 0 < (hcRight a).1 := row
    have he : ((hcRight a).1 - 1,(hcRight a).2) = z := rfl
    by_cases hz : z ∈ s
    · have za : z ≠ a := by
        intro h
        have := congrArg Prod.snd h
        change a.2+1 = a.2 at this
        omega
      have zb : z ≠ hcRight a := by
        intro h
        have := congrArg Prod.fst h
        change a.1-1 = a.1 at this
        omega
      have edge : hcRight a = hcDown z := by
        apply Prod.ext
        · change a.1 = a.1-1+1; omega
        · rfl
      have hzA := covered z hz (Or.inl hcol)
      have hu := ord z hzA (hcRight a) hb (Or.inr edge) za
      change t z - ((a.1-1 : ℕ) : ℤ) ≤ t (hcRight a) - (a.1 : ℤ) at hu
      have ht : t z < t (hcRight a) := by omega
      simp [hcBackDir, hcol, hrow, hleft, he, hcRead, ha, hz,
        hcSlideEdge, za, zb, hcBackwardChoice, ht]
    · simp [hcBackDir, hcol, hrow, hleft, he, hcRead, ha, hz, hcBackwardChoice]
  · have hrow : ¬ 0 < (hcRight a).1 := row
    simp [hcBackDir, hcol, hrow, hleft, hcRead, ha, hcBackwardChoice]

theorem hcBackDir_after_down {s : Finset Cell} {active : Set Cell} {p a : Cell}
    (t : HCGrid) (covered : HCSuffixCovered s active p)
    (ord : HCOrderedExcept active (hcNormal t) a) (ha : a ∈ s)
    (hb : hcDown a ∈ active) (row : p.1 ≤ a.1) :
    hcBackDir s (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t) p (hcDown a) = .down := by
  let z : Cell := (a.1+1,a.2-1)
  have hrow : 0 < (hcDown a).1 := Nat.zero_lt_succ _
  have hup : ((hcDown a).1 - 1,(hcDown a).2) = a := by simp [hcDown]
  have zleft : ((hcDown a).1,(hcDown a).2-1) = z := rfl
  by_cases col : p.2 < (hcDown a).2
  · have pc : p.2 < a.2 := col
    by_cases hz : z ∈ s
    · have za : z ≠ a := by
        intro h
        have := congrArg Prod.fst h
        change a.1+1 = a.1 at this
        omega
      have zb : z ≠ hcDown a := by
        intro h
        have := congrArg Prod.snd h
        change a.2-1 = a.2 at this
        omega
      have edge : hcDown a = hcRight z := by
        apply Prod.ext
        · rfl
        · change a.2 = a.2-1+1; omega
      have hpos : p.2 < z.2 ∨ p.2 = z.2 ∧ p.1 ≤ z.1 := by
        dsimp [z]; omega
      have hu := ord z (covered z hz hpos) (hcDown a) hb (Or.inl edge) za
      change t z - ((a.1+1 : ℕ) : ℤ) ≤ t (hcDown a) - ((a.1+1 : ℕ) : ℤ) at hu
      have ht : t z ≤ t (hcDown a) := by omega
      have hcut : ¬ t z - 1 > t (hcDown a) + (-1) := by omega
      simp [hcBackDir, col, hrow, hup, zleft, hcRead, ha, hz,
        hcSlideEdge, za, zb, hcBackwardChoice, hcut]
    · simp [hcBackDir, col, hrow, hup, zleft, hcRead, ha, hz, hcBackwardChoice]
  · simp [hcBackDir, col, hrow, hup, hcRead, ha, hcBackwardChoice]

/-- A concrete forward walk, observed after any number of moves, has a
reverse path on its resulting tableau. Undoing that actual path restores
the exact initial grid on every cell. -/
theorem hcForwardWalk_history {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (p : Cell) (covered : HCSuffixCovered s active p)
    (fuel : ℕ) (initial t : HCGrid) (a : Cell) (xs : List Cell)
    (history : HCSlideHistory s p initial t a xs) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    ∃ ys, HCSlideHistory s p initial (hcForwardWalk s fuel t a).1 (hcForwardWalk s fuel t a).2 ys := by
  induction fuel generalizing a t xs with
  | zero => exact ⟨xs,history⟩
  | succ fuel ih =>
    have bounds := history.trace.pivot_le
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => exact ⟨xs,by simpa only [hcForwardWalk,ch] using history⟩
    | right =>
      have hb := R.next a ha _ (hcRightSupported s t a ch) (Or.inl rfl)
      have e : hcEdge a (hcRight a) := Or.inl rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcRight] using hcBackDir_after_right t covered ord (R.subset a ha) hb bounds.2)
      obtain ⟨hord,hpred⟩ := hcAdvance_right R t a ha ord pred ch
      simp only [hcForwardWalk,ch]
      exact ih _ _ _ (by simpa [hcStepSign,hcRight] using hst) hb hord hpred
    | down =>
      have hb := R.next a ha _ (hcDownSupported s t a ch) (Or.inr rfl)
      have e : hcEdge a (hcDown a) := Or.inr rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcDown] using hcBackDir_after_down t covered ord (R.subset a ha) hb bounds.1)
      obtain ⟨hord,hpred⟩ := hcAdvance_down R t a ha ord pred ch
      simp only [hcForwardWalk,ch]
      exact ih _ _ _ (by simpa [hcStepSign,hcDown] using hst) hb hord hpred

theorem hcForwardWalk_reciprocal {shape : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion shape.cells active) (p : Cell) (covered : HCSuffixCovered shape.cells active p)
    (t : HCGrid) (hp : p ∈ active) (ord : HCOrderedExcept active (hcNormal t) p)
    (pred : HCPredecessorBound active (hcNormal t) p) :
    let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
    ∃ path, HCBackTrace p out.2 path ∧
      hcBackPath shape.cells out.1 p (shape.cells.card + 1) out.2 = some path ∧
      hcUndoPath path out.1 = t := by
  let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
  obtain ⟨path,h⟩ := hcForwardWalk_history R p covered _ t t p [p]
    (hcSlideHistory_start _ _ _) hp ord pred
  obtain ⟨hend,_,_⟩ := hcWalk_order_except R (hcFuel shape.cells) t p hp ord pred
  have room := hcRank_succ_le_card (μ := shape) (R.subset _ hend)
  exact ⟨path,h.trace,h.readback out.1 (fun _ _ => rfl) _ (by omega),h.undo⟩

end TableauFleet

namespace TableauFleet

/-- An actual remaining suffix of the column-major enumeration, expressed
by strict ordering, membership in the shape and inclusion of every later cell. -/
structure HCSuffixLayout (μ : YoungDiagram) (xs : List Cell) : Prop where
  sorted : xs.Pairwise hcBefore
  subset : ∀ c ∈ xs, c ∈ μ.cells
  complete : ∀ p ∈ xs, HCSuffixCovered μ.cells {c | c ∈ xs} p

theorem hcColumnOrder_layout (μ : YoungDiagram) : HCSuffixLayout μ (hcColumnOrder μ.cells) :=
  ⟨hcColumnOrder_pairwise _, fun _ h => hcColumnOrder_mem.mp h,
    fun _ _ _ hc _ => hcColumnOrder_mem.mpr hc⟩

theorem HCSuffixLayout.tail {μ : YoungDiagram} {p : Cell} {xs : List Cell}
    (h : HCSuffixLayout μ (p::xs)) : HCSuffixLayout μ xs := by
  obtain ⟨before, sorted⟩ := List.pairwise_cons.mp h.sorted
  refine ⟨sorted, fun c hc => h.subset c (List.mem_cons_of_mem p hc), ?_⟩
  intro a ha c hc later
  have member := h.complete a (List.mem_cons_of_mem p ha) c hc later
  rcases List.mem_cons.mp member with rfl | hm
  · have early := before a ha
    unfold hcBefore at early
    omega
  · exact hm

theorem HCSuffixLayout.region {μ : YoungDiagram} {xs : List Cell} (h : HCSuffixLayout μ xs) :
    HCActiveRegion μ.cells {c | c ∈ xs} := by
  refine ⟨h.subset, ?_, fun c hc => μ.up_left_mem le_rfl (Nat.le_succ c.2) hc⟩
  intro a ha b hb edge
  apply h.complete a ha b hb
  rcases edge with rfl | rfl
  · exact Or.inl (Nat.lt_succ_self _)
  · exact Or.inr ⟨rfl,Nat.le_succ _⟩

theorem HCSuffixLayout.col_le {μ : YoungDiagram} {p : Cell} {xs : List Cell}
    (h : HCSuffixLayout μ (p::xs)) (c : Cell) (hc : c ∈ p::xs) : p.2 ≤ c.2 := by
  rcases List.mem_cons.mp hc with rfl | h'
  · exact le_rfl
  · have early := (List.pairwise_cons.mp h.sorted).1 c h'
    unfold hcBefore at early
    omega

/-- A consecutive cell is immediately below the old pivot, or starts a
fresh column at row zero. No cells of an intermediate row may be skipped. -/
theorem HCSuffixLayout.successor {μ : YoungDiagram} {p q : Cell} {tail : List Cell}
    (h : HCSuffixLayout μ (p::q::tail)) :
    q = hcDown p ∨ (p.2 < q.2 ∧ q.1 = 0) := by
  have qp : hcBefore p q := (List.pairwise_cons.mp h.sorted).1 q List.mem_cons_self
  have qm := h.subset q (List.mem_cons_of_mem _ List.mem_cons_self)
  have all (c : Cell) (cm : c ∈ μ) (later : p.2 < c.2 ∨ p.2 = c.2 ∧ p.1 ≤ c.1)
      (different : c ≠ p) : c = q ∨ hcBefore q c := by
    have mc := h.complete p List.mem_cons_self c cm later
    rcases List.mem_cons.mp ((List.mem_cons.mp mc).resolve_left different) with eq | rest
    · exact Or.inl eq
    · exact Or.inr ((List.pairwise_cons.mp h.tail.sorted).1 c rest)
  rcases qp with cols | row
  · right; refine ⟨cols,?_⟩
    have zero : (0,q.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl qm
    have hz := all (0,q.2) zero (Or.inl cols) (by
      intro e; have eq := congrArg Prod.snd e; change q.2 = p.2 at eq; omega)
    rcases hz with eq | later
    · exact (congrArg Prod.fst eq).symm
    · change q.2 < q.2 ∨ q.2 = q.2 ∧ q.1 < 0 at later
      omega
  · left
    have moved : hcDown p ∈ μ := μ.up_left_mem (show p.1+1 ≤ q.1 by omega) row.1.le qm
    have hz := all (hcDown p) moved (Or.inr ⟨rfl, Nat.le_succ _⟩) (hc_ne_down p).symm
    rcases hz with eq | later
    · exact eq.symm
    · change q.2 < p.2 ∨ q.2 = p.2 ∧ q.1 < p.1+1 at later
      omega

theorem hcColumnOrder_first {μ : YoungDiagram} {p : Cell} {tail : List Cell}
    (head : hcColumnOrder μ.cells = p :: tail) : p = (0,0) := by
  have layout := hcColumnOrder_layout μ
  rw [head] at layout
  have pm := layout.subset p List.mem_cons_self
  have zero : (0,0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) pm
  have inOrder := hcColumnOrder_mem.mpr zero
  rw [head] at inOrder
  rcases List.mem_cons.mp inOrder with eq | hm
  · exact eq.symm
  · have rev := (List.pairwise_cons.mp layout.sorted).1 (0,0) hm
    change p.2 < 0 ∨ p.2 = 0 ∧ p.1 < 0 at rev
    omega

end TableauFleet

namespace TableauFleet

def hcBackNext (s : Finset Cell) (t : HCGrid) (p a : Cell) : Option Cell :=
  if a.1 < p.1 ∨ a.2 < p.2 then none else
    match hcBackDir s t p a with
    | .stop => none
    | .right => some (a.1,a.2-1)
    | .down => some (a.1-1,a.2)

theorem hcBackPath_succ (s : Finset Cell) (t : HCGrid) (p a : Cell) (n : ℕ) :
    hcBackPath s t p (n+1) a =
      if a=p then some [a] else
        (hcBackNext s t p a).bind (fun b => (hcBackPath s t p n b).map (a :: ·)) := by
  by_cases hp : a=p
  · simp [hcBackPath,hp]
  by_cases bad : a.1 < p.1 ∨ a.2 < p.2
  · simp [hcBackPath,hcBackNext,hp,bad]
  cases dir : hcBackDir s t p a <;> unfold hcBackDir at dir <;>
    simp [hcBackPath,hcBackNext,hcBackDir,hp,bad,dir]

theorem hcBackPath_at_pivot (s : Finset Cell) (t : HCGrid) (p : Cell) (n : ℕ) :
    hcBackPath s t p n p = some [p] := by
  cases n <;> simp [hcBackPath]

private theorem hcMapCons_unique {z : Cell} {a b : Option (List Cell)} {xs ys : List Cell}
    (hx : a.map (z :: ·) = some xs) (hy : b.map (z :: ·) = some ys)
    (h : ∀ u v, a=some u → b=some v → u=v) : xs=ys := by
  cases ha : a with
  | none => simp [ha] at hx
  | some u =>
    cases hb : b with
    | none => simp [hb] at hy
    | some v =>
      have hu : z::u = xs := by simpa [ha] using hx
      have hv : z::v = ys := by simpa [hb] using hy
      rw [←hu,←hv,h u v ha hb]

/-- Independently successful scans from the same vertex trace the identical
suffix even if they started with different remaining fuel. -/
theorem hcBackPath_unique (s : Finset Cell) (t : HCGrid) (p : Cell)
    (n k : ℕ) (a : Cell) (xs ys : List Cell)
    (hx : hcBackPath s t p n a = some xs) (hy : hcBackPath s t p k a = some ys) :
    xs=ys := by
  induction n generalizing k a xs ys with
  | zero =>
    by_cases hp : a=p
    · subst a
      rw [hcBackPath_at_pivot] at hx hy
      exact Option.some.inj (hx.symm.trans hy)
    · simp [hcBackPath,hp] at hx
  | succ n ih =>
    by_cases hp : a=p
    · subst a
      rw [hcBackPath_at_pivot] at hx hy
      exact Option.some.inj (hx.symm.trans hy)
    cases k with
    | zero => simp [hcBackPath,hp] at hy
    | succ k =>
      rw [hcBackPath_succ,if_neg hp] at hx hy
      cases hn : hcBackNext s t p a with
      | none => simp [hn] at hx
      | some b =>
        simp only [hn,Option.bind_some] at hx hy
        exact hcMapCons_unique hx hy (fun u v => ih k b u v)

/-- Dropping the initial vertex of a successful, nonsingleton scan leaves
another actual scan of the same grid, with one less unit of fuel. -/
theorem hcBackPath_tail_run {s : Finset Cell} {t : HCGrid} {p a x y : Cell}
    {k : ℕ} {zs : List Cell} (h : hcBackPath s t p k a = some (x :: y :: zs)) :
    ∃ n, hcBackPath s t p n y = some (y :: zs) := by
  by_cases hp : a=p
  · subst a
    simp [hcBackPath_at_pivot] at h
  cases k with
  | zero => simp [hcBackPath,hp] at h
  | succ n =>
    rw [hcBackPath_succ,if_neg hp] at h
    cases hn : hcBackNext s t p a with
    | none => simp [hn] at h
    | some b =>
      cases hs : hcBackPath s t p n b with
      | none => simp [hn,hs] at h
      | some tail =>
        have eq : a :: tail = x :: y :: zs := by simpa [hn,hs] using h
        have ht := (List.cons.inj eq).2
        obtain ⟨us,hu⟩ := (hcBackPath_trace s t p n b tail hs).head
        have hb : b = y := (List.cons.inj (hu.symm.trans ht)).1
        subst b
        exact ⟨n,hs.trans (congrArg some ht)⟩

theorem hcBackPath_suffix_run {s : Finset Cell} {t : HCGrid} {p a z : Cell}
    {k : ℕ} (before after : List Cell)
    (h : hcBackPath s t p k a = some (before ++ z :: after)) :
    ∃ n, hcBackPath s t p n z = some (z::after) := by
  induction before generalizing a k with
  | nil =>
    obtain ⟨xs,he⟩ := (hcBackPath_trace s t p k a _ h).head
    have hz : z=a := (List.cons.inj he).1
    subst a
    exact ⟨k,h⟩
  | cons c before ih =>
    cases before with
    | nil => exact hcBackPath_tail_run h
    | cons b tail =>
      obtain ⟨n,hb⟩ := hcBackPath_tail_run h
      exact ih hb

/-- At every meeting vertex two actual inverse paths to a given pivot have
the same remaining vertices, in order. -/
theorem hcBackPath_coalesce {s : Finset Cell} {t : HCGrid} {p a b z : Cell}
    {k l : ℕ} {as bs cs ds : List Cell}
    (h₁ : hcBackPath s t p k a = some (as ++ z :: cs))
    (h₂ : hcBackPath s t p l b = some (bs ++ z :: ds)) : cs=ds := by
  obtain ⟨k',ha⟩ := hcBackPath_suffix_run as cs h₁
  obtain ⟨l',hb⟩ := hcBackPath_suffix_run bs ds h₂
  exact (List.cons.inj (hcBackPath_unique s t p k' l' z _ _ ha hb)).2

end TableauFleet

namespace TableauFleet

/-- A southeast lattice path with both endpoints recorded. -/
inductive HCOutPath (last : Cell) : Cell → List Cell → Prop
  | done : HCOutPath last last [last]
  | step {a b : Cell} {xs : List Cell} (edge : b = hcRight a ∨ b = hcDown a)
      (tail : HCOutPath last b xs) : HCOutPath last a (a :: xs)

theorem HCOutPath.head_mem {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    a ∈ xs := by cases h <;> simp

theorem HCOutPath.end_bounds {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    a.1 ≤ last.1 ∧ a.2 ≤ last.2 := by
  induction h with
  | done => exact ⟨le_rfl,le_rfl⟩
  | step e _ ih =>
    obtain ⟨hx,hy⟩ := ih
    rcases e with rfl | rfl <;> simp only [hcRight,hcDown] at hx hy <;> exact ⟨by omega,by omega⟩

private theorem hcOutStep_arithmetic {a b : Cell} (h : b=hcRight a ∨ b=hcDown a) :
    hcRank b = hcRank a+1 ∧ a.2 ≤ b.2 ∧ b.2 ≤ a.2+1 := by
  rcases h with rfl | rfl <;> simp [hcRank,hcRight,hcDown] <;> omega

/-- Immediately after the first divergent step, the right branch has a
strict lead in column at the same rank. Unit lattice steps could erase this
lead only at a shared vertex. Thus if the other endpoint is no lower than
the right branch's endpoint, the right branch passes strictly east of that
endpoint at its row or higher. -/
theorem hcDivergenceWitness {last other a b : Cell} {xs ys : List Cell}
    (first : HCOutPath last a xs) (second : HCOutPath other b ys)
    (rank : hcRank a = hcRank b) (ahead : b.2 < a.2)
    (disj : ∀ c ∈ xs, c ∉ ys) (ending : other.1 ≤ last.1) :
    ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  induction first generalizing b ys with
  | done =>
    have hr := second.end_bounds
    unfold hcRank at rank
    omega
  | @step a a' tail move forward ih =>
    cases second with
    | done =>
      refine ⟨a,List.mem_cons_self, ahead,?_⟩
      unfold hcRank at rank
      omega
    | @step _ b' more move' backward =>
      obtain ⟨hs1,ha1,ha2⟩ := hcOutStep_arithmetic move
      obtain ⟨hs2,hb1,hb2⟩ := hcOutStep_arithmetic move'
      have same : hcRank a' = hcRank b' := by omega
      have separate : ∀ c ∈ tail, c ∉ more := by
        intro c hx hy
        exact disj c (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
      have different : a' ≠ b' := by
        intro he
        exact separate a' forward.head_mem (by simpa only [he] using backward.head_mem)
      have strict : b'.2 < a'.2 := by
        by_contra hn
        apply different
        exact Prod.ext (by unfold hcRank at same; omega) (by omega)
      obtain ⟨z,hz,hc,hr⟩ := ih backward same strict separate
      exact ⟨z,List.mem_cons_of_mem _ hz,hc,hr⟩

theorem HCOutPath.extend {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs)
    {z : Cell} (e : z=hcRight last ∨ z=hcDown last) :
    HCOutPath z a (xs ++ [z]) := by
  induction h with
  | done => exact HCOutPath.step e HCOutPath.done
  | step dir _ ih => exact HCOutPath.step dir ih

theorem HCBackTrace.outward {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    HCOutPath a p xs.reverse := by
  induction tr with
  | done => exact HCOutPath.done
  | step dir _ ih => simpa only [List.reverse_cons] using ih.extend dir

end TableauFleet

namespace TableauFleet

/-- The prefixes from a common pivot agree up to every shared vertex. -/
def HCNoJoin (xs ys : List Cell) : Prop :=
  ∀ (a b c d : List Cell) (z : Cell), xs = a ++ z :: c → ys = b ++ z :: d → a=b

theorem hcActual_noJoin {s : Finset Cell} {t : HCGrid} {p x y : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n x = some xs)
    (hy : hcBackPath s t p k y = some ys) : HCNoJoin xs.reverse ys.reverse := by
  intro a b c d z e₁ e₂
  have h₁ : xs = c.reverse ++ z :: a.reverse := by
    simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e₁
  have h₂ : ys = d.reverse ++ z :: b.reverse := by
    simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e₂
  have h := hcBackPath_coalesce (h₁ ▸ hx) (h₂ ▸ hy)
  simpa using congrArg List.reverse h

theorem HCNoJoin.tails {z : Cell} {xs ys : List Cell} (h : HCNoJoin (z::xs) (z::ys)) :
    HCNoJoin xs ys := by
  intro a b c d v hx hy
  have hh := h (z::a) (z::b) c d v (congrArg (z :: ·) hx) (congrArg (z :: ·) hy)
  exact (List.cons.inj hh).2

theorem HCOutPath.head {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    ∃ rest, xs=a::rest := by cases h <;> exact ⟨_,rfl⟩

theorem hcNoJoin_disjoint {a b last other : Cell} {xs ys : List Cell}
    (h : HCNoJoin xs ys) (hp : HCOutPath last a xs) (hq : HCOutPath other b ys)
    (ne : a≠b) : ∀ z ∈ xs, z ∉ ys := by
  intro z hx hy
  obtain ⟨as,cs,e₁⟩ := List.mem_iff_append.mp hx
  obtain ⟨bs,ds,e₂⟩ := List.mem_iff_append.mp hy
  have same := h as bs cs ds z e₁ e₂
  subst bs
  obtain ⟨us,hu⟩ := hp.head
  obtain ⟨vs,hv⟩ := hq.head
  have h₁ := hu.symm.trans e₁
  have h₂ := hv.symm.trans e₂
  apply ne
  cases as with
  | nil => exact (List.cons.inj h₁).1.trans (List.cons.inj h₂).1.symm
  | cons w more => exact (List.cons.inj h₁).1.trans (List.cons.inj h₂).1.symm

private theorem hcEastKey {last a : Cell} {xs : List Cell} (h : HCOutPath last (hcRight a) xs) :
    hcPathKeyAux (a :: xs) = 0 :: hcPathKeyAux xs := by
  obtain ⟨rest,rfl⟩ := h.head
  simp [hcPathKeyAux,hcRight]

private theorem hcSouthKey {last a : Cell} {xs : List Cell} (h : HCOutPath last (hcDown a) xs) :
    hcPathKeyAux (a :: xs) = 2 :: hcPathKeyAux xs := by
  obtain ⟨rest,rfl⟩ := h.head
  simp [hcPathKeyAux,hcDown]

/-- The least actual reverse path passes strictly east of every earlier-row
candidate at that candidate's row or higher. At a prefix ending inside the
selected path the terminal digit falls strictly between east and south. -/
theorem hcOrderedWitness {last other root : Cell} {xs ys : List Cell}
    (first : HCOutPath last root xs) (second : HCOutPath other root ys)
    (sep : HCNoJoin xs ys) (order : compare (hcPathKeyAux xs) (hcPathKeyAux ys) ≠ .gt)
    (height : other.1 < last.1) : ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  induction first generalizing other ys with
  | done =>
    have lo := second.end_bounds
    omega
  | @step a b rest move firstTail ih =>
    cases second with
    | done =>
      rcases move with rfl | rfl
      · exact ⟨hcRight a,List.mem_cons_of_mem _ firstTail.head_mem,Nat.lt_succ_self _,le_rfl⟩
      · rw [hcSouthKey firstTail] at order
        exact (order rfl).elim
    | @step _ b' more move' secondTail =>
      have shared := sep.tails
      rcases move with rfl | rfl <;> rcases move' with rfl | rfl
      · rw [hcEastKey firstTail,hcEastKey secondTail] at order
        obtain ⟨z,hz,hy,hr⟩ := ih secondTail shared order height
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩
      · have ne : hcRight a ≠ hcDown a := by
          intro he
          have e := congrArg Prod.fst he
          change a.1=a.1+1 at e
          omega
        have dis := hcNoJoin_disjoint shared firstTail secondTail ne
        have rank : hcRank (hcRight a) = hcRank (hcDown a) := by
          simp [hcRank, hcRight, hcDown]
          omega
        obtain ⟨z,hz,hy,hr⟩ := hcDivergenceWitness firstTail secondTail rank
          (Nat.lt_succ_self _) dis height.le
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩
      · rw [hcSouthKey firstTail,hcEastKey secondTail] at order
        exact (order rfl).elim
      · rw [hcSouthKey firstTail,hcSouthKey secondTail] at order
        obtain ⟨z,hz,hy,hr⟩ := ih secondTail shared order height
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩

theorem hcEarlier_path_east {s : Finset Cell} {t : HCGrid} {p a other : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k other = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : other.1 < a.1) :
    ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  obtain ⟨z,hz,hy',hr⟩ := hcOrderedWitness (hcBackPath_trace _ _ _ _ _ _ hx).outward
    (hcBackPath_trace _ _ _ _ _ _ hy).outward (hcActual_noJoin hx hy) order height
  exact ⟨z,List.mem_reverse.mp hz,hy',hr⟩

end TableauFleet

namespace TableauFleet

/-- Any path vertex already east of a cut bounds that cut's crossing row. -/
theorem hcColumnFloor_le_vertex {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    {z : Cell} (hz : z ∈ xs) {k : ℕ} (hk : k ≤ z.2) :
    hcColumnFloor p xs k ≤ z.1+1 := by
  induction tr with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    rfl
  | @step a b tail dir htail ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      have bound := (hcColumnFloor_cuts (HCBackTrace.step dir htail)).2.1 (a.2+1)
          (Nat.lt_succ_self _)
      have mono := hcColumnFloor_mono p (a::tail) (show k ≤ a.2+1 by omega)
      omega
    · have bound := (htail.le_start z hm).2
      have stop : ¬ b.2 < k := by omega
      obtain ⟨t,rfl⟩ := htail.head
      change hcColumnFloor p (b::t) k + (if b.1 < a.1 ∧ b.2 < k then 1 else 0) ≤ _
      simpa [stop] using ih hm

/-- If a nonpositive hook above the selected source moves down one row
and right one column, its new start belongs to the Young diagram and lies
on the permitted side of the previous path's barrier. -/
theorem hcShiftedCandidate_safe {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ) :
    (old.1+1,old.2+1) ∈ μ ∧ old.2+1 ≤ a.2 ∧ hcColumnFloor p xs (old.2+1) ≤ old.1+1 := by
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨z,hz,east,north⟩ := hcEarlier_path_east hx hy order height
  have col := (tr.le_start z hz).2
  have floor := hcColumnFloor_le_vertex tr hz (k := old.2+1) (by omega)
  have safeCol : old.2+1 ≤ a.2 := by omega
  exact ⟨μ.up_left_mem (by omega) safeCol ha, safeCol, floor.trans (Nat.succ_le_succ north)⟩

/-- Such a shifted candidate is guaranteed a successful real reverse trace
to the next cell of the pivot column; all its vertices satisfy the floor. -/
theorem hcShiftedCandidate_reaches {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1)
        (old.1+1,old.2+1) = some path ∧
      ∀ z ∈ path, z ∈ μ ∧ p.2 ≤ z.2 ∧ z.2 ≤ a.2 ∧ hcColumnFloor p xs z.2 ≤ z.1 := by
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨hm,ec,fr⟩ := hcShiftedCandidate_safe hx hy order height ha
  have pj := (hcBackPath_trace _ _ _ _ _ _ hy).pivot_le.2
  have limit := hcRank_succ_le_card hm
  exact hcBackPath_in_barrier (hcBarrier_after_path tr t strict) (μ.cells.card+1)
    (old.1+1,old.2+1) hm (by change p.2 ≤ old.2+1; omega) ec fr (by omega)

end TableauFleet

namespace TableauFleet

theorem HCOutPath.bounds_at {a e : Cell} {xs : List Cell} (tr : HCOutPath e a xs)
    {z : Cell} (hz : z ∈ xs) : a.1 ≤ z.1 ∧ a.2 ≤ z.2 ∧ z.1 ≤ e.1 ∧ z.2 ≤ e.2 := by
  induction tr with
  | done =>
    have h := List.mem_singleton.mp hz
    subst z
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | @step a b tail mv tr ih =>
    rcases List.mem_cons.mp hz with rfl | hm
    · obtain ⟨er,ec⟩ := (HCOutPath.step mv tr).end_bounds
      exact ⟨le_rfl,le_rfl,er,ec⟩
    · obtain ⟨br,bc,er,ec⟩ := ih hm
      rcases mv with rfl | rfl <;> simp only [hcRight,hcDown] at br bc <;>
        exact ⟨by omega,by omega,er,ec⟩

theorem HCOutPath.until {a e : Cell} {xs : List Cell} (tr : HCOutPath e a xs)
    {z : Cell} (hz : z ∈ xs) :
    ∃ ys : List Cell, HCOutPath z a ys ∧ ∀ c ∈ ys, c ∈ xs := by
  induction tr with
  | done =>
    have h := List.mem_singleton.mp hz
    subst z
    exact ⟨_,HCOutPath.done,fun _ h => h⟩
  | @step u v tail mv child ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      exact ⟨[u],HCOutPath.done,fun _ h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))⟩
    · obtain ⟨ys,path,sub⟩ := ih hm
      refine ⟨u::ys,HCOutPath.step mv path,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub c h)

private theorem hcKey_step_right {e a : Cell} {xs : List Cell} (tr : HCOutPath e (hcRight a) xs) :
    hcPathKeyAux (a::xs) = 0::hcPathKeyAux xs := by
  obtain ⟨tail,rfl⟩ := tr.head
  simp [hcPathKeyAux,hcRight]

private theorem hcKey_step_down {e a : Cell} {xs : List Cell} (tr : HCOutPath e (hcDown a) xs) :
    hcPathKeyAux (a::xs) = 2::hcPathKeyAux xs := by
  obtain ⟨tail,rfl⟩ := tr.head
  simp [hcPathKeyAux,hcDown]

/-- A vertex of another actual candidate path strictly east of the selected
endpoint must be strictly below that endpoint. This also controls the
initial section of a later candidate starting outside the selected columns. -/
theorem hcOrdered_beyond {last other root : Cell} {xs ys : List Cell}
    (first : HCOutPath last root xs) (second : HCOutPath other root ys)
    (sep : HCNoJoin xs ys) (order : compare (hcPathKeyAux xs) (hcPathKeyAux ys) ≠ .gt)
    {z : Cell} (hz : z ∈ ys) (beyond : last.2 < z.2) : last.1 < z.1 := by
  induction first generalizing other ys with
  | done =>
    cases second with
    | done =>
      have h := List.mem_singleton.mp hz
      subst z
      omega
    | @step a b tail mv child =>
      rcases List.mem_cons.mp hz with rfl | hm
      · omega
      rcases mv with rfl | rfl
      · rw [hcKey_step_right child] at order
        exact (order rfl).elim
      · have lower := (child.bounds_at hm).1
        exact lower
  | @step a b rest mv child ih =>
    have bound := (HCOutPath.step mv child).end_bounds.2
    cases second with
    | done =>
      have h := List.mem_singleton.mp hz
      subst z
      omega
    | @step _ b' more mv' child' =>
      rcases List.mem_cons.mp hz with rfl | hm
      · omega
      have shared := sep.tails
      rcases mv with rfl | rfl <;> rcases mv' with rfl | rfl
      · rw [hcKey_step_right child,hcKey_step_right child'] at order
        exact ih child' shared order hm
      · have ne : hcRight a ≠ hcDown a := by
          intro he
          have e := congrArg Prod.fst he
          change a.1=a.1+1 at e
          omega
        have dis := hcNoJoin_disjoint shared child child' ne
        obtain ⟨front,tr,sub⟩ := child'.until hm
        by_contra hn
        have hrow : z.1 ≤ last.1 := by omega
        have rank : hcRank (hcRight a) = hcRank (hcDown a) := by simp [hcRank,hcRight,hcDown]; omega
        obtain ⟨w,hw,east,_⟩ := hcDivergenceWitness child tr rank (Nat.lt_succ_self _)
          (fun c hc hcf => dis c hc (sub c hcf)) hrow
        have cap := (child.bounds_at hw).2.2.2
        omega
      · rw [hcKey_step_down child,hcKey_step_right child'] at order
        exact (order rfl).elim
      · rw [hcKey_step_down child,hcKey_step_down child'] at order
        exact ih child' shared order hm

theorem hcOther_beyond_endpoint {s : Finset Cell} {t : HCGrid} {p a b z : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k b = some ys) (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt)
    (hz : z ∈ ys) (beyond : a.2 < z.2) : a.1 < z.1 :=
  hcOrdered_beyond (hcBackPath_trace _ _ _ _ _ _ hx).outward
    (hcBackPath_trace _ _ _ _ _ _ hy).outward (hcActual_noJoin hx hy) order
    (List.mem_reverse.mpr hz) beyond

end TableauFleet

namespace TableauFleet

def HCAboveFloor (f : ℕ → ℕ) (xs : List Cell) : Prop := ∀ z ∈ xs, f z.2 ≤ z.1

def hcAdvanceFloor (f : ℕ → ℕ) (p : Cell) (xs : List Cell) (k : ℕ) : ℕ :=
  max (f k) (hcColumnFloor p xs k)

theorem HCBackTrace.pivot_mem {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    p ∈ xs := by
  induction tr with
  | done => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every internal column has an actual west crossing in the selected
path. Its row certifies every earlier lower bound in that column. -/
theorem hcHistory_le_floor {p a : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) (old : HCAboveFloor f xs) {k : ℕ}
    (lo : p.2 ≤ k) (hi : k ≤ a.2) : f k ≤ hcColumnFloor p xs k := by
  obtain ⟨left,_,cross⟩ := hcColumnFloor_cuts tr
  by_cases eq : k=p.2
  · subst k
    rw [left _ le_rfl]
    exact (old p tr.pivot_mem).trans (Nat.le_succ _)
  · obtain ⟨i,edge,hfloor⟩ := cross k (by omega) hi
    have positive : 0 < k := by omega
    have h := old (i,k-1+1) edge.high_mem
    change f (k-1+1) ≤ i at h
    have e : k-1+1=k := by omega
    rw [e] at h
    omega

theorem hcAdvance_inside {p a z : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) (old : HCAboveFloor f xs) (lo : p.2 ≤ z.2)
    (hi : z.2 ≤ a.2) (floor : hcColumnFloor p xs z.2 ≤ z.1) :
    hcAdvanceFloor f p xs z.2 ≤ z.1 :=
  max_le ((hcHistory_le_floor tr old lo hi).trans floor) floor

/-- A marked east endpoint of a west step is strictly above the new
floor and therefore cannot be touched by any later allowed candidate. -/
theorem hcWest_excluded {p a : Cell} {xs : List Cell} {f : ℕ → ℕ}
    (tr : HCBackTrace p a xs) {i j : ℕ} (edge : HCWestIn i j xs) :
    i < hcAdvanceFloor f p xs (j+1) := by
  have deriv : ∀ {u : Cell} {ys : List Cell}, HCBackTrace p u ys → HCWestIn i j ys →
      hcColumnFloor p ys (j+1)=i+1 := by
    intro u ys walk member
    induction walk with
    | done => cases member with | later _ impossible => cases impossible
    | @step u v tail dir child ih =>
      cases member with
      | here oldTail =>
        obtain ⟨r,he⟩ := child.head
        have hv : v=(i,j) := (List.cons.inj he).1.symm
        subst v
        have last := (hcColumnFloor_cuts child).2.1 (j+1) (Nat.lt_succ_self _)
        change hcColumnFloor p ((i,j)::oldTail) (j+1) + _ = i+1
        simp [last]
      | later _ other =>
        have cap := (child.le_start (i,j+1) other.high_mem).2
        change j+1 ≤ v.2 at cap
        obtain ⟨tail',rfl⟩ := child.head
        change hcColumnFloor p (v::tail') (j+1) + (if v.1 < u.1 ∧ v.2 < j+1 then 1 else 0) = _
        simpa [Nat.not_lt.mpr cap] using ih other
  have h := deriv tr edge
  have upper := le_max_right (f (j+1)) (hcColumnFloor p xs (j+1))
  unfold hcAdvanceFloor
  omega

end TableauFleet

namespace TableauFleet

/-- With the left boundary at the starting column the only possible
backward moves are vertical, so every lower cell reaches the pivot. -/
theorem hcBackPath_sameColumn (μ : YoungDiagram) (t : HCGrid) (p b : Cell)
    (hb : b ∈ μ) (hc : b.2=p.2) (hr : p.1 ≤ b.1) :
    ∃ path, hcBackPath μ.cells t p (μ.cells.card+1) b=some path := by
  have wall : HCBackBarrier μ t p p.2 (fun _ => p.1) :=
    ⟨fun _ _ _ => le_rfl,rfl,by
      intro z _ lo hi row ne
      exact (ne (Prod.ext row (by omega))).elim⟩
  have bound := hcRank_succ_le_card hb
  obtain ⟨ys,hys,_⟩ := hcBackPath_in_barrier wall (μ.cells.card+1) b hb (by omega)
    (by omega) hr (by omega)
  exact ⟨ys,hys⟩

theorem hcNext_edge {s : Finset Cell} {t : HCGrid} {p c b : Cell}
    (h : hcBackNext s t p c = some b) : c=hcRight b ∨ c=hcDown b := by
  by_cases bad : c.1 < p.1 ∨ c.2 < p.2
  · simp [hcBackNext,bad] at h
  cases dir : hcBackDir s t p c with
  | stop => simp [hcBackNext,bad,dir] at h
  | right =>
    have he : (c.1,c.2-1)=b := by simpa [hcBackNext,bad,dir] using h
    have step := hcBackDir_left dir
    rw [←he]
    exact Or.inl (Prod.ext rfl (by change c.2=c.2-1+1; omega))
  | down =>
    have he : (c.1-1,c.2)=b := by simpa [hcBackNext,bad,dir] using h
    have step := hcBackDir_up dir
    rw [←he]
    exact Or.inr (Prod.ext (by change c.1=c.1-1+1; omega) rfl)

theorem hcNext_witness {s : Finset Cell} {t : HCGrid} {p c : Cell} {n : ℕ} {ys : List Cell}
    (hy : hcBackPath s t p n c = some ys) (hne : c≠p) :
    ∃ n' b tail, hcBackNext s t p c = some b ∧ hcBackPath s t p n' b = some tail ∧
      ys=c::tail := by
  cases n with
  | zero => simp [hcBackPath,hne] at hy
  | succ n =>
    rw [hcBackPath_succ,if_neg hne] at hy
    cases hn : hcBackNext s t p c with
    | none => simp [hn] at hy
    | some b =>
      cases ht : hcBackPath s t p n b with
      | none => simp [hn,ht] at hy
      | some tail =>
        refine ⟨n,b,tail,rfl,ht,?_⟩
        simpa [hn,ht] using (hy.symm)

theorem hcNext_outside {s : Finset Cell} {t : HCGrid} {p a c : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (col : a.2 < c.2) (row : a.1 < c.1) :
    hcBackNext s (hcUndoPath xs t) (hcDown p) c = hcBackNext s t p c := by
  have bounds := tr.pivot_le
  have left : (c.1,c.2-1) ∉ xs := by
    intro hm
    have h := (tr.le_start _ hm).1
    change c.1 ≤ a.1 at h
    omega
  have up : (c.1-1,c.2) ∉ xs := by
    intro hm
    have h := (tr.le_start _ hm).2
    change c.2 ≤ a.2 at h
    omega
  have old : ¬ (c.1 < p.1 ∨ c.2 < p.2) := by omega
  have new : ¬ (c.1 < (hcDown p).1 ∨ c.2 < (hcDown p).2) := by
    change ¬ (c.1 < p.1+1 ∨ c.2<p.2)
    omega
  unfold hcBackNext
  rw [if_neg new, if_neg old]
  simp only [hcBackDir,hcRead,hcDown,
    hcUndoPath_off _ _ _ left,hcUndoPath_off _ _ _ up]

/-- Outside the preceding path's last column, the comparison neighbors
are untouched by its slide. Follow the old trace to the first column
inside the barrier, then switch to the barrier totality theorem. -/
private theorem hcFollowLowerBackward {μ : YoungDiagram} {t : HCGrid} {p a : Cell} {xs : List Cell}
    {f : ℕ → ℕ} (tr : HCBackTrace p a xs) (selected_floor : HCAboveFloor f xs)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (fuel : ℕ) (c : Cell) {k : ℕ} {ys : List Cell} (hy : hcBackPath μ.cells t p k c = some ys)
    (hc : c ∈ μ) (lower : a.1 < c.1)
    (outside : ∀ z ∈ ys, a.2 < z.2 → a.1 < z.1) (prior : HCAboveFloor f ys)
    (room : hcRank c ≤ fuel) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) fuel c = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  induction fuel generalizing c k ys with
  | zero =>
    change c.1+c.2 ≤ 0 at room
    omega
  | succ n ih =>
    have pb := tr.pivot_le
    have pc := (hcBackPath_trace _ _ _ _ _ _ hy).pivot_le
    by_cases inside : c.2 ≤ a.2
    · have last := (hcColumnFloor_cuts tr).2.1 (a.2+1) (Nat.lt_succ_self _)
      have mono := hcColumnFloor_mono p xs (show c.2 ≤ a.2+1 by omega)
      obtain ⟨path,hpath,wall⟩ := hcBackPath_in_barrier (hcBarrier_after_path tr t strict)
        (n+1) c hc pc.2 inside (by omega) room
      refine ⟨path,hpath,?_⟩
      intro z hz
      obtain ⟨_,lo,hi,row⟩ := wall z hz
      exact hcAdvance_inside tr selected_floor lo hi row
    have east : a.2 < c.2 := by omega
    have oldne : c≠p := by intro e; have h := congrArg Prod.snd e; omega
    have newne : c≠hcDown p := by
      intro e
      have h := congrArg Prod.snd e
      change c.2=p.2 at h
      omega
    obtain ⟨k',b,tail,move,next,he⟩ := hcNext_witness hy oldne
    have edge := hcNext_edge move
    have inShape : b ∈ μ := by
      rcases edge with rfl | rfl
      · exact μ.up_left_mem le_rfl (Nat.le_succ _) hc
      · exact μ.up_left_mem (Nat.le_succ _) le_rfl hc
    have below : ∀ z ∈ tail, a.2 < z.2 → a.1 < z.1 :=
      fun z hz => outside z (by simpa only [he] using List.mem_cons_of_mem c hz)
    have lb : a.1 < b.1 := by
      by_cases hb : a.2 < b.2
      · have hhead : b ∈ tail := by
          obtain ⟨us,hu⟩ := (hcBackPath_trace _ _ _ _ _ _ next).head
          simp [hu]
        exact below b hhead hb
      · rcases edge with e | e
        · simpa [e,hcRight] using lower
        · have h := congrArg Prod.snd e
          change c.2=b.2 at h
          omega
    have rnew : hcRank b ≤ n := by
      change c.1+c.2 ≤ n+1 at room
      rcases edge with e | e <;> simp [e,hcRight,hcDown] at room <;> unfold hcRank <;> omega
    have past : HCAboveFloor f tail := fun z hz => prior z (by rw [he]; exact List.mem_cons_of_mem c hz)
    obtain ⟨out,done,safe⟩ := ih b next inShape lb below past rnew
    refine ⟨c::out,?_,?_⟩
    · rw [hcBackPath_succ,if_neg newne,hcNext_outside tr east lower,move]
      simp [done]
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        have old := prior c (by rw [he]; exact List.mem_cons_self)
        have last := (hcColumnFloor_cuts tr).2.1 c.2 east
        unfold hcAdvanceFloor
        exact max_le old (by omega)
      · exact safe z hz

/-- Every unchanged candidate strictly below the selected endpoint reaches
the next pivot, even when its original column exceeds the entire former
path's column range. -/
theorem hcUnshiftedCandidate_history {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k b = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : a.1 < b.1)
    (hb : b ∈ μ) {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs) (old : HCAboveFloor f ys)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  have bound := hcRank_succ_le_card hb
  exact hcFollowLowerBackward (hcBackPath_trace _ _ _ _ _ _ hx) selected_floor strict (μ.cells.card+1) b
    hy hb height (fun _ hz hcol => hcOther_beyond_endpoint hx hy order hz hcol) old (by omega)

theorem hcUnshiftedCandidate_reaches {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k b = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : a.1 < b.1)
    (hb : b ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path := by
  obtain ⟨out,done,_⟩ := hcUnshiftedCandidate_history hx hy order height hb (f := fun _ => 0)
    (fun z _ => Nat.zero_le z.1) (fun z _ => Nat.zero_le z.1) strict
  exact ⟨out,done⟩

end TableauFleet

namespace TableauFleet

theorem hcShiftedCandidate_history {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ) {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1)
      (old.1+1,old.2+1) = some path ∧ HCAboveFloor (hcAdvanceFloor f p xs) path := by
  obtain ⟨out,done,wall⟩ := hcShiftedCandidate_reaches hx hy order height ha strict
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  refine ⟨out,done,?_⟩
  intro z hz
  obtain ⟨_,lo,hi,row⟩ := wall z hz
  exact hcAdvance_inside tr selected_floor lo hi row

theorem hcSameColumn_history {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n : ℕ}
    {xs : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hb : b ∈ μ) (hc : b.2=p.2) (hr : p.1+1 ≤ b.1)
    {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  have selected := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨out,done⟩ := hcBackPath_sameColumn μ (hcUndoPath xs t) (hcDown p) b hb hc hr
  have current := hcBackPath_trace _ _ _ _ _ _ done
  refine ⟨out,done,?_⟩
  intro z hz
  have bounds := current.outward.bounds_at (List.mem_reverse.mpr hz)
  change p.1+1 ≤ z.1 ∧ p.2 ≤ z.2 ∧ z.1 ≤ b.1 ∧ z.2 ≤ b.2 at bounds
  have eq : z.2=p.2 := by omega
  have base := (hcColumnFloor_cuts selected).1 p.2 le_rfl
  rw [hcAdvanceFloor,eq,base]
  exact max_le ((selected_floor p selected.pivot_mem).trans (by omega)) bounds.1

/-- A mark set is covered if every marked cell lies above the current
allowed boundary. Previously covered marks stay covered, and a new west
edge contributes its eastern endpoint. -/
def HCMarksCovered (marked : Set Cell) (f : ℕ → ℕ) : Prop :=
  ∀ c ∈ marked, c.1 < f c.2

theorem hcCovered_disjoint {marked : Set Cell} {f : ℕ → ℕ} {xs : List Cell}
    (cover : HCMarksCovered marked f) (path : HCAboveFloor f xs) :
    ∀ c ∈ xs, c ∉ marked := by
  intro c hc hm
  exact (Nat.not_lt_of_ge (path c hc)) (cover c hm)

theorem hcCovered_advance {marked : Set Cell} {f : ℕ → ℕ} {p a : Cell} {xs : List Cell}
    (cover : HCMarksCovered marked f) (tr : HCBackTrace p a xs) :
    HCMarksCovered (marked ∪ {c | ∃ i j, c=(i,j+1) ∧ HCWestIn i j xs})
      (hcAdvanceFloor f p xs) := by
  intro c hm
  rcases hm with old | ⟨i,j,rfl,edge⟩
  · exact (cover c old).trans_le (le_max_left _ _)
  · exact hcWest_excluded tr edge

end TableauFleet

/-! # Support of successful inverse hook–content paths -/

namespace TableauFleet

private theorem hcRead_isSome (s : Finset Cell) (t : HCGrid) (c : Cell) :
    (hcRead s t c).isSome = true ↔ c ∈ s := by
  by_cases h : c ∈ s <;> simp [hcRead, h]

private theorem hcBack_leftPresent {left upper : Option ℤ}
    (ch : hcBackwardChoice left upper = .right) : left.isSome = true := by
  cases left with
  | none => cases upper <;> simp [hcBackwardChoice] at ch
  | some x => rfl

private theorem hcBack_upperPresent {left upper : Option ℤ}
    (ch : hcBackwardChoice left upper = .down) : upper.isSome = true := by
  cases upper with
  | none => cases left <;> simp [hcBackwardChoice] at ch
  | some y => rfl

private theorem hcCheckedStep_mem {s : Finset Cell} {t : HCGrid} {a : Cell}
    {allowed : Prop} [Decidable allowed]
    (h : (if allowed then hcRead s t a else none).isSome = true) : a ∈ s := by
  by_cases yes : allowed
  · exact (hcRead_isSome _ _ _).mp (by simpa [yes] using h)
  · simp [yes] at h

private theorem hcConsMap_mem {s : Finset Cell} {head : Cell} {tail : Option (List Cell)}
    {path : List Cell} (h : tail.map (head :: ·) = some path) (hh : head ∈ s)
    (ht : ∀ xs, tail = some xs → ∀ z ∈ xs, z ∈ s) : ∀ z ∈ path, z ∈ s := by
  cases eq : tail with
  | none => simp [eq] at h
  | some xs =>
    have same : head :: xs = path := by simpa [eq] using h
    subst path
    intro z hz
    rcases List.mem_cons.mp hz with rfl | member
    · exact hh
    · exact ht xs eq z member

/-- Every successfully traced candidate path stays in the diagram. This only
assumes that its first cell is present, independently of any order condition
or of how the entries are extended outside the diagram. -/
theorem hcBackPath_mem (s : Finset Cell) (t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (start : Cell) (path : List Cell) (hs : start ∈ s)
    (h : hcBackPath s t pivot fuel start = some path) : ∀ z ∈ path, z ∈ s := by
  induction fuel generalizing start path with
  | zero =>
    by_cases hit : start = pivot
    · have eq : [start] = path := by simpa [hcBackPath, hit] using h
      subst path
      simpa using hs
    · simp [hcBackPath, hit] at h
  | succ n ih =>
    by_cases hit : start = pivot
    · have eq : [start] = path := by simpa [hcBackPath, hit] using h
      subst path
      simpa using hs
    by_cases bad : start.1 < pivot.1 ∨ start.2 < pivot.2
    · simp [hcBackPath, hit, bad] at h
    cases ch : hcBackwardChoice
      (if pivot.2 < start.2 then hcRead s t (start.1,start.2-1) else none)
      (if 0 < start.1 then hcRead s t (start.1-1,start.2) else none) with
    | stop =>
      simp only [hcBackPath, if_neg hit, if_neg bad, ch] at h
      contradiction
    | right =>
      have memLeft := hcCheckedStep_mem (hcBack_leftPresent ch)
      apply hcConsMap_mem (head := start) (tail := hcBackPath s t pivot n (start.1,start.2-1))
        (path := path) _ hs
      · intro xs eq; exact ih _ _ memLeft eq
      · simpa only [hcBackPath, if_neg hit, if_neg bad, ch] using h
    | down =>
      have memUpper := hcCheckedStep_mem (hcBack_upperPresent ch)
      apply hcConsMap_mem (head := start) (tail := hcBackPath s t pivot n (start.1-1,start.2))
        (path := path) _ hs
      · intro xs eq; exact ih _ _ memUpper eq
      · simpa only [hcBackPath, if_neg hit, if_neg bad, ch] using h

end TableauFleet

/-! # Support and length of the candidate actually chosen by HC* -/

namespace TableauFleet

private theorem hcConsMap_length {head : Cell} {tail : Option (List Cell)}
    {path : List Cell} {n : ℕ} (h : tail.map (head :: ·) = some path)
    (ht : ∀ xs, tail = some xs → xs.length ≤ n + 1) : path.length ≤ (n+1)+1 := by
  cases eq : tail with
  | none => simp [eq] at h
  | some xs =>
    obtain rfl : head :: xs = path := by simpa [eq] using h
    simpa using Nat.succ_le_succ (ht xs eq)

theorem hcBackPath_length (s : Finset Cell) (t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (start : Cell) (path : List Cell)
    (h : hcBackPath s t pivot fuel start = some path) : path.length ≤ fuel + 1 := by
  induction fuel generalizing start path with
  | zero =>
    by_cases hit : start = pivot
    · obtain rfl : [start] = path := by simpa [hcBackPath,hit] using h
      simp
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : start = pivot
    · obtain rfl : [start] = path := by simpa [hcBackPath,hit] using h
      simp
    by_cases bad : start.1 < pivot.1 ∨ start.2 < pivot.2
    · simp [hcBackPath,hit,bad] at h
    cases ch : hcBackwardChoice
      (if pivot.2 < start.2 then hcRead s t (start.1,start.2-1) else none)
      (if 0 < start.1 then hcRead s t (start.1-1,start.2) else none) with
    | stop =>
      simp only [hcBackPath, if_neg hit, if_neg bad, ch] at h
      contradiction
    | right =>
      apply hcConsMap_length (tail := hcBackPath s t pivot n (start.1,start.2-1))
        (head := start)
      · simpa only [hcBackPath, if_neg hit, if_neg bad, ch] using h
      · exact ih _
    | down =>
      apply hcConsMap_length (tail := hcBackPath s t pivot n (start.1-1,start.2))
        (head := start)
      · simpa only [hcBackPath, if_neg hit, if_neg bad, ch] using h
      · exact ih _

private theorem hcOptionMapM_all {α β : Type*} (f : α → Option β) (P : β → Prop)
    (each : ∀ a b, f a = some b → P b) (xs : List α) (ys : List β)
    (eq : xs.mapM f = some ys) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ([] : List β) = ys := by simpa using eq
    simp
  | cons a xs ih =>
    cases hf : f a with
    | none => simp [List.mapM_cons, hf] at eq
    | some b =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hf, ht] at eq
      | some tail =>
        obtain rfl : b :: tail = ys := by simpa [List.mapM_cons, hf, ht] using eq
        intro y hy
        rcases List.mem_cons.mp hy with hy | htail
        · rw [hy]
          exact each a b hf
        · exact ih tail ht y htail

private theorem hcChoose_all (P : List Cell → Prop) (head : List Cell)
    (tail : List (List Cell)) (hh : P head) (ht : ∀ p ∈ tail, P p) :
    P (tail.foldl hcEarlierPath head) := by
  induction tail generalizing head with
  | nil => exact hh
  | cons a tail ih =>
    apply ih
    · have ha := ht a (by simp)
      unfold hcEarlierPath
      split <;> assumption
    · intro p hp; exact ht p (by simp [hp])

/-- The actual (ordered) candidate returned by HC* lies in the shape and has
at most `s.card + 2` vertices, regardless of the input entries. -/
theorem hcPickPath_supported (s : Finset Cell) (t h : HCGrid) (pivot : Cell)
    (path : List Cell) (eq : hcPickPath s t h pivot = some path) :
    (∀ c ∈ path, c ∈ s) ∧ path.length ≤ s.card + 2 := by
  let cells := (hcColumnOrder s).filter fun c =>
    decide (c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0)
  let scan : Cell → Option (List Cell) := fun c =>
    let start := (c.1,pivot.2 + (-(h c)).toNat)
    if start ∈ s then hcBackPath s t pivot (s.card + 1) start else none
  let good : List Cell → Prop := fun xs => (∀ c ∈ xs, c ∈ s) ∧ xs.length ≤ s.card + 2
  have each : ∀ a xs, scan a = some xs → good xs := by
    intro a xs e
    let start := (a.1,pivot.2 + (-(h a)).toNat)
    change (if start ∈ s then hcBackPath s t pivot (s.card + 1) start else none) = some xs at e
    by_cases mem : start ∈ s
    · have trace : hcBackPath s t pivot (s.card + 1) start = some xs := by
        simpa only [if_pos mem] using e
      exact ⟨hcBackPath_mem _ _ _ _ _ _ mem trace, hcBackPath_length _ _ _ _ _ _ trace⟩
    · simp only [if_neg mem] at e
      contradiction
  change (cells.mapM scan).bind (fun ps => match ps with
    | [] => none
    | p :: tail => some (tail.foldl hcEarlierPath p)) = some path at eq
  cases hm : cells.mapM scan with
  | none => simp [hm] at eq
  | some ps =>
    have hp := hcOptionMapM_all scan good each cells ps hm
    cases ps with
    | nil => simp [hm] at eq
    | cons p tail =>
      have chosen : tail.foldl hcEarlierPath p = path := by simpa [hm] using eq
      rw [← chosen]
      exact hcChoose_all good p tail (hp p (by simp)) (fun x hx => hp x (by simp [hx]))

end TableauFleet

namespace TableauFleet

/-- A source enrolled in the actual finite, column-major list. -/
def hcEnrolled (s : Finset Cell) (h : HCGrid) (pivot c : Cell) : Prop :=
  c ∈ hcColumnOrder s ∧ c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0

def hcHookStart (h : HCGrid) (pivot c : Cell) : Cell :=
  (c.1, pivot.2 + (-(h c)).toNat)

/-- A concrete reverse trace from a particular enrolled hook entry. -/
def hcCandidatePath (s : Finset Cell) (t h : HCGrid) (pivot c : Cell)
    (p : List Cell) : Prop :=
  hcEnrolled s h pivot c ∧ hcHookStart h pivot c ∈ s ∧
    hcBackPath s t pivot (s.card + 1) (hcHookStart h pivot c) = some p

private abbrev enrolledList (s : Finset Cell) (h : HCGrid) (pivot : Cell) :=
  (hcColumnOrder s).filter fun c => decide (c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0)

private abbrev trace (s : Finset Cell) (t h : HCGrid) (pivot c : Cell) :=
  if hcHookStart h pivot c ∈ s then hcBackPath s t pivot (s.card+1) (hcHookStart h pivot c)
  else none

private theorem mem_enrolled (s : Finset Cell) (h : HCGrid) (o c : Cell) :
    c ∈ enrolledList s h o ↔ hcEnrolled s h o c := by
  simp [enrolledList, hcEnrolled]

private theorem traced_iff {s : Finset Cell} {t h : HCGrid} {o c : Cell} {p : List Cell}
    (hc : hcEnrolled s h o c) : trace s t h o c = some p ↔ hcCandidatePath s t h o c p := by
  by_cases hin : hcHookStart h o c ∈ s <;> simp [trace, hcCandidatePath, hc, hin]

private theorem mapM_correspondence {α β : Type*} (f : α → Option β)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) :
    (∀ a ∈ xs, ∃ b ∈ ys, f a = some b) ∧ (∀ b ∈ ys, ∃ a ∈ xs, f a = some b) := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ([] : List β) = ys := by simpa using h
    simp
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some rest =>
        obtain rfl : y :: rest = ys := by simpa [List.mapM_cons, hx, ht] using h
        obtain ⟨left, right⟩ := ih rest ht
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ht'
          · exact ⟨y, List.mem_cons_self, hx⟩
          · obtain ⟨b,hb,eq⟩ := left _ ht'
            exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | ht'
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨a,ha,eq⟩ := right _ ht'
            exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

private abbrev atMost (p q : List Cell) := compare (hcPathKey p) (hcPathKey q) ≠ .gt

private theorem atMost_refl (p : List Cell) : atMost p p := by
  simp [atMost, Std.ReflOrd.compare_self]

private theorem atMost_trans {p q r : List Cell} (h : atMost p q) (k : atMost q r) :
    atMost p r :=
  Ordering.ne_gt_iff_isLE.mpr (Std.TransOrd.isLE_trans
    (Ordering.ne_gt_iff_isLE.mp h) (Ordering.ne_gt_iff_isLE.mp k))

private theorem earlier_bounds (p q : List Cell) :
    atMost (hcEarlierPath p q) p ∧ atMost (hcEarlierPath p q) q := by
  by_cases h : compare (hcPathKey p) (hcPathKey q) = .gt
  · have swap := Std.OrientedOrd.eq_swap (a := hcPathKey q) (b := hcPathKey p)
    rw [h] at swap
    rw [hcEarlierPath, if_pos h]
    exact ⟨by simp [atMost, swap], atMost_refl q⟩
  · rw [hcEarlierPath, if_neg h]
    exact ⟨atMost_refl p, h⟩

private theorem fold_minimum (first : List Cell) (tail : List (List Cell)) :
    tail.foldl hcEarlierPath first ∈ first :: tail ∧
      ∀ q ∈ first :: tail, atMost (tail.foldl hcEarlierPath first) q := by
  induction tail generalizing first with
  | nil => exact ⟨by simp, by simp⟩
  | cons a tail ih =>
    let picked := hcEarlierPath first a
    obtain ⟨member, minimal⟩ := ih picked
    have which : picked = first ∨ picked = a := by
      dsimp [picked, hcEarlierPath]
      split <;> simp
    obtain ⟨h₁,h₂⟩ := earlier_bounds first a
    constructor
    · rcases List.mem_cons.mp member with h | h
      · rcases which with hw | hw
        · exact List.mem_cons.mpr (Or.inl (h.trans hw))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h.trans hw))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro q hq
      have hp := minimal picked List.mem_cons_self
      rcases List.mem_cons.mp hq with rfl | other
      · exact atMost_trans hp h₁
      · rcases List.mem_cons.mp other with rfl | hr
        · exact atMost_trans hp h₂
        · exact minimal _ (List.mem_cons_of_mem _ hr)

/-- The selected path is a trace from an actual nonpositive hook cell.
Every enrolled hook yields its full trace, and the selected key precedes or
equals its key in the comparison used by the algorithm. -/
theorem hcPickPath_minimum (s : Finset Cell) (t h : HCGrid) (o : Cell) (p : List Cell)
    (picked : hcPickPath s t h o = some p) :
    (∃ c, hcCandidatePath s t h o c p) ∧
    ∀ c, hcEnrolled s h o c → ∃ q, hcCandidatePath s t h o c q ∧
      compare (hcPathKey p) (hcPathKey q) ≠ .gt := by
  change ((enrolledList s h o).mapM (trace s t h o)).bind (fun ps => match ps with
    | [] => none | first :: tail => some (tail.foldl hcEarlierPath first)) = some p at picked
  cases hs : (enrolledList s h o).mapM (trace s t h o) with
  | none => simp [hs] at picked
  | some paths =>
    obtain ⟨fromCell, fromPath⟩ := mapM_correspondence _ _ _ hs
    cases paths with
    | nil => simp [hs] at picked
    | cons first tail =>
      have chosen : tail.foldl hcEarlierPath first = p := by simpa [hs] using picked
      obtain ⟨hm,hl⟩ := fold_minimum first tail
      rw [chosen] at hm hl
      constructor
      · obtain ⟨c, hc, e⟩ := fromPath p hm
        exact ⟨c, (traced_iff ((mem_enrolled _ _ _ _).mp hc)).mp e⟩
      · intro c hc
        obtain ⟨q,hq,e⟩ := fromCell c ((mem_enrolled _ _ _ _).mpr hc)
        exact ⟨q, (traced_iff hc).mp e, hl q hq⟩

theorem hcPickPath_le_candidate {s : Finset Cell} {t h : HCGrid} {o c : Cell} {p q : List Cell}
    (picked : hcPickPath s t h o = some p) (hq : hcCandidatePath s t h o c q) :
    compare (hcPathKey p) (hcPathKey q) ≠ .gt := by
  obtain ⟨q', hq', hle⟩ := (hcPickPath_minimum s t h o p picked).2 c hq.1
  have eq := Option.some.inj (hq'.2.2.symm.trans hq.2.2)
  exact eq ▸ hle

end TableauFleet

namespace TableauFleet

/-- The exact hook component installed by a successful extraction. -/
def hcUnrecordGrid (p a : Cell) (h : HCGrid) : HCGrid := fun c =>
  if c.2 = p.2 then
    hcUnrecord p.1 a.1 (fun i => h (i,p.2)) c.1
  else h c

/-- At the next pivot in the same column, an enrolled hook is either the
new zero from an old +1, the diagonal translate of a nonpositive old hook,
or an unchanged source below the preceding path endpoint. -/
theorem hcEnrolled_after_unrecord {μ : YoungDiagram} {p a c : Cell} {h : HCGrid}
    (hc : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) c) :
    ((p.1 < c.1 ∧ c.1 ≤ a.1 ∧ h (c.1-1,p.2) = 1 ∧
      hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = c) ∨
     (∃ d : Cell, d.1 < a.1 ∧ hcEnrolled μ.cells h p d ∧
       hcHookStart (hcUnrecordGrid p a h) (hcDown p) c =
         ((hcHookStart h p d).1+1,(hcHookStart h p d).2+1)) ∨
     (a.1 < c.1 ∧ hcEnrolled μ.cells h p c ∧
       hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = hcHookStart h p c)) := by
  obtain ⟨listed, column, lower, neg⟩ := hc
  change c.2 = p.2 at column
  change p.1 + 1 ≤ c.1 at lower
  by_cases inside : c.1 ≤ a.1
  · have interval : p.1 ≤ c.1 ∧ c.1 ≤ a.1 := ⟨by omega, inside⟩
    have different : c.1 ≠ p.1 := by omega
    have value : hcUnrecordGrid p a h c = h (c.1-1,p.2) - 1 := by
      simp [hcUnrecordGrid, hcUnrecord, column, interval, different]
    rw [value] at neg
    by_cases one : h (c.1-1,p.2) = 1
    · left
      refine ⟨by omega, inside, one, ?_⟩
      apply Prod.ext
      · rfl
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat = c.2
        rw [value, one]
        simpa using column.symm
    · right; left
      let d : Cell := (c.1-1,p.2)
      have member : d ∈ μ := by
        have cm : c ∈ μ := hcColumnOrder_mem.mp listed
        exact μ.up_left_mem (Nat.sub_le _ _) (by omega : p.2 ≤ c.2) cm
      refine ⟨d, by change c.1-1 < a.1; omega,
        ⟨hcColumnOrder_mem.mpr member,rfl,by change p.1 ≤ c.1-1; omega,
          by change h (c.1-1,p.2) ≤ 0; omega⟩, ?_⟩
      apply Prod.ext
      · change c.1 = (c.1-1)+1; omega
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat =
          p.2 + (-(h (c.1-1,p.2))).toNat + 1
        rw [value]
        omega
  · right; right
    have outside : ¬ (p.1 ≤ c.1 ∧ c.1 ≤ a.1) := fun h => inside h.2
    have value : hcUnrecordGrid p a h c = h c := by
      simp only [hcUnrecordGrid, if_pos column, hcUnrecord, if_neg outside]
      exact congrArg h (Prod.ext rfl column.symm)
    exact ⟨by omega, ⟨listed, column, by omega, value ▸ neg⟩, by
      apply Prod.ext
      · rfl
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat = p.2 + (-(h c)).toNat
        rw [value]⟩

end TableauFleet

namespace TableauFleet

/-- Decode the actual digit stream from a common starting cell. The value
at malformed/empty suffixes is immaterial for keys of outward paths. -/
def hcDecodePathKey (a : Cell) : List ℕ → List Cell
  | 0 :: rest => a :: hcDecodePathKey (hcRight a) rest
  | 2 :: rest => a :: hcDecodePathKey (hcDown a) rest
  | _ => [a]

private theorem outward_cons {z a : Cell} {xs : List Cell} (p : HCOutPath z a xs) :
    ∃ tail, xs = a :: tail := by
  cases p <;> exact ⟨_, rfl⟩

theorem HCOutPath.decode_key {z a : Cell} {xs : List Cell} (p : HCOutPath z a xs) :
    hcDecodePathKey a (hcPathKeyAux xs) = xs := by
  induction p with
  | done => rfl
  | @step a b xs move next ih =>
    obtain ⟨tail, rfl⟩ := outward_cons next
    rcases move with rfl | rfl
    · have first : hcPathKeyAux (a :: hcRight a :: tail) =
          0 :: hcPathKeyAux (hcRight a :: tail) := by simp [hcPathKeyAux, hcRight]
      rw [first]
      exact congrArg (List.cons a) ih
    · have first : hcPathKeyAux (a :: hcDown a :: tail) =
          2 :: hcPathKeyAux (hcDown a :: tail) := by simp [hcPathKeyAux, hcDown]
      rw [first]
      exact congrArg (List.cons a) ih

/-- The endpoint and the grid may differ. A common pivot and a common key
determine the entire successful reverse trace. -/
theorem hcBackPath_eq_of_key_eq {s₁ s₂ : Finset Cell} {t₁ t₂ : HCGrid} {o a b : Cell}
    {k l : ℕ} {p q : List Cell} (hp : hcBackPath s₁ t₁ o k a = some p)
    (hq : hcBackPath s₂ t₂ o l b = some q) (keys : hcPathKey p = hcPathKey q) : p = q := by
  have dp := (hcBackPath_trace s₁ t₁ o k a p hp).outward.decode_key
  have dq := (hcBackPath_trace s₂ t₂ o l b q hq).outward.decode_key
  apply List.reverse_inj.mp
  exact dp.symm.trans ((congrArg (hcDecodePathKey o) keys).trans dq)

private theorem mapM_some_of_total {A B : Type*} (f : A → Option B) (xs : List A)
    (total : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := total a List.mem_cons_self
    obtain ⟨ys, hy⟩ := ih (fun x hx => total x (List.mem_cons_of_mem a hx))
    exact ⟨b::ys, by simp [List.mapM_cons, hb, hy]⟩

/-- When every enrolled source has a trace and there is at least one
enrolled source, the actual traversal and selection succeed. -/
theorem hcPickPath_exists_of_total {s : Finset Cell} {t h : HCGrid} {o c : Cell}
    (enrolled : hcEnrolled s h o c)
    (total : ∀ x, hcEnrolled s h o x → ∃ q, hcCandidatePath s t h o x q) :
    ∃ p, hcPickPath s t h o = some p := by
  let cells := (hcColumnOrder s).filter fun x =>
    decide (x.2 = o.2 ∧ o.1 ≤ x.1 ∧ h x ≤ 0)
  let f (x : Cell) := if hcHookStart h o x ∈ s then
    hcBackPath s t o (s.card+1) (hcHookStart h o x) else none
  have mem (x : Cell) : x ∈ cells ↔ hcEnrolled s h o x := by simp [cells, hcEnrolled]
  have all : ∀ x ∈ cells, ∃ q, f x = some q := by
    intro x hx
    obtain ⟨q, tr⟩ := total x ((mem x).mp hx)
    exact ⟨q, by simpa only [f, if_pos tr.2.1] using tr.2.2⟩
  have hc : c ∈ cells := (mem c).mpr enrolled
  change ∃ p, (cells.mapM f).bind (fun ps => match ps with
    | [] => none | first::tail => some (tail.foldl hcEarlierPath first)) = some p
  cases he : cells with
  | nil => simp [he] at hc
  | cons a tail =>
    have hf : ∃ b, f a = some b := all a (by simp [he])
    obtain ⟨b, hb⟩ := hf
    obtain ⟨ys, hys⟩ := mapM_some_of_total f tail
      (fun x hx => all x (by simpa [he] using (List.mem_cons_of_mem a hx)))
    exact ⟨ys.foldl hcEarlierPath b, by simp [List.mapM_cons, hb, hys]⟩

/-- Any enrolled successful path whose key precedes or ties all enrolled
paths is the actual output of HC*, provided every enrolled source succeeds.
There is no uniqueness hypothesis on the keys. -/
theorem hcPickPath_eq_of_minimum {s : Finset Cell} {t h : HCGrid} {o c : Cell} {q : List Cell}
    (hq : hcCandidatePath s t h o c q)
    (total : ∀ x, hcEnrolled s h o x → ∃ p, hcCandidatePath s t h o x p)
    (least : ∀ x p, hcCandidatePath s t h o x p →
      compare (hcPathKey q) (hcPathKey p) ≠ .gt) :
    hcPickPath s t h o = some q := by
  obtain ⟨p, picked⟩ := hcPickPath_exists_of_total hq.1 total
  obtain ⟨d, hp⟩ := (hcPickPath_minimum s t h o p picked).1
  have h₁ := hcPickPath_le_candidate picked hq
  have h₂ := least d p hp
  have eq : hcPathKey p = hcPathKey q := Std.LawfulEqOrd.compare_eq_iff_eq.mp
    (Std.OrientedCmp.isLE_antisymm (Ordering.ne_gt_iff_isLE.mp h₁)
      (Ordering.ne_gt_iff_isLE.mp h₂))
  exact (hcBackPath_eq_of_key_eq hp.2.2 hq.2.2 eq) ▸ picked

end TableauFleet

namespace TableauFleet

/-- The upper hook bounds alone ensure that every in-shape pivot has a
nonpositive candidate in its column, including after offsets are unrecorded. -/
def HCHookUpper (μ : YoungDiagram) (h : HCGrid) : Prop :=
  ∀ c ∈ μ.cells, h c ≤ (hcLeg μ.cells c : ℤ)

/-- Evaluation on the pivot column with both product projections reduced. -/
theorem hcUnrecordGrid_on_col (p a : Cell) (h : HCGrid) (i : ℕ) :
    hcUnrecordGrid p a h (i,p.2) =
      (if p.1 ≤ i ∧ i ≤ a.1 then
        if i = p.1 then 0 else h (i-1,p.2) - 1
       else h (i,p.2)) := by
  change (if p.2 = p.2 then _ else _) = _
  exact if_pos rfl

theorem hcUnrecord_upper {μ : YoungDiagram} {p a : Cell} {h : HCGrid}
    (upper : HCHookUpper μ h) : HCHookUpper μ (hcUnrecordGrid p a h) := by
  rintro ⟨i,j⟩ hc
  by_cases hj : j = p.2
  · subst j
    by_cases hi : p.1 ≤ i ∧ i ≤ a.1
    · by_cases eq : i = p.1
      · rw [hcUnrecordGrid_on_col, if_pos hi, if_pos eq]
        exact_mod_cast Nat.zero_le (hcLeg μ.cells (i,p.2))
      · have old : (i-1,p.2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
        have hb := upper _ old
        have len : i < μ.colLen p.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
        rw [hcLeg_colLen] at hb ⊢
        rw [hcUnrecordGrid_on_col, if_pos hi, if_neg eq]
        omega
    · rw [hcUnrecordGrid_on_col, if_neg hi]
      exact upper (i,p.2) hc
  · simpa [hcUnrecordGrid,hj] using upper (i,j) hc

theorem hcEnrolled_exists_of_upper {μ : YoungDiagram} {h : HCGrid} {p : Cell}
    (hp : p ∈ μ) (upper : HCHookUpper μ h) : ∃ c, hcEnrolled μ.cells h p c := by
  let i := μ.colLen p.2 - 1
  have plen : p.1 < μ.colLen p.2 := YoungDiagram.mem_iff_lt_colLen.mp hp
  have idx : i < μ.colLen p.2 := by dsimp [i]; omega
  have cell : (i,p.2) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr idx
  have hb := upper _ cell
  rw [hcLeg_colLen] at hb
  refine ⟨(i,p.2), hcColumnOrder_mem.mpr cell, rfl, ?_, ?_⟩
  · change p.1 ≤ μ.colLen p.2 - 1; omega
  · dsimp [i] at hb ⊢
    omega

/-- The lower hook bound places the encoded endpoint inside its actual row. -/
theorem hcHookStart_mem_of_admissible {μ : YoungDiagram} {h : HCGrid} {p c : Cell}
    (admissible : HCHookAdmissible μ h) (hc : hcEnrolled μ.cells h p c) :
    hcHookStart h p c ∈ μ := by
  obtain ⟨listed, col, _, neg⟩ := hc
  have member : c ∈ μ := hcColumnOrder_mem.mp listed
  have lower := (admissible c member).1
  have row : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp member
  rcases c with ⟨i,j⟩
  rw [hcArm_rowLen] at lower
  apply YoungDiagram.mem_iff_lt_rowLen.mpr
  change p.2 + (-(h (i,j))).toNat < μ.rowLen i
  change j = p.2 at col
  change j < μ.rowLen i at row
  omega

/-- A top-row pivot with admissible hook data always has an actual selected
reverse path, for any grid of entries. -/
theorem hcPickPath_firstRow {μ : YoungDiagram} (t : HCGrid) {h : HCGrid} (j : ℕ)
    (member : (0,j) ∈ μ) (admissible : HCHookAdmissible μ h) :
    ∃ path, hcPickPath μ.cells t h (0,j) = some path := by
  obtain ⟨c,hc⟩ := hcEnrolled_exists_of_upper member (fun z hz => (admissible z hz).2)
  apply hcPickPath_exists_of_total hc
  intro z hz
  have hm := hcHookStart_mem_of_admissible admissible hz
  obtain ⟨path, hp⟩ := hcBackPath_firstRow t j (hcHookStart h (0,j) z) hm
    (by change j ≤ j + _; omega)
  exact ⟨path, hz, hm, hp⟩

end TableauFleet

namespace TableauFleet

/-- Every newly enrolled hook reaches the next pivot, using the actual
unrecorded hooks and the actual grid obtained by undoing the selected path. -/
theorem hcCandidates_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (c : Cell) (hc : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) c) :
    ∃ path, hcCandidatePath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) c path := by
  rcases hcEnrolled_after_unrecord hc with z | shifted | same
  · have member : c ∈ μ := hcColumnOrder_mem.mp hc.1
    obtain ⟨path, hp⟩ := hcBackPath_sameColumn μ (hcUndoPath xs t) (hcDown p) c member hc.2.1 hc.2.2.1
    exact ⟨path, hc, z.2.2.2.symm ▸ member, z.2.2.2.symm ▸ hp⟩
  · obtain ⟨d, high, hd, eq⟩ := shifted
    obtain ⟨old, ho, order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 d hd
    obtain ⟨path, hpath, _⟩ := hcShiftedCandidate_reaches hx ho.2.2 order high ha strict
    obtain ⟨member,_,_⟩ := hcShiftedCandidate_safe hx ho.2.2 order high ha
    exact ⟨path, hc, eq.symm ▸ member, eq.symm ▸ hpath⟩
  · obtain ⟨below, hold, eq⟩ := same
    obtain ⟨old, ho, order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 c hold
    obtain ⟨path, hpath⟩ := hcUnshiftedCandidate_reaches hx ho.2.2 order below ho.2.1 strict
    exact ⟨path, hc, eq.symm ▸ ho.2.1, eq.symm ▸ hpath⟩

/-- Unrecording the selected path preserves both hook bounds. The lower
bound is recovered from the in-shape endpoint for each new negative hook. -/
theorem hcHookAdmissible_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (old : HCHookAdmissible μ h) : HCHookAdmissible μ (hcUnrecordGrid p a h) := by
  rintro ⟨i,j⟩ member
  refine ⟨?_, hcUnrecord_upper (fun c hc => (old c hc).2) _ member⟩
  by_cases same : j = p.2
  · subst j
    by_cases hin : p.1 ≤ i ∧ i ≤ a.1
    · by_cases start : i = p.1
      · have reset : hcUnrecordGrid p a h (i,p.2) = 0 := by
          rw [hcUnrecordGrid_on_col, if_pos hin, if_pos start]
        rw [reset]
        omega
      · by_cases nonpos : hcUnrecordGrid p a h (i,p.2) ≤ 0
        · have enrolled : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) (i,p.2) :=
            ⟨hcColumnOrder_mem.mpr member,rfl,by change p.1+1 ≤ i; omega,nonpos⟩
          obtain ⟨q,candidate⟩ := hcCandidates_after_pick picked hx ha strict _ enrolled
          have bound := YoungDiagram.mem_iff_lt_rowLen.mp candidate.2.1
          change p.2 + (-(hcUnrecordGrid p a h (i,p.2))).toNat < μ.rowLen i at bound
          rw [hcArm_rowLen]
          omega
        · omega
    · rw [hcUnrecordGrid_on_col, if_neg hin]
      exact (old (i,p.2) member).1
  · simpa [hcUnrecordGrid,same] using (old (i,j) member).1

/-- A whole HC* induction step down a column. The endpoint is supplied
by the genuine selected path, its row is used to roll the hook entries,
both hook bounds persist, and the next actual picker returns a path. -/
theorem hcPickPath_next {μ : YoungDiagram} {t h : HCGrid} {p : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs) (next : hcDown p ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (admissible : HCHookAdmissible μ h) :
    ∃ a tail, xs = a::tail ∧
      HCHookAdmissible μ (hcUnrecordGrid p a h) ∧
      ∃ path, hcPickPath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) = some path := by
  obtain ⟨d, hd⟩ := (hcPickPath_minimum μ.cells t h p xs picked).1
  let a := hcHookStart h p d
  obtain ⟨tail, head⟩ := (hcBackPath_trace _ _ _ _ _ _ hd.2.2).head
  have adm := hcHookAdmissible_after_pick picked hd.2.2 hd.2.1 strict admissible
  obtain ⟨c, enrolled⟩ := hcEnrolled_exists_of_upper next (fun c hc => (adm c hc).2)
  exact ⟨a, tail, head, adm, hcPickPath_exists_of_total enrolled
    (hcCandidates_after_pick picked hd.2.2 hd.2.1 strict)⟩

end TableauFleet

namespace TableauFleet

theorem hcGridEdge_rank {a b : Cell} (h : b = hcRight a ∨ b = hcDown a) :
    hcRank b = hcRank a + 1 := by
  rcases h with rfl | rfl <;> simp [hcRank,hcRight,hcDown] <;> omega

/-- A reverse path remembers which direction was actually selected on its
static input grid at each of its vertices. -/
inductive HCBackReads (s : Finset Cell) (t : HCGrid) (p : Cell) : Cell → List Cell → Prop
  | done : HCBackReads s t p p [p]
  | west {b : Cell} {xs : List Cell} (dir : hcBackDir s t p (hcRight b) = .right)
      (tail : HCBackReads s t p b xs) : HCBackReads s t p (hcRight b) (hcRight b :: xs)
  | north {b : Cell} {xs : List Cell} (dir : hcBackDir s t p (hcDown b) = .down)
      (tail : HCBackReads s t p b xs) : HCBackReads s t p (hcDown b) (hcDown b :: xs)

theorem HCBackReads.trace {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCBackReads s t p a xs) : HCBackTrace p a xs := by
  induction h with
  | done => exact .done
  | west _ _ ih => exact .step (Or.inl rfl) ih
  | north _ _ ih => exact .step (Or.inr rfl) ih

theorem HCBackReads.length_rank {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCBackReads s t p a xs) : xs.length + hcRank p = hcRank a + 1 := by
  induction h with
  | done => simp [Nat.add_comm]
  | @west b ys _ _ ih =>
    have q := hcGridEdge_rank (a := b) (b := hcRight b) (Or.inl rfl)
    simp only [List.length_cons]; omega
  | @north b ys _ _ ih =>
    have q := hcGridEdge_rank (a := b) (b := hcDown b) (Or.inr rfl)
    simp only [List.length_cons]; omega

theorem hcBackPath_reads (s : Finset Cell) (t : HCGrid) (p : Cell) (fuel : ℕ)
    (a : Cell) (xs : List Cell) (h : hcBackPath s t p fuel a = some xs) :
    HCBackReads s t p a xs := by
  induction fuel generalizing a xs with
  | zero =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ HCBackReads.done
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ HCBackReads.done
    by_cases bad : a.1 < p.1 ∨ a.2 < p.2
    · simp [hcBackPath,hit,bad] at h
    cases choice : hcBackDir s t p a with
    | stop =>
      unfold hcBackDir at choice
      simp only [hcBackPath,if_neg hit,if_neg bad,choice] at h
      contradiction
    | right =>
      let b : Cell := (a.1, a.2-1)
      have col := hcBackDir_left choice
      have ab : a = hcRight b := Prod.ext rfl (by change a.2 = a.2-1+1; omega)
      have hh : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at choice
        simpa only [hcBackPath,if_neg hit,if_neg bad,choice] using h
      cases ht : hcBackPath s t p n b with
      | none => simp [ht] at hh
      | some ys =>
        have out : a :: ys = xs := by simpa [ht] using hh
        have step := HCBackReads.west (b := b) (ab ▸ choice) (ih b ys ht)
        simpa only [← ab, out] using step
    | down =>
      let b : Cell := (a.1-1, a.2)
      have row := hcBackDir_up choice
      have ab : a = hcDown b := Prod.ext (by change a.1 = a.1-1+1; omega) rfl
      have hh : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at choice
        simpa only [hcBackPath,if_neg hit,if_neg bad,choice] using h
      cases ht : hcBackPath s t p n b with
      | none => simp [ht] at hh
      | some ys =>
        have out : a :: ys = xs := by simpa [ht] using hh
        have step := HCBackReads.north (b := b) (ab ▸ choice) (ih b ys ht)
        simpa only [← ab, out] using step

theorem hcUndoEdge_lower {a b : Cell} (e : a = hcRight b ∨ a = hcDown b) (t : HCGrid) (z : Cell)
    (hz : hcRank z < hcRank b) : hcUndoEdge a b t z = t z := by
  have rk := hcGridEdge_rank e
  have zb : z ≠ b := fun h => by subst z; omega
  have za : z ≠ a := fun h => by subst z; omega
  simp [hcUndoEdge,zb,za]

theorem hcUndoRight_value (b : Cell) (t : HCGrid) :
    hcUndoEdge (hcRight b) b t (hcRight b) = t b - 1 := by
  obtain ⟨i,j⟩ := b
  simp [hcUndoEdge,hcRight]

theorem hcUndoDown_value (b : Cell) (t : HCGrid) :
    hcUndoEdge (hcDown b) b t (hcDown b) = t b + 1 := by
  obtain ⟨i,j⟩ := b
  simp [hcUndoEdge,hcDown]

end TableauFleet

namespace TableauFleet

def HCWestWritten (xs : List Cell) (z : Cell) : Prop :=
  ∃ i j, z = (i,j+1) ∧ HCWestIn i j xs

theorem HCBackTrace.start_mem {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs) :
    a ∈ xs := by obtain ⟨rest,rfl⟩ := h.head; simp

theorem HCBackTrace.pivot_le_member {p a z : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (hz : z ∈ xs) : p.1 ≤ z.1 ∧ p.2 ≤ z.2 := by
  induction tr with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    exact ⟨le_rfl,le_rfl⟩
  | @step a b ys e tail ih =>
    rcases List.mem_cons.mp hz with rfl | ht
    · exact (HCBackTrace.step e tail).pivot_le
    · exact ih ht

theorem hcUndo_source_untouched {p a b y z : Cell} {xs : List Cell}
    (tr : HCBackTrace p b xs) (ab : a = hcRight b ∨ a = hcDown b) (yz : z = hcRight y ∨ z = hcDown y) (hz : z ∈ xs)
    (t : HCGrid) : hcUndoEdge a b t y = t y := by
  have bnd := tr.le_start z hz
  have bz : hcRank z ≤ hcRank b := by unfold hcRank; omega
  have yr := hcGridEdge_rank yz
  exact hcUndoEdge_lower ab t y (by omega)

/-- Exact possible origins of an output entry. A nonspecial entry shifts
only once along a path, horizontally with weight minus one or vertically
with weight plus one. -/
theorem hcUndoPath_sources {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (t : HCGrid) (z : Cell) :
    (z = p ∧ hcUndoPath xs t z = t a) ∨
    (z ∉ xs ∧ hcUndoPath xs t z = t z) ∨
    (∃ b ∈ xs, z = hcRight b ∧ HCWestWritten xs z ∧ hcUndoPath xs t z = t b - 1) ∨
    (∃ b ∈ xs, z ∈ xs ∧ z = hcDown b ∧ hcUndoPath xs t z = t b + 1) := by
  induction tr generalizing t with
  | done => by_cases h : z = p
            · exact Or.inl ⟨h,by simp [hcUndoPath,h]⟩
            · exact Or.inr (Or.inl ⟨by simp [h],rfl⟩)
  | @step a b ys edge tail ih =>
    have e : a = hcRight b ∨ a = hcDown b := edge
    have bmem := tail.start_mem
    let next := hcUndoEdge a b t
    rw [hcUndoPath_peel tail]
    rcases ih next with ⟨zp,h⟩ | ⟨free,h⟩ | ⟨c,hc,zc,w,h⟩ | ⟨c,hc,zh,zc,h⟩
    · exact Or.inl ⟨zp,by simpa [next,hcUndoEdge] using h⟩
    · by_cases za : z = a
      · subst z
        rcases edge with rfl | rfl
        · right; right; left
          refine ⟨b,List.mem_cons_of_mem _ bmem,rfl,?_,?_⟩
          · obtain ⟨rest,rfl⟩ := tail.head
            exact ⟨b.1,b.2,rfl,HCWestIn.here rest⟩
          · simpa only [next,hcUndoRight_value] using h
        · right; right; right
          exact ⟨b,List.mem_cons_of_mem _ bmem,(by simp),rfl,by simpa only [next,hcUndoDown_value] using h⟩
      · have zb : z ≠ b := fun he => free (he.symm ▸ bmem)
        exact Or.inr (Or.inl ⟨by simp [za,free],by simpa [next,hcUndoEdge,za,zb] using h⟩)
    · have zh : z ∈ ys := by
        obtain ⟨i,j,hpos,west⟩ := w
        exact hpos.symm ▸ west.high_mem
      have same := hcUndo_source_untouched tail e (Or.inl zc) zh t
      obtain ⟨i,j,hpos,west⟩ := w
      exact Or.inr (Or.inr (Or.inl ⟨c,List.mem_cons_of_mem _ hc,zc,
        ⟨i,j,hpos,HCWestIn.later a west⟩,by simpa only [next,same] using h⟩))
    · have same := hcUndo_source_untouched tail e (Or.inr zc) zh t
      exact Or.inr (Or.inr (Or.inr ⟨c,List.mem_cons_of_mem _ hc,List.mem_cons_of_mem _ zh,zc,
        by simpa only [next,same] using h⟩))

theorem HCBackTrace.undo_pivot {p origin : Cell} {path : List Cell}
    (tr : HCBackTrace p origin path) (t : HCGrid) : hcUndoPath path t p = t origin := by
  induction tr generalizing t with
  | done => rfl
  | @step a b xs edge tail ih =>
    rw [hcUndoPath_peel tail, ih]
    simp [hcUndoEdge]

end TableauFleet

namespace TableauFleet

/-- The ordinary numerical bounds during a single column of the reverse
scan. Only previously written eastern endpoints may be one unit below
the sharp row bound. -/
structure HCOCBounds (s : Finset Cell) (k column : ℕ) (marked : Set Cell) (t : HCGrid) : Prop where
  upper : ∀ z ∈ s, t z ≤ (k : ℤ)
  weak : ∀ z ∈ s, (z.1 : ℤ) - column ≤ t z
  sharp : ∀ z ∈ s, z ∉ marked → 1 + (z.1 : ℤ) - column ≤ t z

theorem hcTableau_rowLower {shape : YoungDiagram} {k : ℕ} (T : HCTableau shape k)
    (i j : ℕ) (hi : (i,j) ∈ shape.cells) : 1 + (i : ℤ) ≤ T.entry i j := by
  induction i with
  | zero => simpa using T.positive 0 j
  | succ i ih =>
    have hp : (i,j) ∈ shape.cells := shape.up_left_mem (Nat.le_succ i) le_rfl hi
    have old : 1 + (i : ℤ) ≤ T.entry i j := ih hp
    have next : T.entry i j < T.entry (i+1) j := T.cols (Nat.lt_succ_self i) hi
    calc
      1 + ((i+1 : ℕ) : ℤ) = (1 + (i : ℤ)) + 1 := by push_cast; omega
      _ ≤ T.entry i j + 1 := by omega
      _ ≤ T.entry (i+1) j := by omega

theorem hcOC_initial {shape : YoungDiagram} {k : ℕ} (T : HCTableau shape k) :
    HCOCBounds shape.cells k 0 ∅ (hcTableauGrid T) := by
  constructor
  · rintro ⟨i,j⟩ hi
    exact T.bounded i j hi
  · rintro ⟨i,j⟩ hi
    have := hcTableau_rowLower T i j hi
    change (i : ℤ) - 0 ≤ T.entry i j
    omega
  · rintro ⟨i,j⟩ hi _
    change 1 + (i : ℤ) - 0 ≤ T.entry i j
    simpa only [sub_zero] using hcTableau_rowLower T i j hi

theorem hcOC_next_column {s : Finset Cell} {k j j' : ℕ} {marked : Set Cell} {t : HCGrid}
    (h : HCOCBounds s k j marked t) (hinc : j < j') :
    HCOCBounds s k j' ∅ t := by
  refine ⟨h.upper,fun z hz => ?_,fun z hz _ => ?_⟩
  all_goals have low := h.weak z hz; omega

/-- Advance the numerical OC* invariant by one actual backward path. The
floor invariant from the path-selection proof supplies precisely avoidance
of earlier horizontal writes in this pivot column. -/
theorem hcOC_advance {shape : YoungDiagram} {k : ℕ} {p origin : Cell} {path : List Cell}
    {marked A : Set Cell} (tr : HCBackTrace p origin path) (t : HCGrid)
    (inShape : ∀ z ∈ path, z ∈ shape.cells) (inActive : ∀ z ∈ path, z ∈ A)
    (ord : HCOrdered A (hcNormal t)) (old : HCOCBounds shape.cells k p.2 marked t)
    (clean : ∀ z ∈ path, z ∉ marked) :
    HCOCBounds shape.cells k p.2 (marked ∪ {z | HCWestWritten path z}) (hcUndoPath path t) ∧
      (1 + (p.1 : ℤ) - p.2 ≤ hcUndoPath path t p ∧ hcUndoPath path t p ≤ k) := by
  have originIn := tr.start_mem
  have oLower := old.sharp origin (inShape _ originIn) (clean _ originIn)
  have oUpper := old.upper origin (inShape _ originIn)
  have po := tr.pivot_le
  have all (z : Cell) (hz : z ∈ shape.cells) :
      hcUndoPath path t z ≤ (k : ℤ) ∧
      (z.1 : ℤ) - p.2 ≤ hcUndoPath path t z ∧
      (z ∉ marked ∪ {u | HCWestWritten path u} →
        1 + (z.1 : ℤ) - p.2 ≤ hcUndoPath path t z) := by
    rcases hcUndoPath_sources tr t z with ⟨rfl,h⟩ | ⟨_,h⟩ | ⟨b,hb,hz',write,h⟩ |
      ⟨b,hb,hm,hz',h⟩
    · rw [h]
      exact ⟨oUpper,by omega,fun _ => by omega⟩
    · rw [h]
      exact ⟨old.upper z hz,old.weak z hz,fun hfree => old.sharp z hz
        (fun hbad => hfree (Or.inl hbad))⟩
    · have lo := old.sharp b (inShape _ hb) (clean _ hb)
      have up := old.upper b (inShape _ hb)
      have row := congrArg Prod.fst hz'
      change z.1 = b.1 at row
      rw [h]
      exact ⟨by omega,by omega,fun hfree => False.elim (hfree (Or.inr write))⟩
    · have lo := old.sharp b (inShape _ hb) (clean _ hb)
      have up := old.upper z hz
      have ordered := ord b (inActive _ hb) z (inActive _ hm) (Or.inr hz')
      have row := congrArg Prod.fst hz'
      change z.1 = b.1+1 at row
      unfold hcNormal at ordered
      rw [h]
      exact ⟨by omega,by omega,fun _ => by omega⟩
  refine ⟨⟨fun z hz => (all z hz).1,fun z hz => (all z hz).2.1,
    fun z hz => (all z hz).2.2⟩,?_⟩
  rw [tr.undo_pivot t]
  exact ⟨by omega,oUpper⟩

theorem hcOC_fixed_before {p origin z : Cell} {path : List Cell} (tr : HCBackTrace p origin path)
    (t : HCGrid) (before : hcBefore z p) : hcUndoPath path t z = t z := by
  apply hcUndoPath_off
  intro hm
  obtain ⟨row,col⟩ := tr.pivot_le_member hm
  unfold hcBefore at before
  omega

/-- Package the resulting bounded grid without a count or enumeration
argument. Each signed coordinate is the exact output of the inverse scan. -/
def hcContentOfOutput (shape : YoungDiagram) (k : ℕ) (t : HCGrid)
    (bounds : ∀ z ∈ shape.cells, 1 + (z.1 : ℤ) - z.2 ≤ t z ∧ t z ≤ k) :
    HCSignedContent k shape.cells := fun z => ⟨t z.val,bounds z.val z.property⟩

theorem hcContentGrid_output (shape : YoungDiagram) (k : ℕ) (t : HCGrid)
    (bounds : ∀ z ∈ shape.cells, 1 + (z.1 : ℤ) - z.2 ≤ t z ∧ t z ≤ k)
    (out : ∀ z ∉ shape.cells, t z = 1) :
    hcContentGrid (hcContentOfOutput shape k t bounds) = t := by
  funext c
  by_cases hc : c ∈ shape.cells
  · simp [hcContentGrid, hcContentOfOutput, hc]
  · simp [hcContentGrid, hc, out c hc]

end TableauFleet

namespace TableauFleet

/-- Everything needed from earlier pivots in the current column. Each
eligible start is the genuine encoded position of its hook offset. -/
def HCPivotData (μ : YoungDiagram) (k : ℕ) (p : Cell) (t h : HCGrid) : Prop :=
  ∃ (marked : Set Cell) (f : ℕ → ℕ), HCOCBounds μ.cells k p.2 marked t ∧
    HCMarksCovered marked f ∧
    (∀ d path, hcCandidatePath μ.cells t h p d path → HCAboveFloor f path) ∧
    ∃ path, hcPickPath μ.cells t h p = some path

theorem hcCandidatesAbove_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell}
    {xs : List Cell} {f : ℕ → ℕ}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (base : HCAboveFloor f xs)
    (before : ∀ d q, hcCandidatePath μ.cells t h p d q → HCAboveFloor f q)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (c : Cell) (q : List Cell)
    (now : hcCandidatePath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) c q) :
    HCAboveFloor (hcAdvanceFloor f p xs) q := by
  have choose (u : Cell) (eq : hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = u)
      (res : ∃ z, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) u = some z ∧
        HCAboveFloor (hcAdvanceFloor f p xs) z) : HCAboveFloor (hcAdvanceFloor f p xs) q := by
    obtain ⟨z, hz, high⟩ := res
    have key := now.2.2
    rw [eq] at key
    exact (Option.some.inj (hz.symm.trans key)) ▸ high
  rcases hcEnrolled_after_unrecord now.1 with zero | shifted | same
  · exact choose c zero.2.2.2 (hcSameColumn_history hx (hcColumnOrder_mem.mp now.1.1)
      now.1.2.1 now.1.2.2.1 base)
  · obtain ⟨d,height,enrolled,eq⟩ := shifted
    obtain ⟨ys,old,order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 d enrolled
    exact choose _ eq (hcShiftedCandidate_history hx old.2.2 order height ha base strict)
  · obtain ⟨height,enrolled,eq⟩ := same
    obtain ⟨ys,old,order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 c enrolled
    exact choose _ eq (hcUnshiftedCandidate_history hx old.2.2 order height old.2.1 base
      (before c ys old) strict)

theorem hcPivotData_first {μ : YoungDiagram} {k j : ℕ} {t h : HCGrid}
    (cell : (0,j) ∈ μ) (admissible : HCHookAdmissible μ h)
    (bounds : HCOCBounds μ.cells k j ∅ t) : HCPivotData μ k (0,j) t h := by
  refine ⟨∅, fun _ => 0, bounds, ?_, ?_, hcPickPath_firstRow t j cell admissible⟩
  · intro c hc; exact False.elim hc
  · intro d q _ c _; exact Nat.zero_le _

end TableauFleet

namespace TableauFleet

/-- Rightward replay of an undone left step. The other possible successor
can only compete through a strict column inequality of the old tableau. -/
theorem hcForward_after_undo_right {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (t : HCGrid) (b : Cell)
    (hb : b ∈ active) (ha : hcRight b ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) (hcRight b)) :
    let u := hcUndoEdge (hcRight b) b t
    hcForwardChoice (u b) (hcRead s u (hcRight b)) (hcRead s u (hcDown b)) = .right := by
  let a := hcRight b
  let d := hcDown b
  have hba := hc_ne_right b
  have hdb : d ≠ b := (hc_ne_down b).symm
  have hda : d ≠ a := by
    intro h
    have := congrArg Prod.fst h
    change b.1+1 = b.1 at this
    omega
  have hrow := ord b hb a ha (Or.inl rfl) hba
  change t b - (b.1 : ℤ) ≤ t a - (b.1 : ℤ) at hrow
  have noStop : ¬ t a ≤ t b - 1 := by omega
  have ub : hcUndoEdge a b t b = t a := by simp [hcUndoEdge]
  have ua : hcUndoEdge a b t a = t b - 1 := hcUndoRight_value b t
  have ud : hcUndoEdge a b t d = t d := by simp [hcUndoEdge,hdb,hda]
  change hcForwardChoice (hcUndoEdge a b t b) (hcRead s (hcUndoEdge a b t) a)
    (hcRead s (hcUndoEdge a b t) d) = .right
  by_cases hd : d ∈ s
  · have hdA := R.next b hb d hd (Or.inr rfl)
    have hcol := ord b hb d hdA (Or.inr rfl) hba
    change t b - (b.1 : ℤ) ≤ t d - ((b.1+1 : ℕ) : ℤ) at hcol
    have choose : t b - 1 + 1 < t d := by omega
    simp only [hcRead, if_pos (R.subset a ha), if_pos hd, ub, ua, ud, hcForwardChoice,
      noStop, false_and, if_false, if_pos choose]
  · simp [hcRead, R.subset a ha, hd, ub, ua, hcForwardChoice, noStop]

theorem hcForward_after_undo_down {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (t : HCGrid) (b : Cell)
    (hb : b ∈ active) (ha : hcDown b ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) (hcDown b)) :
    let u := hcUndoEdge (hcDown b) b t
    hcForwardChoice (u b) (hcRead s u (hcRight b)) (hcRead s u (hcDown b)) = .down := by
  let a := hcDown b
  let r := hcRight b
  have hba := hc_ne_down b
  have hrb : r ≠ b := (hc_ne_right b).symm
  have hra : r ≠ a := by
    intro h
    have := congrArg Prod.fst h
    change b.1 = b.1+1 at this
    omega
  have hcol := ord b hb a ha (Or.inr rfl) hba
  change t b - (b.1 : ℤ) ≤ t a - ((b.1+1 : ℕ) : ℤ) at hcol
  have noStop : ¬ t a < t b + 1 := by omega
  have ub : hcUndoEdge a b t b = t a := by simp [hcUndoEdge]
  have ua : hcUndoEdge a b t a = t b + 1 := hcUndoDown_value b t
  have ur : hcUndoEdge a b t r = t r := by simp [hcUndoEdge,hrb,hra]
  change hcForwardChoice (hcUndoEdge a b t b) (hcRead s (hcUndoEdge a b t) r)
    (hcRead s (hcUndoEdge a b t) a) = .down
  by_cases hr : r ∈ s
  · have hrA := R.next b hb r hr (Or.inl rfl)
    have hrow := ord b hb r hrA (Or.inl rfl) hba
    change t b - (b.1 : ℤ) ≤ t r - (b.1 : ℤ) at hrow
    have choose : ¬ t r + 1 < t b + 1 := by omega
    simp only [hcRead, if_pos (R.subset a ha), if_pos hr, ub, ua, ur, hcForwardChoice,
      noStop, and_false, if_false, if_neg choose]
  · simp [hcRead, R.subset a ha, hr, ub, ua, hcForwardChoice, noStop]

theorem hcApplyEdge_undo {a b : Cell} (hne : a ≠ b) (t : HCGrid) :
    hcSlideEdge a b hne (hcStepSign a b) (hcUndoEdge b a t) = t :=
  (hcSlideEdge a b hne (hcStepSign a b)).apply_symm_apply t

/-- Defect bound through the reverse-moving hole. Moving its west
predecessor right subtracts a unit in normalized coordinates. -/
def HCReverseBridge (A : Set Cell) (u : HCGrid) (a : Cell) : Prop :=
  ∀ b ∈ A, hcEdge b a → ∀ q ∈ A, hcEdge a q →
    u b - (if b.1 = a.1 then 1 else 0) ≤ u q

theorem hcOrdered_reverseBridge (A : Set Cell) (u : HCGrid) (a : Cell) (ha : a ∈ A)
    (h : HCOrdered A u) : HCReverseBridge A u a := by
  intro b hb ba q hq aq
  have h1 := h b hb a ha ba
  have h2 := h a ha q hq aq
  split <;> omega

end TableauFleet

namespace TableauFleet

theorem hcEdge_rank {a b : Cell} (h : hcEdge a b) : hcRank b = hcRank a + 1 :=
  hcGridEdge_rank h

theorem hcReverse_order_move {A : Set Cell} {u : HCGrid} {a b : Cell}
    (edge : hcEdge b a) (hb : b ∈ A) (ord : HCOrderedExcept A u a)
    (fill marker : ℤ) (large : u b ≤ marker)
    (incoming : ∀ x ∈ A, hcEdge x a → x ≠ b → u x ≤ fill)
    (outgoing : ∀ q ∈ A, hcEdge a q → fill ≤ u q) :
    HCOrderedExcept A (hcReplacePair u a b fill marker) b := by
  have rk := hcEdge_rank edge
  intro x hx y hy xy xb
  have step := hcEdge_rank xy
  by_cases xa : x = a
  · subst x
    have ya : y ≠ a := (hcEdge_ne xy).symm
    have yb : y ≠ b := fun he => by subst y; omega
    simp [hcReplacePair,ya,yb,outgoing y hy xy]
  by_cases ya : y = a
  · subst y
    simpa [hcReplacePair,xa,xb] using incoming x hx xy xb
  by_cases yb : y = b
  · subst y
    simpa [hcReplacePair,xa,xb,ya] using (ord x hx b hb xy xa).trans large
  · simpa [hcReplacePair,xa,xb,ya,yb] using ord x hx y hy xy xa

theorem hcReverse_bridge_move {A : Set Cell} {u : HCGrid} {a b : Cell}
    (edge : hcEdge b a) (hb : b ∈ A) (ord : HCOrderedExcept A u a)
    (fill marker : ℤ)
    (tight : ∀ x ∈ A, hcEdge x b → u x - (if x.1 = b.1 then 1 else 0) ≤ fill) :
    HCReverseBridge A (hcReplacePair u a b fill marker) b := by
  intro x hx xb q hq bq
  have rk := hcEdge_rank edge
  have rx := hcEdge_rank xb
  have rq := hcEdge_rank bq
  have xa : x ≠ a := fun he => by subst x; omega
  have xne := hcEdge_ne xb
  have qb := (hcEdge_ne bq).symm
  by_cases qa : q = a
  · subst q
    simpa [hcReplacePair,xa,xne] using tight x hx xb
  · have first := ord x hx b hb xb xa
    have last := ord b hb q hq bq (hcEdge_ne edge)
    simp only [hcReplacePair,if_neg xa,if_neg xne,if_neg qa,if_neg qb]
    split <;> omega

theorem hcUndoRight_normal (t : HCGrid) (b : Cell) :
    hcNormal (hcUndoEdge (hcRight b) b t) = hcReplacePair (hcNormal t)
      (hcRight b) b (hcNormal t b - 1) (hcNormal t (hcRight b)) := by
  funext z
  by_cases za : z = hcRight b
  · subst z
    simp only [hcNormal, hcUndoRight_value, hcReplacePair]
    change t b - 1 - (b.1 : ℤ) = t b - (b.1 : ℤ) - 1
    omega
  by_cases zb : z = b
  · subst z
    obtain ⟨i,j⟩ := b
    simp [hcNormal, hcUndoEdge, hcReplacePair, hcRight]
  · simp [hcNormal,hcUndoEdge,hcReplacePair,za,zb]

theorem hcUndoDown_normal (t : HCGrid) (b : Cell) :
    hcNormal (hcUndoEdge (hcDown b) b t) = hcReplacePair (hcNormal t)
      (hcDown b) b (hcNormal t b) (hcNormal t (hcDown b) + 1) := by
  funext z
  by_cases za : z = hcDown b
  · subst z
    simp only [hcNormal, hcUndoDown_value, hcReplacePair]
    change t b + 1 - ((b.1+1 : ℕ) : ℤ) = t b - (b.1 : ℤ)
    omega
  by_cases zb : z = b
  · subst z
    simp only [hcNormal, hcUndoEdge, hcReplacePair, if_neg (hc_ne_down b)]
    change t (hcDown b) - (b.1 : ℤ) = t (hcDown b) - ((b.1+1 : ℕ) : ℤ) + 1
    omega
  · simp [hcNormal,hcUndoEdge,hcReplacePair,za,zb]

end TableauFleet

namespace TableauFleet

theorem hcBackRight_opposite {s : Finset Cell} {t : HCGrid} {p b x : Cell}
    (square : hcDown x = hcRight b) (pc : p.2 ≤ b.2) (hb : b ∈ s) (hx : x ∈ s)
    (dir : hcBackDir s t p (hcRight b) = .right) :
    hcNormal t x ≤ hcNormal t b - 1 := by
  have hr := congrArg Prod.fst square
  have hj := congrArg Prod.snd square
  change x.1+1 = b.1 at hr
  change x.2 = b.2+1 at hj
  have col : p.2 < (hcRight b).2 := by change p.2 < b.2+1; omega
  have row : 0 < (hcRight b).1 := by change 0 < b.1; omega
  have left : ((hcRight b).1,(hcRight b).2-1) = b := by simp [hcRight]
  have above : ((hcRight b).1-1,(hcRight b).2) = x :=
    Prod.ext (by change b.1-1 = x.1; omega) hj.symm
  have comp : t b - 1 > t x := by
    by_contra hn
    simp [hcBackDir,col,row,left,above,hcRead,hb,hx,hcBackwardChoice,hn] at dir
  unfold hcNormal
  omega

theorem hcBackDown_opposite {s : Finset Cell} {t : HCGrid} {p b x : Cell}
    (square : hcRight x = hcDown b) (pc : p.2 ≤ x.2) (hb : b ∈ s) (hx : x ∈ s)
    (dir : hcBackDir s t p (hcDown b) = .down) :
    hcNormal t x ≤ hcNormal t b := by
  have hr := congrArg Prod.fst square
  have hj := congrArg Prod.snd square
  change x.1 = b.1+1 at hr
  change x.2+1 = b.2 at hj
  have col : p.2 < (hcDown b).2 := by change p.2 < b.2; omega
  have row : 0 < (hcDown b).1 := Nat.zero_lt_succ _
  have above : ((hcDown b).1-1,(hcDown b).2) = b := by simp [hcDown]
  have left : ((hcDown b).1,(hcDown b).2-1) = x :=
    Prod.ext hr.symm (by change b.2-1 = x.2; omega)
  have comp : ¬ t x - 1 > t b := by
    intro hh
    simp [hcBackDir,col,row,left,above,hcRead,hb,hx,hcBackwardChoice,hh] at dir
  unfold hcNormal
  omega

theorem hcRight_injective : Function.Injective hcRight := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [hcRight] using h

theorem hcDown_injective : Function.Injective hcDown := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [hcDown] using h

theorem hcReverseAdvance_right {shape : YoungDiagram} {A : Set Cell} {p b : Cell}
    (R : HCActiveRegion shape.cells A) (covered : HCSuffixCovered shape.cells A p)
    (t : HCGrid) (hb : b ∈ A) (ha : hcRight b ∈ A) (pc : p.2 ≤ b.2)
    (dir : hcBackDir shape.cells t p (hcRight b) = .right)
    (ord : HCOrderedExcept A (hcNormal t) (hcRight b))
    (bridge : HCReverseBridge A (hcNormal t) (hcRight b)) :
    let v := hcNormal (hcUndoEdge (hcRight b) b t)
    HCOrderedExcept A v b ∧ HCReverseBridge A v b := by
  let a := hcRight b
  have edge : hcEdge b a := Or.inl rfl
  have less := ord b hb a ha edge (hc_ne_right b)
  have incoming (x : Cell) (hx : x ∈ A) (xa : hcEdge x a) (xb : x ≠ b) :
      hcNormal t x ≤ hcNormal t b - 1 := by
    rcases xa with h | h
    · exact (xb (hcRight_injective h.symm)).elim
    · exact hcBackRight_opposite h.symm pc (R.subset b hb) (R.subset x hx) dir
  dsimp only
  rw [hcUndoRight_normal]
  constructor
  · apply hcReverse_order_move edge hb ord _ _ less incoming
    intro q hq aq
    simpa [a,hcRight] using bridge b hb edge q hq aq
  · apply hcReverse_bridge_move edge hb ord
    intro x hx xb
    have le := ord x hx b hb xb (by
      intro eq
      have h1 := hcEdge_rank xb
      have h2 := hcEdge_rank edge
      change x = a at eq
      rw [eq] at h1
      omega)
    rcases xb with horiz | vert
    · have row := congrArg Prod.fst horiz
      change b.1 = x.1 at row
      simp only [if_pos row.symm]; omega
    · have row := congrArg Prod.fst vert
      change b.1 = x.1+1 at row
      have diff : x.1 ≠ b.1 := by omega
      simp only [if_neg diff, sub_zero]
      let z := hcRight x
      have square : hcDown z = a := calc
        hcDown z = hcRight (hcDown x) := rfl
        _ = a := congrArg hcRight vert.symm
      have hr : z.1 ≤ a.1 := by change x.1 ≤ b.1; omega
      have cz := congrArg Prod.snd square
      have hz : z ∈ shape.cells := shape.up_left_mem hr (le_of_eq cz) (R.subset a ha)
      have after : p.2 < z.2 := by
        have col := congrArg Prod.snd vert
        change b.2 = x.2 at col
        change p.2 < x.2+1; omega
      have zA := covered z hz (Or.inl after)
      have xna : x ≠ a := by
        intro h
        have hi := congrArg Prod.fst h
        change x.1 = b.1 at hi
        omega
      exact (ord x hx z zA (Or.inl rfl) xna).trans
        (hcBackRight_opposite square pc (R.subset b hb) hz dir)

theorem hcReverseAdvance_down {shape : YoungDiagram} {A : Set Cell} {p b : Cell}
    (R : HCActiveRegion shape.cells A) (after : ∀ c ∈ A, p.2 ≤ c.2)
    (t : HCGrid) (hb : b ∈ A) (ha : hcDown b ∈ A)
    (dir : hcBackDir shape.cells t p (hcDown b) = .down)
    (ord : HCOrderedExcept A (hcNormal t) (hcDown b))
    (bridge : HCReverseBridge A (hcNormal t) (hcDown b)) :
    let v := hcNormal (hcUndoEdge (hcDown b) b t)
    HCOrderedExcept A v b ∧ HCReverseBridge A v b := by
  let a := hcDown b
  have edge : hcEdge b a := Or.inr rfl
  have less := ord b hb a ha edge (hc_ne_down b)
  have incoming (x : Cell) (hx : x ∈ A) (xa : hcEdge x a) (xb : x ≠ b) :
      hcNormal t x ≤ hcNormal t b := by
    rcases xa with h | h
    · exact hcBackDown_opposite h.symm (after x hx) (R.subset b hb) (R.subset x hx) dir
    · exact (xb (hcDown_injective h.symm)).elim
  dsimp only
  rw [hcUndoDown_normal]
  constructor
  · have marker : hcNormal t b ≤ hcNormal t (hcDown b) + 1 := by
      change hcNormal t b ≤ hcNormal t a + 1
      omega
    apply hcReverse_order_move edge hb ord _ _ marker incoming
    intro q hq aq
    simpa [a,hcDown] using bridge b hb edge q hq aq
  · apply hcReverse_bridge_move edge hb ord
    intro x hx xb
    have xna : x ≠ a := by
      intro h
      have r1 := hcEdge_rank xb
      have r2 := hcEdge_rank edge
      rw [h] at r1
      omega
    have le := ord x hx b hb xb xna
    split <;> omega

end TableauFleet

namespace TableauFleet

/-- Undo a directed static path in a moving grid. The forward recursion on
the resulting array exactly prepends that path to every continuation. -/
theorem hcUndoPath_forward_replay {shape : YoungDiagram} {A : Set Cell} {p a : Cell}
    {static : HCGrid} {xs : List Cell} (path : HCBackReads shape.cells static p a xs)
    (R : HCActiveRegion shape.cells A) (covered : HCSuffixCovered shape.cells A p)
    (after : ∀ c ∈ A, p.2 ≤ c.2) (inside : ∀ z ∈ xs, z ∈ A)
    (t : HCGrid) (agree : ∀ z, hcRank z < hcRank a → t z = static z)
    (ord : HCOrderedExcept A (hcNormal t) a) (bridge : HCReverseBridge A (hcNormal t) a) :
    HCOrderedExcept A (hcNormal (hcUndoPath xs t)) p ∧
    ∀ n, hcForwardWalk shape.cells (xs.length+n) (hcUndoPath xs t) p =
      hcForwardWalk shape.cells (n+1) t a := by
  induction path generalizing t with
  | done =>
    refine ⟨ord, fun n => ?_⟩
    change hcForwardWalk shape.cells (1+n) t p = hcForwardWalk shape.cells (n+1) t p
    rw [Nat.add_comm 1 n]
  | @west b ys staticDir tail ih =>
    have edge : hcEdge b (hcRight b) := Or.inl rfl
    have rk := hcEdge_rank edge
    have hb : b ∈ A := by obtain ⟨rest,h⟩ := tail.trace.head; apply inside; simp [h]
    have ha : hcRight b ∈ A := inside _ (by simp)
    have dir := (hcBackDir_lower_congr _ p (hcRight b) t static agree).trans staticDir
    obtain ⟨ho,hbr⟩ := hcReverseAdvance_right R covered t hb ha (after _ hb) dir ord bridge
    let u := hcUndoEdge (hcRight b) b t
    have eq (z : Cell) (hz : hcRank z < hcRank b) : u z = static z :=
      (hcUndoEdge_lower edge t z hz).trans (agree z (by omega))
    obtain ⟨finalOrd,replay⟩ := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)) u eq ho hbr
    have next := hcForward_after_undo_right R t b hb ha ord
    have undo : hcSlideEdge b (hcRight b) (hc_ne_right b) 1 u = t := by
      simpa [u,hcStepSign,hcRight] using hcApplyEdge_undo (hc_ne_right b) t
    rw [hcUndoPath_peel tail.trace]
    refine ⟨finalOrd,fun n => ?_⟩
    have len : (hcRight b :: ys).length + n = ys.length+(n+1) := by simp only [List.length_cons]; omega
    rw [len,replay (n+1)]
    have choose : hcForwardChoice (u b) (hcRead shape.cells u (hcRight b))
        (hcRead shape.cells u (hcDown b)) = .right := next
    rw [hcForwardWalk, choose, undo]
  | @north b ys staticDir tail ih =>
    have edge : hcEdge b (hcDown b) := Or.inr rfl
    have rk := hcEdge_rank edge
    have hb : b ∈ A := by obtain ⟨rest,h⟩ := tail.trace.head; apply inside; simp [h]
    have ha : hcDown b ∈ A := inside _ (by simp)
    have dir := (hcBackDir_lower_congr _ p (hcDown b) t static agree).trans staticDir
    obtain ⟨ho,hbr⟩ := hcReverseAdvance_down R after t hb ha dir ord bridge
    let u := hcUndoEdge (hcDown b) b t
    have eq (z : Cell) (hz : hcRank z < hcRank b) : u z = static z :=
      (hcUndoEdge_lower edge t z hz).trans (agree z (by omega))
    obtain ⟨finalOrd,replay⟩ := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)) u eq ho hbr
    have next := hcForward_after_undo_down R t b hb ha ord
    have undo : hcSlideEdge b (hcDown b) (hc_ne_down b) (-1) u = t := by
      simpa [u,hcStepSign,hcDown] using hcApplyEdge_undo (hc_ne_down b) t
    rw [hcUndoPath_peel tail.trace]
    refine ⟨finalOrd,fun n => ?_⟩
    have len : (hcDown b :: ys).length + n = ys.length+(n+1) := by simp only [List.length_cons]; omega
    rw [len,replay (n+1)]
    have choose : hcForwardChoice (u b) (hcRead shape.cells u (hcRight b))
        (hcRead shape.cells u (hcDown b)) = .down := next
    rw [hcForwardWalk, choose, undo]

theorem hcForwardChoice_of_ordered {s : Finset Cell} {A : Set Cell} (R : HCActiveRegion s A)
    (t : HCGrid) (a : Cell) (ha : a ∈ A) (ord : HCOrdered A (hcNormal t)) :
    hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .stop := by
  have hr (h : hcRight a ∈ s) : t a ≤ t (hcRight a) := by
    have q := ord a ha _ (R.next a ha _ h (Or.inl rfl)) (Or.inl rfl)
    change t a - (a.1 : ℤ) ≤ t (hcRight a) - (a.1 : ℤ) at q
    omega
  have hd (h : hcDown a ∈ s) : t a < t (hcDown a) := by
    have q := ord a ha _ (R.next a ha _ h (Or.inr rfl)) (Or.inr rfl)
    change t a - (a.1 : ℤ) ≤ t (hcDown a) - ((a.1+1 : ℕ) : ℤ) at q
    omega
  by_cases r : hcRight a ∈ s <;> by_cases d : hcDown a ∈ s
  all_goals simp [hcRead,hcForwardChoice,r,d,hr,hd]

/-- Every genuine successful extraction of a candidate from an ordered
active suffix is a right inverse to the forward slide. -/
theorem hcBackPath_forward_reciprocal {shape : YoungDiagram} {A : Set Cell}
    (R : HCActiveRegion shape.cells A) (p origin : Cell)
    (covered : HCSuffixCovered shape.cells A p) (after : ∀ c ∈ A, p.2 ≤ c.2)
    (t : HCGrid) (ord : HCOrdered A (hcNormal t)) (fuel : ℕ) (path : List Cell)
    (ok : hcBackPath shape.cells t p fuel origin = some path) (inside : ∀ z ∈ path, z ∈ A) :
    HCOrderedExcept A (hcNormal (hcUndoPath path t)) p ∧
      hcForwardWalk shape.cells (hcFuel shape.cells) (hcUndoPath path t) p = (t,origin) := by
  have reads := hcBackPath_reads _ _ _ _ _ _ ok
  have ha : origin ∈ A := by obtain ⟨rest,h⟩ := reads.trace.head; apply inside; simp [h]
  obtain ⟨ho,replay⟩ := hcUndoPath_forward_replay reads R covered after inside t
    (fun _ _ => rfl) (fun x hx y hy edge _ => ord x hx y hy edge)
    (hcOrdered_reverseBridge A _ origin ha ord)
  have h1 := reads.length_rank
  have h2 := Finset.le_sup (f := hcRank) (R.subset _ ha)
  have room : path.length ≤ hcFuel shape.cells := by unfold hcFuel; omega
  let n := hcFuel shape.cells - path.length
  have len : hcFuel shape.cells = path.length+n := by dsimp [n]; omega
  have stop := hcForwardChoice_of_ordered R t origin ha ord
  refine ⟨ho, ?_⟩
  rw [len, replay n]
  simp only [hcForwardWalk, stop]

end TableauFleet

namespace TableauFleet

theorem hcSelected_strict {μ : YoungDiagram} {A : Set Cell} {t : HCGrid} {xs : List Cell}
    (R : HCActiveRegion μ.cells A) (ord : HCOrdered A (hcNormal t))
    (inside : ∀ z ∈ xs, z ∈ A) :
    ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j) := by
  intro i j west mem
  have low := inside _ west.low_mem
  have down : (i+1,j) ∈ A := R.next _ low _ mem (Or.inr rfl)
  have cmp := ord _ low _ down (Or.inr rfl : hcEdge (i,j) (i+1,j))
  change t (i,j) - (i : ℤ) ≤ t (i+1,j) - ((i+1 : ℕ) : ℤ) at cmp
  omega

theorem hcHookStart_marker {s : Finset Cell} {h : HCGrid} {p d : Cell}
    (hd : hcEnrolled s h p d) :
    h ((hcHookStart h p d).1,p.2) = -(((hcHookStart h p d).2 : ℤ) - p.2) := by
  have marked : ((hcHookStart h p d).1,p.2) = d := Prod.ext rfl hd.2.1.symm
  rw [marked]
  change h d = -(((p.2 + (-(h d)).toNat : ℕ) : ℤ) - p.2)
  have nonpos := hd.2.2.2
  omega

/-- Replay the selected hook endpoint after reconstructing the entries.
The single preserved marker is all that the inverse rotation needs. -/
theorem hcRecord_after_selected {s : Finset Cell} {t h : HCGrid} {p d : Cell} {xs : List Cell}
    (hd : hcEnrolled s h p d)
    (replay : hcForwardWalk s (hcFuel s) (hcUndoPath xs t) p = (t,hcHookStart h p d)) :
    hcInsert s (hcUndoPath xs t,hcUnrecordGrid p (hcHookStart h p d) h) p = (t,h) := by
  let a := hcHookStart h p d
  have rows : p.1 ≤ a.1 := hd.2.2.1
  have back := hcRecord_unrecord p.1 a.1 rows ((a.2:ℤ)-p.2) (fun i => h (i,p.2))
    (hcHookStart_marker hd)
  have column : (fun i => hcUnrecordGrid p a h (i,p.2)) =
      hcUnrecord p.1 a.1 (fun i => h (i,p.2)) := by
    funext i
    simp [hcUnrecordGrid]
  unfold hcInsert
  rw [replay]
  apply Prod.ext
  · rfl
  · funext c
    by_cases same : c.2 = p.2
    · change (if c.2 = p.2 then hcRecord p.1 a.1 ((a.2:ℤ)-p.2)
          (fun i => hcUnrecordGrid p a h (i,p.2)) c.1 else _) = _
      rw [if_pos same, column, back]
      exact congrArg h (Prod.ext rfl same.symm)
    · simp [hcUnrecordGrid,same]

theorem hcUnrecord_zero_outside {μ : YoungDiagram} {A : Set Cell} {p a : Cell} {h : HCGrid}
    (cover : HCSuffixCovered μ.cells A p) (ha : a ∈ μ) (hr : p.1 ≤ a.1) (hj : p.2 ≤ a.2)
    (cleared : ∀ c, c ∉ A → h c = 0) :
    ∀ c, (c = p ∨ c ∉ A) → hcUnrecordGrid p a h c = 0 := by
  intro c disj
  rcases disj with rfl | out
  · simp [hcUnrecordGrid,hcUnrecord,hr]
  by_cases col : c.2 = p.2
  · have outside : ¬ (p.1 ≤ c.1 ∧ c.1 ≤ a.1) := by
      intro hi
      have mem : c ∈ μ := μ.up_left_mem hi.2 (col.le.trans hj) ha
      exact out (cover c mem (Or.inr ⟨col.symm,hi.1⟩))
    have same : (c.1,p.2) = c := Prod.ext rfl col.symm
    simpa [hcUnrecordGrid,hcUnrecord,col,outside,same] using cleared c out
  · simpa [hcUnrecordGrid,col] using cleared c out

end TableauFleet

namespace TableauFleet

/-- The remaining vertices still form an ordered tableau; all preceding
hooks have been cleared and their output entries have their final bounds. -/
structure HCReverseState (μ : YoungDiagram) (k : ℕ) (cells : List Cell) (t h : HCGrid) :
    Prop where
  ordered : HCOrdered {z | z ∈ cells} (hcNormal t)
  hooks : HCHookAdmissible μ h
  cleared : ∀ z, z ∉ cells → h z = 0
  fixed : ∀ z ∈ μ.cells, z ∉ cells → 1+(z.1:ℤ)-z.2 ≤ t z ∧ t z ≤ k
  outside : ∀ z ∉ μ.cells, t z = 1
  pivot : ∀ p rest, cells = p::rest → HCPivotData μ k p t h

/-- One actual extraction preserves the full finite-scan invariant and is
undone by one actual forward insertion, including the hook grid. -/
theorem hcReverseState_step {μ : YoungDiagram} {k : ℕ} {p : Cell} {tail : List Cell}
    {t h : HCGrid} (layout : HCSuffixLayout μ (p::tail))
    (state : HCReverseState μ k (p::tail) t h) :
    ∃ t' h', hcExtract μ.cells (t,h) p = some (t',h') ∧
      hcInsert μ.cells (t',h') p = (t,h) ∧ HCReverseState μ k tail t' h' := by
  obtain ⟨marks,f,numeric,covered,allFloors,xs,picked⟩ := state.pivot p tail rfl
  obtain ⟨d,candidate⟩ := (hcPickPath_minimum μ.cells t h p xs picked).1
  let a := hcHookStart h p d
  let t' := hcUndoPath xs t
  let h' := hcUnrecordGrid p a h
  have hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs := candidate.2.2
  have ha : a ∈ μ := candidate.2.1
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨rest,head⟩ := tr.head
  have hhead : xs.head? = some a := by simp [head]
  have inShape : ∀ z ∈ xs, z ∈ μ.cells := hcBackPath_mem _ _ _ _ _ _ ha hx
  have inActive (z : Cell) (hz : z ∈ xs) : z ∈ p::tail := by
    obtain ⟨row,col⟩ := tr.pivot_le_member hz
    exact layout.complete p List.mem_cons_self z (inShape z hz)
      (by by_cases same : p.2=z.2; exact Or.inr ⟨same,row⟩; exact Or.inl (by omega))
  have strict := hcSelected_strict layout.region state.ordered inActive
  have floor := allFloors d xs candidate
  have admissible : HCHookAdmissible μ h' :=
    hcHookAdmissible_after_pick picked hx ha strict state.hooks
  obtain ⟨nextNumeric,pivotBound⟩ := hcOC_advance tr t inShape inActive state.ordered
    numeric (hcCovered_disjoint covered floor)
  have newCover := hcCovered_advance covered tr
  obtain ⟨newOrder,replay⟩ := hcBackPath_forward_reciprocal layout.region p a
    (layout.complete p List.mem_cons_self) layout.col_le t state.ordered _ xs hx inActive
  have fresh : ∀ z, z ∉ p::tail → t' z = t z := by
    intro z hz
    exact hcUndoPath_off xs t z (fun hm => hz (inActive z hm))
  have nohead (z : Cell) (mem : z ∈ tail) : z ≠ p := by
    intro eq
    have early := (List.pairwise_cons.mp layout.sorted).1 z mem
    rw [eq] at early
    unfold hcBefore at early
    omega
  refine ⟨t',h',?_,hcRecord_after_selected candidate.1 replay,?_⟩
  · change (hcPickPath μ.cells t h p).bind (fun ys => ys.head?.bind (fun last =>
        some (hcUndoPath ys t, hcUnrecordGrid p last h))) = some (t',h')
    rw [picked]
    change xs.head?.bind (fun last => some (hcUndoPath xs t, hcUnrecordGrid p last h)) = _
    rw [hhead]
    change some (hcUndoPath xs t, hcUnrecordGrid p a h) = some (t',h')
    rfl
  · refine ⟨?_,admissible,?_,?_,?_,?_⟩
    · intro u hu v hv edge
      exact newOrder u (List.mem_cons_of_mem p hu) v (List.mem_cons_of_mem p hv) edge (nohead u hu)
    · intro z notTail
      apply hcUnrecord_zero_outside (layout.complete p List.mem_cons_self) ha
        tr.pivot_le.1 tr.pivot_le.2 state.cleared z
      by_cases eq : z=p
      · exact Or.inl eq
      · exact Or.inr (fun mem => notTail ((List.mem_cons.mp mem).resolve_left eq))
    · intro z hm notTail
      by_cases eq : z=p
      · exact eq.symm ▸ pivotBound
      · have old : z ∉ p::tail := fun mem => notTail ((List.mem_cons.mp mem).resolve_left eq)
        rw [fresh z old]
        exact state.fixed z hm old
    · intro z hnot
      have out : z ∉ p::tail := fun mem => hnot (layout.subset z mem)
      rw [fresh z out]
      exact state.outside z hnot
    · intro q more splitTail
      subst tail
      have mem : q ∈ μ := layout.subset q (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases layout.successor with next | newCol
      · rw [next] at mem ⊢
        obtain ⟨c,enrolled⟩ := hcEnrolled_exists_of_upper mem (fun z hz => (admissible z hz).2)
        refine ⟨marks ∪ {z | HCWestWritten xs z},hcAdvanceFloor f p xs,nextNumeric,newCover,
          hcCandidatesAbove_after_pick picked hx ha floor allFloors strict,?_⟩
        exact hcPickPath_exists_of_total enrolled (hcCandidates_after_pick picked hx ha strict)
      · obtain ⟨cols,row⟩ := newCol
        rcases q with ⟨i,j⟩
        change i = 0 at row
        subst i
        exact hcPivotData_first mem admissible (hcOC_next_column nextNumeric cols)

end TableauFleet

namespace TableauFleet

private theorem hcInitial_hook {μ : YoungDiagram} (hook : HCSignedHook μ.cells) :
    HCHookAdmissible μ (hcHookGrid hook) := by
  intro c hc
  simpa only [hcHookGrid, dif_pos hc] using (hook ⟨c,hc⟩).property

theorem hcReverseState_initial {μ : YoungDiagram} {k : ℕ} (T : HCTableau μ k)
    (hook : HCSignedHook μ.cells) :
    HCReverseState μ k (hcColumnOrder μ.cells) (hcTableauGrid T) (hcHookGrid hook) := by
  have hooks := hcInitial_hook hook
  refine ⟨?_,hooks,?_,?_,?_,?_⟩
  · intro a ha b hb edge
    have bm : b ∈ μ := hcColumnOrder_mem.mp hb
    rcases edge with rfl | rfl
    · have h : T.entry a.1 a.2 ≤ T.entry a.1 (a.2+1) := T.rows (Nat.lt_succ_self a.2) bm
      exact sub_le_sub_right h (a.1:ℤ)
    · have h : T.entry a.1 a.2 < T.entry (a.1+1) a.2 := T.cols (Nat.lt_succ_self a.1) bm
      change T.entry a.1 a.2 - (a.1:ℤ) ≤ T.entry (a.1+1) a.2 - ((a.1+1:ℕ):ℤ)
      omega
  · intro c h
    have outside : c ∉ μ.cells := fun hm => h (hcColumnOrder_mem.mpr hm)
    simp [hcHookGrid,outside]
  · intro c member notListed
    exact False.elim (notListed (hcColumnOrder_mem.mpr member))
  · intro c outside
    exact T.outside c.1 c.2 outside
  · intro p rest head
    have member : p ∈ μ := hcColumnOrder_mem.mp (head.symm ▸ List.mem_cons_self)
    have initial := hcColumnOrder_first head
    rw [initial] at member ⊢
    exact hcPivotData_first member hooks (hcOC_initial T)

/-- Complete the actual remaining backward scan and reconstruct the old
two grids by replaying exactly the same insertions in reverse order. -/
theorem hcFinishReverseScan {μ : YoungDiagram} {k : ℕ} (cells : List Cell) (t h : HCGrid)
    (layout : HCSuffixLayout μ cells) (state : HCReverseState μ k cells t h) :
    ∃ out : HCGrid,
      (∀ z ∈ μ.cells, 1+(z.1:ℤ)-z.2 ≤ out z ∧ out z ≤ k) ∧
      (∀ z ∉ μ.cells, out z = 1) ∧
      cells.foldlM (hcExtract μ.cells) (t,h) = some (out, fun _ => 0) ∧
      cells.foldr (fun c st => hcInsert μ.cells st c) (out, fun _ => 0) = (t,h) := by
  induction cells generalizing t h with
  | nil =>
    have zero : h = fun _ => 0 := funext fun z => state.cleared z (by simp)
    refine ⟨t, fun z hm => state.fixed z hm (by simp), state.outside, ?_, ?_⟩ <;>
      simp [zero]
  | cons p tail ih =>
    obtain ⟨t',h',step,undo,next⟩ := hcReverseState_step layout state
    obtain ⟨out,bounds,outside,done,replay⟩ := ih t' h' layout.tail next
    refine ⟨out,bounds,outside,?_,?_⟩
    · rw [List.foldlM_cons]
      change (hcExtract μ.cells (t,h) p).bind
        (fun init => tail.foldlM (hcExtract μ.cells) init) = some (out,fun _ => 0)
      rw [step]
      exact done
    · simpa only [List.foldr_cons,replay] using undo

/-- Arbitrary genuine bounded tableaux and hook tabloids have a preimage
under the actual forward algorithm. The preimage is exactly the output of
the full inverse scan, whose final hook grid is zero on every coordinate. -/
theorem hcBackward_typed {μ : YoungDiagram} {k : ℕ} (T : HCTableau μ k)
    (hook : HCSignedHook μ.cells) :
    ∃ c : HCSignedContent k μ.cells,
      hcBackward μ.cells (hcTableauGrid T) (hcHookGrid hook) = some (hcContentGrid c, fun _ => 0) ∧
      hcForward μ.cells (hcContentGrid c) = (hcTableauGrid T,hcHookGrid hook) := by
  obtain ⟨out,bounds,off,back,forward⟩ := hcFinishReverseScan (hcColumnOrder μ.cells)
    (hcTableauGrid T) (hcHookGrid hook) (hcColumnOrder_layout μ) (hcReverseState_initial T hook)
  refine ⟨hcContentOfOutput μ k out bounds, ?_, ?_⟩
  · simpa only [hcBackward,hcContentGrid_output μ k out bounds off] using back
  · simpa only [hcForward,List.foldl_reverse,hcContentGrid_output μ k out bounds off] using forward

end TableauFleet

namespace TableauFleet

/-- Hook recording changes entries only in the active column between the
pivot and the final row. Every such position lies inside the diagram. -/
private theorem hcInsert_outside_hook {μ : YoungDiagram} (st : HCGrid × HCGrid)
    (p : Cell) (hp : p ∈ μ) (z : Cell) (hz : z ∉ μ) :
    (hcInsert μ.cells st p).2 z = st.2 z := by
  obtain ⟨endpoint,rows,cols,_⟩ := hcWalk_preserves μ.cells (hcFuel μ.cells) st.1 p hp
  cases he : hcForwardWalk μ.cells (hcFuel μ.cells) st.1 p with
  | mk t last =>
    rw [he] at endpoint rows cols
    change last ∈ μ at endpoint
    change p.2 ≤ last.2 at cols
    by_cases col : z.2 = p.2
    · have outside : ¬ (p.1 ≤ z.1 ∧ z.1 ≤ last.1) := by
        intro hr
        apply hz
        exact μ.up_left_mem hr.2 (col.trans_le cols) endpoint
      have same : (z.1,p.2) = z := Prod.ext rfl col.symm
      simpa [hcInsert,he,col,hcRecord,outside] using congrArg st.2 same
    · simp [hcInsert,he,col]

private theorem hcForward_outside_hook {μ : YoungDiagram} (t : HCGrid) (z : Cell) (hz : z ∉ μ) :
    (hcForward μ.cells t).2 z = 0 := by
  have fold (pivots : List Cell) (enrolled : ∀ c ∈ pivots, c ∈ μ)
      (st : HCGrid × HCGrid) : (pivots.foldl (hcInsert μ.cells) st).2 z = st.2 z := by
    induction pivots generalizing st with
    | nil => rfl
    | cons p rest ih =>
      have hr : ∀ c ∈ rest, c ∈ μ := fun c hc => enrolled c (List.mem_cons_of_mem p hc)
      have hp := enrolled p List.mem_cons_self
      exact (ih hr (hcInsert μ.cells st p)).trans (hcInsert_outside_hook st p hp z hz)
  exact fold _ (fun c hc => hcColumnOrder_mem.mp (List.mem_reverse.mp hc)) _

theorem hcForwardTyped_raw {μ : YoungDiagram} {k : ℕ} (c : HCSignedContent k μ.cells) :
    hcForward μ.cells (hcContentGrid c) =
      (hcTableauGrid (hcForwardTyped c).1,hcHookGrid (hcForwardTyped c).2) := by
  let input := hcContentGrid c
  have pad : gridPad μ.cells (fun _ => 1) input = input := by
    funext z
    by_cases hm : z ∈ μ.cells <;> simp [input,gridPad,hcContentGrid,hm]
  have he := hcForward_gridPad μ.cells (fun _ => 1) input
  rw [pad] at he
  apply Prod.ext
  · funext z
    obtain ⟨i,j⟩ := z
    change (hcForward μ.cells input).1 (i,j) =
      (if (i,j) ∈ μ.cells then (hcForward μ.cells input).1 (i,j) else 1)
    by_cases hm : (i,j) ∈ μ.cells
    · simp [hm]
    · have h := congrFun (congrArg Prod.fst he) (i,j)
      simpa only [gridPadState,gridPad,if_neg hm] using h
  · funext z
    by_cases hm : z ∈ μ.cells
    · simp only [hcHookGrid,dif_pos hm]
      rfl
    · simpa only [hcHookGrid,dif_neg hm] using hcForward_outside_hook input z hm

theorem hcContentGrid_injective (μ : YoungDiagram) (k : ℕ) :
    Function.Injective (@hcContentGrid μ k) := by
  intro c d eq
  funext z
  apply Subtype.ext
  have h := congrFun eq z.val
  simpa only [hcContentGrid,dif_pos z.property] using h

private def hcOutputGrid {μ : YoungDiagram} {k : ℕ}
    (v : HCTableau μ k × HCSignedHook μ.cells) : HCGrid × HCGrid :=
  (hcTableauGrid v.1,hcHookGrid v.2)

private theorem hcOutputGrid_injective (μ : YoungDiagram) (k : ℕ) :
    Function.Injective (@hcOutputGrid μ k) := by
  rintro ⟨T,h⟩ ⟨S,g⟩ eq
  apply Prod.ext
  · apply HCTableau.ext
    funext i j
    exact congrFun (congrArg Prod.fst eq) (i,j)
  · funext z
    apply Subtype.ext
    have he := congrFun (congrArg Prod.snd eq) z.val
    simpa only [hcOutputGrid,hcHookGrid,dif_pos z.property] using he

/-- Construct an equivalence with the literal forward and backward HC
algorithms. Uniqueness of the inverse follows by recovering the complete
signed content grid from the sorted pair. -/
noncomputable def hcTrace_from_left (μ : YoungDiagram) (k : ℕ)
    (left : ∀ t : HCGrid, hcBackward μ.cells (hcForward μ.cells t).1 (hcForward μ.cells t).2 =
      some (t,fun _ => 0)) : HCTraceEquiv μ k := by
  classical
  let inv (y : HCTableau μ k × HCSignedHook μ.cells) : HCSignedContent k μ.cells :=
    Classical.choose (hcBackward_typed y.1 y.2)
  have back (y : HCTableau μ k × HCSignedHook μ.cells) :
      hcBackward μ.cells (hcTableauGrid y.1) (hcHookGrid y.2) =
        some (hcContentGrid (inv y),fun _ => 0) :=
    (Classical.choose_spec (hcBackward_typed y.1 y.2)).1
  have right (y : HCTableau μ k × HCSignedHook μ.cells) : hcForwardTyped (inv y)=y := by
    apply hcOutputGrid_injective μ k
    exact (hcForwardTyped_raw (inv y)).symm.trans
      (Classical.choose_spec (hcBackward_typed y.1 y.2)).2
  have restore (c : HCSignedContent k μ.cells) : inv (hcForwardTyped c)=c := by
    have he := left (hcContentGrid c)
    rw [hcForwardTyped_raw c] at he
    have same := Option.some.inj ((back (hcForwardTyped c)).symm.trans he)
    exact hcContentGrid_injective μ k (congrArg Prod.fst same)
  refine ⟨⟨hcForwardTyped,inv,restore,right⟩,?_,?_⟩
  · exact hcForwardTyped_raw
  · intro t h
    exact back (t,h)

end TableauFleet

/-! # Candidate coordinates before and after recording a forward path -/

namespace TableauFleet

def hcCandidateCell (col row : ℕ) (offset : ℤ) : Cell :=
  (row, col + (-offset).toNat)

/-- The newly written mark in the endpoint row encodes the exact endpoint
of the actual walk, including a walk of length zero. -/
theorem hcInsert_marks_endpoint (shape : YoungDiagram) (t h : HCGrid) (pivot : Cell)
    (hp : pivot ∈ shape.cells) :
    let endpoint := (hcForwardWalk shape.cells (hcFuel shape.cells) t pivot).2
    let marker : Cell := (endpoint.1, pivot.2)
    let out := (hcInsert shape.cells (t,h) pivot).2
    marker ∈ shape.cells ∧ pivot.1 ≤ marker.1 ∧ out marker ≤ 0 ∧
      hcCandidateCell pivot.2 marker.1 (out marker) = endpoint := by
  let endpoint := (hcForwardWalk shape.cells (hcFuel shape.cells) t pivot).2
  obtain ⟨hm, hi, hj, _⟩ := hcWalk_preserves shape.cells (hcFuel shape.cells) t pivot hp
  change pivot.1 ≤ endpoint.1 at hi
  change pivot.2 ≤ endpoint.2 at hj
  have markCell : (endpoint.1, pivot.2) ∈ shape.cells :=
    shape.up_left_mem (le_refl _) hj hm
  have markValue : (hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2) =
      -((endpoint.2 : ℤ) - pivot.2) := by
    change (if pivot.2 = pivot.2 then
      hcRecord pivot.1 endpoint.1 ((endpoint.2 : ℤ) - pivot.2)
        (fun r => h (r,pivot.2)) endpoint.1 else h (endpoint.1,pivot.2)) = _
    simp [hcRecord, hi]
  change (endpoint.1,pivot.2) ∈ shape.cells ∧ pivot.1 ≤ endpoint.1 ∧
      (hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2) ≤ 0 ∧
      hcCandidateCell pivot.2 endpoint.1
        ((hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2)) = endpoint
  rw [markValue]
  refine ⟨markCell, hi, by omega, ?_⟩
  apply Prod.ext
  · rfl
  · change pivot.2 + (- -((endpoint.2 : ℤ) - pivot.2)).toNat = endpoint.2
    omega

/-- Markers below the new endpoint do not change. -/
theorem hcCandidate_below (first last col row : ℕ) (d : ℤ) (h : ℕ → ℤ)
    (below : last < row) :
    hcRecord first last d h row = h row ∧
      hcCandidateCell col row (hcRecord first last d h row) = hcCandidateCell col row (h row) := by
  have out : ¬(first ≤ row ∧ row ≤ last) := by omega
  simp [hcRecord, out]

/-- Each surviving mark above the endpoint came from a strictly negative
old mark, one row lower and one column farther right. -/
theorem hcCandidate_shift (first last col row : ℕ) (d : ℤ) (h : ℕ → ℤ)
    (lo : first ≤ row) (hi : row < last)
    (candidate : hcRecord first last d h row ≤ 0) :
    h (row + 1) < 0 ∧
      hcDown (hcRight (hcCandidateCell col row (hcRecord first last d h row))) =
        hcCandidateCell col (row+1) (h (row+1)) := by
  have inside : first ≤ row ∧ row ≤ last := ⟨lo, hi.le⟩
  have changed : hcRecord first last d h row = h (row+1) + 1 := by
    simp [hcRecord, inside, Nat.ne_of_lt hi]
  rw [changed] at candidate ⊢
  constructor
  · omega
  · apply Prod.ext
    · rfl
    · change col + (-(h (row+1) + 1)).toNat + 1 = col + (-(h (row+1))).toNat
      omega

/-- At the start of a fresh column the only initially eligible row is the
bottom row, so a successful endpoint needs no path comparison there. -/
theorem hcCandidate_bottomRow (s : Finset Cell) (pivot origin : Cell)
    (hcol : origin.2 = pivot.2) (hrow : pivot.1 ≤ origin.1)
    (hbot : ∀ x ∈ s, x.2 = pivot.2 → x.1 ≤ pivot.1) (ho : origin ∈ s) :
    origin = pivot := by
  have upper := hbot origin ho hcol
  exact Prod.ext (by omega) hcol

end TableauFleet

/-! # Recovering the exact old hook and its checked path in the two nonterminal rows -/

namespace TableauFleet

def HCAllCandidates (s : Finset Cell) (t h : HCGrid) (p : Cell) : Prop :=
  ∀ c, hcEnrolled s h p c → ∃ q, hcCandidatePath s t h p c q

/-- The next insertion either starts a fresh column at its bottom, or has
the complete successful family of candidates for the preceding row. -/
def HCOldCandidates (shape : YoungDiagram) (t h : HCGrid) (p : Cell) : Prop :=
  (∀ c ∈ shape.cells, c.2 = p.2 → c.1 ≤ p.1) ∨
    HCAllCandidates shape.cells t h (hcDown p)

theorem hcRecorded_at (s : Finset Cell) (t h : HCGrid) (p c : Cell) (col : c.2 = p.2) :
    (hcInsert s (t,h) p).2 c =
      hcRecord p.1 (hcForwardWalk s (hcFuel s) t p).2.1
        (((hcForwardWalk s (hcFuel s) t p).2.2 : ℤ)-p.2) (fun r => h (r,p.2)) c.1 := by
  cases walk : hcForwardWalk s (hcFuel s) t p with
  | mk table endpoint => simp [hcInsert, walk, col]

theorem hcNew_endpoint_candidate (μ : YoungDiagram) (t h : HCGrid) (p : Cell)
    (hp : p ∈ μ.cells) (path : List Cell)
    (raw : hcBackPath μ.cells (hcInsert μ.cells (t,h) p).1 p (μ.cells.card+1)
      (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2 = some path) :
    let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
    hcCandidatePath μ.cells (hcInsert μ.cells (t,h) p).1 (hcInsert μ.cells (t,h) p).2
      p (e.1,p.2) path := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  obtain ⟨mem,row,mark,origin⟩ := hcInsert_marks_endpoint μ t h p hp
  have eq : hcHookStart v p (e.1,p.2) = e := origin
  refine ⟨⟨hcColumnOrder_mem.mpr mem,rfl,row,mark⟩,?_,?_⟩
  · rw [eq]
    exact (hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp).1
  · change hcBackPath μ.cells (hcInsert μ.cells (t,h) p).1 p (μ.cells.card+1)
        (hcHookStart v p (e.1,p.2)) = some path
    rw [eq]
    exact raw

/-- A mark strictly above the new endpoint is the northwest shift of a
strictly negative old mark. Its exact old path is recovered from the
previous insertion's successful family. -/
theorem hcUpper_oldCandidate (μ : YoungDiagram) (t h : HCGrid) (p c : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p)
    (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c)
    (above : c.1 < (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2.1) :
    let v := (hcInsert μ.cells (t,h) p).2
    let a := hcHookStart v p c
    let d : Cell := (c.1+1,p.2)
    ∃ xs, hcCandidatePath μ.cells t h (hcDown p) d xs ∧
      hcHookStart h (hcDown p) d = hcDown (hcRight a) ∧
      p.2 < (hcHookStart h (hcDown p) d).2 := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  let a := hcHookStart v p c
  let d : Cell := (c.1+1,p.2)
  change c.1 < e.1 at above
  have he := hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp
  have dm : d ∈ μ.cells := μ.up_left_mem (by change c.1+1 ≤ e.1; omega) he.2.2.1 he.1
  obtain ⟨cm,cc,cr,neg⟩ := enroll
  have recorded := hcRecorded_at μ.cells t h p c cc
  change v c = hcRecord p.1 e.1 ((e.2 : ℤ)-p.2) (fun r => h (r,p.2)) c.1 at recorded
  change v c ≤ 0 at neg
  rw [recorded] at neg
  obtain ⟨hneg,shift⟩ := hcCandidate_shift p.1 e.1 p.2 c.1 ((e.2 : ℤ)-p.2)
    (fun r => h (r,p.2)) cr above neg
  change h (c.1+1,p.2) < 0 at hneg
  have ed : hcEnrolled μ.cells h (hcDown p) d :=
    ⟨hcColumnOrder_mem.mpr dm,rfl,by change p.1+1≤c.1+1; omega,le_of_lt hneg⟩
  rcases prev with bot | all
  · have ub := bot d dm rfl
    change c.1+1 ≤ p.1 at ub
    omega
  · obtain ⟨xs,hxs⟩ := all d ed
    have eq : hcHookStart h (hcDown p) d = hcDown (hcRight a) := by
      change hcCandidateCell p.2 (c.1+1) (h (c.1+1,p.2)) =
        hcDown (hcRight (hcCandidateCell p.2 c.1 (v c)))
      rw [recorded]
      exact shift.symm
    refine ⟨xs,hxs,eq,?_⟩
    change p.2 < p.2 + (-(h (c.1+1,p.2))).toNat
    omega

/-- Below the endpoint both the hook cell and the decoded origin are unchanged. -/
theorem hcLower_oldCandidate (μ : YoungDiagram) (t h : HCGrid) (p c : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p)
    (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c)
    (below : (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2.1 < c.1) :
    let v := (hcInsert μ.cells (t,h) p).2
    ∃ xs, hcCandidatePath μ.cells t h (hcDown p) c xs ∧
      hcHookStart h (hcDown p) c = hcHookStart v p c := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  obtain ⟨cm,cc,cr,neg⟩ := enroll
  have hm := hcColumnOrder_mem.mp cm
  have he := (hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp).2.1
  have orig : (c.1,p.2) = c := Prod.ext rfl cc.symm
  have value : v c = h c := by
    rw [show v c = _ from hcRecorded_at μ.cells t h p c cc]
    exact (hcCandidate_below p.1 e.1 p.2 c.1 ((e.2 : ℤ)-p.2)
      (fun r => h (r,p.2)) below).1.trans (congrArg h orig)
  rcases prev with bot | all
  · have ub := bot c hm cc
    omega
  · have ed : hcEnrolled μ.cells h (hcDown p) c :=
      ⟨cm,cc,by change p.1+1≤c.1; omega,by simpa only [← value] using neg⟩
    obtain ⟨xs,hxs⟩ := all c ed
    refine ⟨xs,hxs,?_⟩
    change (c.1,p.2+(-(h c)).toNat) = (c.1,p.2+(-(v c)).toNat)
    rw [value]

end TableauFleet

/-!
# The upper boundary for a later forward path

A horizontal edge of an old backward path supplies a strict numerical
barrier in the square immediately above it. A forward slide starting above
this boundary can stop or move right there, and cannot cross down.
-/

namespace TableauFleet

def HCCeiling (s : Finset Cell) (original : HCGrid) (minCol : ℕ) (limit : ℕ → ℕ) : Prop :=
  Monotone limit ∧ ∀ c ∈ s, minCol ≤ c.2 → c.1 = limit c.2 → hcDown c ∈ s →
    hcRight c ∈ s ∧ original (hcRight c) + 1 < original (hcDown c)

private theorem hcFwd_down_forbidden (v x y : ℤ) (gap : x+1 < y) :
    hcForwardChoice v (some x) (some y) ≠ .down := by
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, gap]

private theorem hcEdge_preserves_future (base t : HCGrid) (a b : Cell)
    (d : ℤ) (hn : a ≠ b) (progress : hcRank a < hcRank b)
    (future : ∀ z, hcRank a < hcRank z → t z = base z) :
    ∀ z, hcRank b < hcRank z → (hcSlideEdge a b hn d t) z = base z := by
  intro z hz
  have na : z ≠ a := by
    intro eq; subst z; omega
  have nb : z ≠ b := by
    intro eq; subst z; omega
  simpa [hcSlideEdge, na, nb] using future z (progress.trans hz)

/-- This theorem holds for every fuel, so it bounds every visited cell of
the actual forward path. The static comparison grid remains valid because
all comparisons use cells strictly ahead of the current row-plus-column
rank. -/
theorem hcForwardWalk_under_ceiling (s : Finset Cell) (original : HCGrid)
    (minCol : ℕ) (limit : ℕ → ℕ) (bound : HCCeiling s original minCol limit) (fuel : ℕ) (t : HCGrid)
    (a : Cell) (ha : a ∈ s) (col : minCol ≤ a.2) (start : a.1 ≤ limit a.2)
    (future : ∀ z, hcRank a < hcRank z → t z = original z) :
    let last := (hcForwardWalk s fuel t a).2
    last.1 ≤ limit last.2 := by
  induction fuel generalizing t a with
  | zero => exact start
  | succ n ih =>
    have east : hcRank a < hcRank (hcRight a) := by simp [hcRank, hcRight]
    have south : hcRank a < hcRank (hcDown a) := by simp [hcRank, hcDown]
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => simpa only [hcForwardWalk, ch] using start
    | right =>
      have hr := hcRightSupported s t a ch
      have pos : (hcRight a).1 ≤ limit (hcRight a).2 :=
        start.trans (bound.1 (Nat.le_succ a.2))
      simp only [hcForwardWalk, ch]
      exact ih _ _ hr (col.trans (Nat.le_succ _)) pos (hcEdge_preserves_future _ _ _ _ _ _ east future)
    | down =>
      have hd := hcDownSupported s t a ch
      have strict : a.1 < limit a.2 := by
        by_contra! no
        have wall : a.1 = limit a.2 := by omega
        obtain ⟨hr, gap⟩ := bound.2 a ha col wall hd
        have rd : hcRead s t (hcRight a) = some (original (hcRight a)) := by
          simp [hcRead, hr, future _ east]
        have dd : hcRead s t (hcDown a) = some (original (hcDown a)) := by
          simp [hcRead, hd, future _ south]
        exact (hcFwd_down_forbidden (t a) _ _ gap) (by simpa only [rd,dd] using ch)
      have pos : (hcDown a).1 ≤ limit (hcDown a).2 := strict
      simp only [hcForwardWalk, ch]
      exact ih _ _ hd col pos (hcEdge_preserves_future _ _ _ _ _ _ south future)

/-- The modified backward rule on an old horizontal edge supplies the
strict forward barrier in the adjoining square. -/
theorem hcWall_from_backward_left (left upper : ℤ)
    (ch : hcBackwardChoice (some left) (some upper) = .right) : upper + 1 < left := by
  by_contra! no
  have nw : ¬ left - 1 > upper := by omega
  simp [hcBackwardChoice, nw] at ch

/-- A horizontal step of an earlier forward path raises its old right
entry. Strict column increase then gives the wall for the next insertion. -/
theorem hcWall_from_forward_right (x upper : ℤ) (column : upper < x) :
    upper + 1 < x + 1 := by omega

end TableauFleet

namespace TableauFleet

theorem hcWestIn_cons_cases {i j : ℕ} {a : Cell} {xs : List Cell}
    (h : HCWestIn i j (a :: xs)) :
    (a = (i,j+1) ∧ ∃ rest, xs = (i,j) :: rest) ∨ HCWestIn i j xs := by
  cases h with
  | here rest => exact Or.inl ⟨rfl,rest,rfl⟩
  | later a h => exact Or.inr h

theorem HCBackReads.at_west {s : Finset Cell} {t : HCGrid} {p a : Cell}
    {xs : List Cell} (tr : HCBackReads s t p a xs) {i j : ℕ} (west : HCWestIn i j xs) :
    hcBackDir s t p (i,j+1) = .right := by
  induction tr with
  | done =>
    rcases hcWestIn_cons_cases west with ⟨_,ys,hy⟩ | nil
    · cases hy
    · cases nil
  | @west b ys dir tail ih =>
    rcases hcWestIn_cons_cases west with ⟨he,_⟩ | later
    · exact he ▸ dir
    · exact ih later
  | @north b ys dir tail ih =>
    rcases hcWestIn_cons_cases west with ⟨he,rest,hy⟩ | later
    · obtain ⟨us,hu⟩ := tail.trace.head
      have hb : b = (i,j) := (List.cons.inj (hu.symm.trans hy)).1
      have bad := congrArg Prod.fst he
      change b.1+1 = i at bad
      rw [hb] at bad
      omega
    · exact ih later

def hcOwnFloor (p : Cell) (path : List Cell) (j : ℕ) := hcColumnFloor p path j - 1

theorem hcOwnFloor_mono (p : Cell) (path : List Cell) : Monotone (hcOwnFloor p path) :=
  fun _ _ h => Nat.sub_le_sub_right ((hcColumnFloor_mono p path) h) 1

theorem hcColumnFloor_step_eq {p b : Cell} {ys : List Cell} (tail : HCBackTrace p b ys)
    (a : Cell) (k : ℕ) :
    hcColumnFloor p (a :: ys) k = hcColumnFloor p ys k + if b.1 < a.1 ∧ b.2 < k then 1 else 0 := by
  obtain ⟨rest,rfl⟩ := tail.head
  rfl

/-- Every vertex of the path is on or below its west-edge floor in the
same column. The subtraction converts the next-pivot barrier to the
floor for this path's own pivot. -/
theorem HCBackTrace.at_ownFloor {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (z : Cell) (hz : z ∈ xs) : hcOwnFloor p xs z.2 ≤ z.1 := by
  induction tr generalizing z with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    simp [hcOwnFloor,hcColumnFloor]
  | @step a b ys edge tail ih =>
    rcases edge with rfl | rfl
    · have same (k : ℕ) : hcOwnFloor p (hcRight b :: ys) k = hcOwnFloor p ys k := by
        simp [hcOwnFloor,hcColumnFloor_step_eq tail,hcRight]
      rw [same]
      rcases List.mem_cons.mp hz with rfl | hmem
      · have last := (hcColumnFloor_cuts tail).2.1 (b.2+1) (Nat.lt_succ_self _)
        simp [hcOwnFloor,hcRight,last]
      · exact ih _ hmem
    · rcases List.mem_cons.mp hz with rfl | hmem
      · have bmem : b ∈ ys := by obtain ⟨rest,rfl⟩ := tail.head; simp
        have hb := ih b bmem
        simpa [hcOwnFloor,hcColumnFloor_step_eq tail,hcDown] using
          (show hcOwnFloor p ys b.2 ≤ b.1+1 by omega)
      · have hzcol := (tail.le_start z hmem).2
        simpa [hcOwnFloor,hcColumnFloor_step_eq tail,hcDown,Nat.not_lt.mpr hzcol]
          using ih z hmem

/-- The west edges on a successful path already determine a valid lower
barrier for every other backward walk in the unchanged tableau. -/
theorem hcBarrier_of_own_path {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) :
    HCBackBarrier shape t p origin.2 (hcOwnFloor p path) := by
  have reads := hcBackPath_reads shape.cells t p budget origin path ok
  obtain ⟨left,_,cuts⟩ := hcColumnFloor_cuts reads.trace
  have base : hcOwnFloor p path p.2 = p.1 := by simp [hcOwnFloor,left _ le_rfl]
  refine ⟨hcOwnFloor_mono p path,base,?_⟩
  intro c _ lo hi eqrow diff
  have hcol : p.2 < c.2 := by
    by_contra hn
    have hc : c.2 = p.2 := by omega
    exact diff (Prod.ext (by simpa [hc,base] using eqrow) hc)
  obtain ⟨i,edge,hfloor⟩ := cuts c.2 hcol hi
  have row : c.1 = i := by simpa [hcOwnFloor,hfloor] using eqrow
  have cell : c = (i,(c.2-1)+1) := Prod.ext row (by omega)
  have old := reads.at_west edge
  rw [← cell] at old
  rw [old]
  decide

theorem hcBackPath_ownFloor {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) (q : Cell)
    (hq : q ∈ shape.cells) (left : p.2 ≤ q.2) (right : q.2 ≤ origin.2)
    (below : hcOwnFloor p path q.2 ≤ q.1) :
    ∃ ys, hcBackPath shape.cells t p (shape.cells.card + 1) q = some ys ∧
      ∀ c ∈ ys, c ∈ shape ∧ p.2 ≤ c.2 ∧ c.2 ≤ origin.2 ∧ hcOwnFloor p path c.2 ≤ c.1 := by
  have room := hcRank_succ_le_card (μ := shape) hq
  exact hcBackPath_in_barrier (hcBarrier_of_own_path ok) _ q hq left right below (by omega)

/-- A comparison candidate below and weakly left of a vertex of the
original route must reach the same distinguished cell. -/
theorem hcBackPath_below_vertex {shape : YoungDiagram} {t : HCGrid} {p origin : Cell}
    {path : List Cell} {budget : ℕ}
    (ok : hcBackPath shape.cells t p budget origin = some path) {q z : Cell}
    (hq : q ∈ shape.cells) (left : p.2 ≤ q.2) (hz : z ∈ path)
    (col : q.2 ≤ z.2) (row : z.1 ≤ q.1) :
    ∃ ys, hcBackPath shape.cells t p (shape.cells.card + 1) q = some ys := by
  have tr := (hcBackPath_reads _ _ _ _ _ _ ok).trace
  have below := ((hcOwnFloor_mono p path col).trans (tr.at_ownFloor z hz)).trans row
  obtain ⟨ys,hy,_⟩ := hcBackPath_ownFloor ok q hq left (col.trans (tr.le_start z hz).2) below
  exact ⟨ys,hy⟩

end TableauFleet

/-! # Horizontal comparisons certified by an actual older backward path -/

namespace TableauFleet

/-- The orientation at every edge retains its actual local comparison. -/
inductive HCComparedTrace (s : Finset Cell) (t : HCGrid) (p : Cell) : Cell → List Cell → Prop
  | done : HCComparedTrace s t p p [p]
  | west {a b : Cell} {xs : List Cell} (shape : a = hcRight b)
      (dir : hcBackDir s t p a = .right) (tail : HCComparedTrace s t p b xs) :
      HCComparedTrace s t p a (a :: xs)
  | north {a b : Cell} {xs : List Cell} (shape : a = hcDown b)
      (dir : hcBackDir s t p a = .down) (tail : HCComparedTrace s t p b xs) :
      HCComparedTrace s t p a (a :: xs)

theorem HCComparedTrace.trace {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCComparedTrace s t p a xs) : HCBackTrace p a xs := by
  induction h with
  | done => exact .done
  | west sh _ _ ih => exact .step (Or.inl sh) ih
  | north sh _ _ ih => exact .step (Or.inr sh) ih

theorem HCComparedTrace.reads {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (tr : HCComparedTrace s t p a xs) : HCBackReads s t p a xs := by
  induction tr with
  | done => exact .done
  | west sh dir _ ih =>
    subst_vars
    exact .west dir ih
  | north sh dir _ ih =>
    subst_vars
    exact .north dir ih

theorem HCBackReads.compared {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (reads : HCBackReads s t p a xs) : HCComparedTrace s t p a xs := by
  induction reads with
  | done => exact .done
  | west dir _ ih => exact .west rfl dir ih
  | north dir _ ih => exact .north rfl dir ih

theorem hcBackPath_compared (s : Finset Cell) (t : HCGrid) (p : Cell)
    (fuel : ℕ) (a : Cell) (xs : List Cell) (h : hcBackPath s t p fuel a = some xs) :
    HCComparedTrace s t p a xs := (hcBackPath_reads s t p fuel a xs h).compared

theorem HCComparedTrace.west_dir {s : Finset Cell} {t : HCGrid} {p a : Cell}
    {xs : List Cell} {i j : ℕ} (tr : HCComparedTrace s t p a xs) (edge : HCWestIn i j xs) :
    hcBackDir s t p (i,j+1) = .right := tr.reads.at_west edge

/-- The ceiling at column j is one above the horizontal edge connecting j
to j+1. After the old endpoint column the bound is vacuous. -/
def hcPathCeiling (s : Finset Cell) (p a : Cell) (xs : List Cell) (j : ℕ) : ℕ :=
  hcColumnFloor p xs (j+1) - 2 + if a.2 ≤ j then s.sup Prod.fst + 1 else 0

theorem hcPathCeiling_mono (s : Finset Cell) (p a : Cell) (xs : List Cell) :
    Monotone (hcPathCeiling s p a xs) := by
  intro j k hj
  have mono : hcColumnFloor p xs (j+1) ≤ hcColumnFloor p xs (k+1) :=
    hcColumnFloor_mono p xs (Nat.succ_le_succ hj)
  unfold hcPathCeiling
  by_cases first : a.2 ≤ j <;> by_cases second : a.2 ≤ k <;>
    simp only [first,second,if_true,if_false] <;> omega

/-- For two consecutive pivots in the same column, every possible crossing
with a horizontal edge of an older backward path encounters its strict
comparison. No information about the new distinguished value is required. -/
theorem hcCeiling_of_backward (shape : YoungDiagram) (t : HCGrid) (p a : Cell)
    (xs : List Cell) (tr : HCComparedTrace shape.cells t p a xs)
    (hs : ∀ z ∈ xs, z ∈ shape.cells) (positiveRow : 0 < p.1) :
    HCCeiling shape.cells t p.2 (hcPathCeiling shape.cells p a xs) := by
  refine ⟨hcPathCeiling_mono _ _ _ _, ?_⟩
  intro c hc minCol wall downMem
  have cuts := hcColumnFloor_cuts tr.trace
  by_cases beyond : a.2 ≤ c.2
  · have top : c.1 ≤ shape.cells.sup Prod.fst := Finset.le_sup hc
    simp only [hcPathCeiling,if_pos beyond] at wall
    omega
  · have within : c.2+1 ≤ a.2 := by omega
    obtain ⟨r,west,cut⟩ := cuts.2.2 (c.2+1) (by omega) within
    simp only [Nat.add_sub_cancel] at west
    have baseFloor := cuts.1 p.2 (by rfl)
    have increase := hcColumnFloor_mono p xs (show p.2 ≤ c.2+1 by omega)
    have rpos : 0 < r := by omega
    have row : c.1+1 = r := by
      simp only [hcPathCeiling,if_neg beyond,Nat.add_zero,cut] at wall
      omega
    have highMem := hs _ west.high_mem
    have upperMem : hcRight c ∈ shape.cells := shape.up_left_mem
      (show c.1 ≤ r by omega) (le_refl _) highMem
    refine ⟨upperMem,?_⟩
    have choice := tr.west_dir west
    have anchor : p.2 < c.2+1 := by omega
    have downEq : (r,c.2) = hcDown c := Prod.ext row.symm rfl
    have upperEq : (r-1,c.2+1) = hcRight c := Prod.ext (show r-1 = c.1 by omega) rfl
    have chosen : hcBackwardChoice (some (t (hcDown c))) (some (t (hcRight c))) = .right := by
      simpa [hcBackDir,anchor,rpos,hcRead,downEq,upperEq,downMem,upperMem] using choice
    exact hcWall_from_backward_left _ _ chosen

end TableauFleet

/-! # Separation from every horizontal edge of the preceding candidate path -/

namespace TableauFleet

/-- Each particular horizontal edge computes the relevant column floor. -/
theorem hcColumnFloor_atWest {p a : Cell} {xs : List Cell} {i j : ℕ}
    (tr : HCBackTrace p a xs) (west : HCWestIn i j xs) :
    hcColumnFloor p xs (j+1) = i+1 := by
  induction west generalizing p a with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      obtain ⟨r,head⟩ := tail.head
      have eq : b = (i,j) := (List.cons.inj head).1.symm
      subst b
      have cut := (hcColumnFloor_cuts tail).2.1 (j+1) (by omega)
      simpa only [hcColumnFloor,lt_self_iff_false,false_and,if_false,Nat.add_zero] using cut
  | @later xs c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ _ tail =>
      have bcol := (tail.le_start (i,j+1) edge.high_mem).2
      have no : ¬ b.2 < j+1 := by omega
      obtain ⟨rs,hr⟩ := tail.head
      subst xs
      have value := ih tail
      simpa only [hcColumnFloor,no,and_false,if_false,Nat.add_zero] using value

/-- Start immediately above the pivot of an older candidate's backward
path. Every prefix of the next forward insertion stays strictly above
each horizontal step of that older path in the same column. -/
theorem hcForward_strictly_above_old_west (shape : YoungDiagram) (t : HCGrid) (p a : Cell)
    (xs : List Cell) (compared : HCComparedTrace shape.cells t p a xs)
    (support : ∀ z ∈ xs, z ∈ shape.cells) (positive : 0 < p.1)
    (pivot : Cell) (row : pivot.1 + 1 = p.1) (col : pivot.2 = p.2)
    (hp : pivot ∈ shape.cells) (fuel : ℕ) (i j : ℕ)
    (edge : HCWestIn i j xs) (atCol : (hcForwardWalk shape.cells fuel t pivot).2.2 = j) :
    (hcForwardWalk shape.cells fuel t pivot).2.1 < i := by
  have tr := compared.trace
  have wall := hcCeiling_of_backward shape t p a xs compared support positive
  have floorStart := (hcColumnFloor_cuts tr).1 p.2 (by rfl)
  have step := hcColumnFloor_mono p xs (show p.2 ≤ pivot.2+1 by omega)
  have start : pivot.1 ≤ hcPathCeiling shape.cells p a xs pivot.2 := by
    unfold hcPathCeiling
    split <;> omega
  have bound := hcForwardWalk_under_ceiling shape.cells t p.2
    (hcPathCeiling shape.cells p a xs) wall fuel t pivot hp (by omega) start (fun _ _ => rfl)
  change (hcForwardWalk shape.cells fuel t pivot).2.1 ≤
    hcPathCeiling shape.cells p a xs (hcForwardWalk shape.cells fuel t pivot).2.2 at bound
  have aj := (tr.le_start (i,j+1) edge.high_mem).2
  have nonterminal : ¬ a.2 ≤ j := by omega
  have floorJ := hcColumnFloor_atWest tr edge
  have baseRow := (hcColumnFloor_cuts tr).1 p.2 (by rfl)
  have hcol : p.2 ≤ j := by
    -- Every west edge ends weakly to the right of the path's pivot.
    have go {q : Cell} {ps : List Cell} (ht : HCBackTrace p q ps)
        (w : HCWestIn i j ps) : p.2 ≤ j := by
      induction w generalizing q with
      | here rest =>
        cases ht with
        | @step _ b _ _ tail =>
          obtain ⟨rs,hr⟩ := tail.head
          have e : b = (i,j) := (List.cons.inj hr).1.symm
          subst b
          exact tail.pivot_le.2
      | later _ w ih =>
        cases ht with
        | done => cases w
        | step _ tail => exact ih tail
    exact go tr edge
  have higher := hcColumnFloor_mono p xs (show p.2 ≤ j+1 by omega)
  rw [atCol] at bound
  simp only [hcPathCeiling,if_neg nonterminal,Nat.add_zero,floorJ] at bound
  omega

end TableauFleet

/-! # An earlier hook mark shifted northwest has an east witness on the new path -/

namespace TableauFleet

def hcSwap (c : Cell) : Cell := (c.2,c.1)

theorem HCBackTrace.swap_axes {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    HCBackTrace (hcSwap p) (hcSwap a) (xs.map hcSwap) := by
  induction tr with
  | done => exact .done
  | step edge _ ih =>
    apply HCBackTrace.step _ ih
    rcases edge with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem hcSwap_back_mem {xs : List Cell} {q : Cell} (h : q ∈ xs.map hcSwap) :
    hcSwap q ∈ xs := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact hz

/-- A monotone trace from row p.1 to row a.1 crosses each intervening row
by a vertical edge with both endpoints at the same column. -/
theorem HCBackTrace.crosses_row {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (r : ℕ) (lower : p.1 < r) (upper : r ≤ a.1) :
    ∃ j, (r-1,j) ∈ xs ∧ (r,j) ∈ xs := by
  obtain ⟨j,west,_⟩ := (hcColumnFloor_cuts tr.swap_axes).2.2 r lower upper
  have hh := hcSwap_back_mem west.high_mem
  have hl := hcSwap_back_mem west.low_mem
  have pos : r-1+1 = r := by omega
  exact ⟨j,hl,by simpa only [hcSwap,pos] using hh⟩

/-- If the hook recorder shifts an old mark (r,l) to (r-1,l-1), and this
new mark is strictly above the forward endpoint, the new forward path
contains a cell strictly east of the mark in exactly row r-1. -/
theorem hcShifted_east_witness (shape : YoungDiagram) (t : HCGrid)
    (oldPivot newPivot oldMark newEnd : Cell) (oldPath newPath : List Cell)
    (old : HCComparedTrace shape.cells t oldPivot oldMark oldPath)
    (oldSupport : ∀ z ∈ oldPath, z ∈ shape.cells)
    (tr : HCBackTrace newPivot newEnd newPath)
    (visited : ∀ z ∈ newPath, ∃ n, (hcForwardWalk shape.cells n t newPivot).2 = z)
    (newMem : newPivot ∈ shape.cells)
    (consecutive : newPivot.1+1 = oldPivot.1) (sameCol : newPivot.2 = oldPivot.2)
    (strictCol : oldPivot.2 < oldMark.2) (shifted : oldMark.1-1 < newEnd.1) :
    ∃ z ∈ newPath, oldMark.2-1 < z.2 ∧ z.1 = oldMark.1-1 := by
  have rp := old.trace.pivot_le.1
  have before : newPivot.1 < oldMark.1 := by omega
  have reached : oldMark.1 ≤ newEnd.1 := by omega
  obtain ⟨j,above,below⟩ := tr.crosses_row oldMark.1 before reached
  have leftPivot : oldPivot.2 ≤ j := by
    obtain ⟨n,eq⟩ := visited _ below
    have h := (hcWalk_preserves shape.cells n t newPivot newMem).2.2.1
    rw [eq] at h
    change newPivot.2 ≤ j at h
    omega
  have passed : oldMark.2 ≤ j := by
    by_contra! earlier
    obtain ⟨i,west,_⟩ := (hcColumnFloor_cuts old.trace).2.2 (j+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at west
    have maxRow := (old.trace.le_start _ west.high_mem).1
    change i ≤ oldMark.1 at maxRow
    obtain ⟨n,eq⟩ := visited _ below
    have atCol : (hcForwardWalk shape.cells n t newPivot).2.2 = j := congrArg Prod.snd eq
    have barrier := hcForward_strictly_above_old_west shape t oldPivot oldMark oldPath
      old oldSupport (by omega) newPivot consecutive sameCol newMem n i j west atCol
    rw [eq] at barrier
    change oldMark.1 < i at barrier
    omega
  exact ⟨(oldMark.1-1,j), above, by change oldMark.2-1 < j; omega, rfl⟩

end TableauFleet

/-! # An unchanged old mark cannot enter above and to the right of the forward endpoint -/

namespace TableauFleet

theorem hcWalk_unchanged_beyond (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (a z : Cell)
    (ha : a ∈ s)
    (beyond : (hcForwardWalk s fuel t a).2.1 < z.1 ∨ (hcForwardWalk s fuel t a).2.2 < z.2) :
    (hcForwardWalk s fuel t a).1 z = t z := by
  induction fuel generalizing t a with
  | zero => rfl
  | succ n ih =>
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => simp only [hcForwardWalk,ch]
    | right =>
      have hr := hcRightSupported s t a ch
      let step := hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t
      have endBounds := hcWalk_preserves s n step (hcRight a) hr
      simp only [hcForwardWalk,ch] at beyond ⊢
      have ys : (hcRight a).1 ≤ (hcForwardWalk s n step (hcRight a)).2.1 := endBounds.2.1
      have xs : (hcRight a).2 ≤ (hcForwardWalk s n step (hcRight a)).2.2 := endBounds.2.2.1
      have away : (hcRight a).1 < z.1 ∨ (hcRight a).2 < z.2 := by
        change _ ∨ _ at beyond
        rcases beyond with h|h
        · exact Or.inl (ys.trans_lt h)
        · exact Or.inr (xs.trans_lt h)
      have na : z ≠ a := by intro eq; subst z; simp [hcRight] at away
      have nb : z ≠ hcRight a := by intro eq; subst z; simp at away
      have restore := ih step (hcRight a) hr beyond
      simpa [step,hcSlideEdge,na,nb] using restore
    | down =>
      have hd := hcDownSupported s t a ch
      let step := hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t
      have endBounds := hcWalk_preserves s n step (hcDown a) hd
      simp only [hcForwardWalk,ch] at beyond ⊢
      have ys : (hcDown a).1 ≤ (hcForwardWalk s n step (hcDown a)).2.1 := endBounds.2.1
      have xs : (hcDown a).2 ≤ (hcForwardWalk s n step (hcDown a)).2.2 := endBounds.2.2.1
      have away : (hcDown a).1 < z.1 ∨ (hcDown a).2 < z.2 := by
        rcases beyond with h|h
        · exact Or.inl (ys.trans_lt h)
        · exact Or.inr (xs.trans_lt h)
      have na : z ≠ a := by intro eq; subst z; simp [hcDown] at away
      have nb : z ≠ hcDown a := by intro eq; subst z; simp at away
      have restore := ih step (hcDown a) hd beyond
      simpa [step,hcSlideEdge,na,nb] using restore

theorem hcRowEastOfWest {p a : Cell} {xs : List Cell} {i j : ℕ}
    (tr : HCBackTrace p a xs) (edge : HCWestIn i j xs) (z : Cell) (hz : z ∈ xs)
    (east : j < z.2) : i ≤ z.1 := by
  induction edge generalizing p a z with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · obtain ⟨rs,eq⟩ := tail.head
        have eb : b = (i,j) := (List.cons.inj eq).1.symm
        have cols := (tail.le_start z hz).2
        rw [eb] at cols
        change z.2 ≤ j at cols
        omega
  | @later rest c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ edgeAB tail =>
      rcases List.mem_cons.mp hz with rfl | hz
      · have below := (tail.le_start _ edge.high_mem).1
        change i ≤ b.1 at below
        rcases edgeAB with rfl | rfl <;> simp [hcRight,hcDown] <;> omega
      · exact ih tail z hz east

/-- On the older path, all vertices strictly east of the new endpoint
remain strictly below that endpoint. -/
theorem hcOld_beyond (shape : YoungDiagram) (t : HCGrid) (oldP newP mark : Cell)
    (path : List Cell) (tr : HCComparedTrace shape.cells t oldP mark path)
    (support : ∀ z ∈ path, z ∈ shape.cells) (newMem : newP ∈ shape.cells)
    (step : newP.1+1 = oldP.1) (col : newP.2 = oldP.2) (fuel : ℕ) (z : Cell)
    (hz : z ∈ path) (east : (hcForwardWalk shape.cells fuel t newP).2.2 < z.2) :
    (hcForwardWalk shape.cells fuel t newP).2.1 < z.1 := by
  let last := (hcForwardWalk shape.cells fuel t newP).2
  have low := (hcWalk_preserves shape.cells fuel t newP newMem).2.2.1
  have high := (tr.trace.le_start z hz).2
  change newP.2 ≤ last.2 at low
  change last.2 < z.2 at east
  obtain ⟨i,west,_⟩ := (hcColumnFloor_cuts tr.trace).2.2 (last.2+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at west
  have above := hcForward_strictly_above_old_west shape t oldP mark path tr
    support (by omega) newP step col newMem fuel i last.2 west rfl
  exact above.trans_le (hcRowEastOfWest tr.trace west z hz east)

theorem hcBackDir_southeast {s : Finset Cell} {t u : HCGrid} {oldP newP last z : Cell}
    (same : oldP.2 = newP.2) (below : last.1 < z.1) (east : last.2 < z.2)
    (unchanged : ∀ x, last.1 < x.1 ∨ last.2 < x.2 → u x = t x) :
    hcBackDir s u newP z = hcBackDir s t oldP z := by
  have west : u (z.1,z.2-1) = t (z.1,z.2-1) := unchanged _ (Or.inl below)
  have north : u (z.1-1,z.2) = t (z.1-1,z.2) := unchanged _ (Or.inr east)
  simp only [hcBackDir,hcRead,same,west,north]

end TableauFleet

/-! # Following an unchanged hook below the new endpoint until it joins the new path -/

namespace TableauFleet

/-- Outside the endpoint column, both the old and the new reverse walks follow
the same tested predecessor until they enter the region controlled by the new path. -/
theorem hcFollow_lower {μ : YoungDiagram} {t u : HCGrid} {oldP p e : Cell}
    (oldCol : oldP.2 = p.2) (pcol : p.2 ≤ e.2) (prow : p.1 ≤ e.1)
    (unchanged : ∀ z, e.1 < z.1 ∨ e.2 < z.2 → u z = t z)
    (join : ∀ a ∈ μ.cells, p.2 ≤ a.2 → a.2 ≤ e.2 → e.1 ≤ a.1 →
       ∀ n, hcRank a ≤ n → ∃ ys, hcBackPath μ.cells u p n a = some ys)
    (n : ℕ) (a : Cell) (xs : List Cell) (tr : HCComparedTrace μ.cells t oldP a xs)
    (ha : a ∈ μ.cells) (rank : hcRank a ≤ n)
    (near : a.2 ≤ e.2 → e.1 ≤ a.1)
    (side : ∀ z ∈ xs, e.2 < z.2 → e.1 < z.1) :
    ∃ ys, hcBackPath μ.cells u p n a = some ys ∧
      ∀ z ∈ ys, e.2 < z.2 → e.1 < z.1 := by
  induction n generalizing a xs with
  | zero =>
    have ap := tr.trace.pivot_le.2
    have x : a.1 + a.2 ≤ 0 := rank
    have close : a.2 ≤ e.2 := by omega
    obtain ⟨ys,ok⟩ := join a ha (by omega) close (near close) 0 rank
    refine ⟨ys,ok,?_⟩
    intro z hz east
    have bound := ((hcBackPath_compared _ _ _ _ _ _ ok).trace.le_start z hz).2
    omega
  | succ n ih =>
    have ap := tr.trace.pivot_le.2
    by_cases close : a.2 ≤ e.2
    · obtain ⟨ys,ok⟩ := join a ha (by omega) close (near close) _ rank
      refine ⟨ys,ok,?_⟩
      intro z hz east
      have bound := ((hcBackPath_compared _ _ _ _ _ _ ok).trace.le_start z hz).2
      omega
    have east : e.2 < a.2 := by omega
    obtain ⟨rest,head⟩ := tr.trace.head
    have below : e.1 < a.1 := side a (by simp [head]) east
    have dirEq := hcBackDir_southeast (s := μ.cells) oldCol below east unchanged
    have different : a ≠ p := by intro eq; rw [eq] at east; omega
    have valid : ¬(a.1 < p.1 ∨ a.2 < p.2) := by omega
    cases tr with
    | done => omega
    | @west _ b tail edge dir next =>
      have dir' := dirEq.trans dir
      have bmem : b ∈ μ.cells := by
        rw [edge] at ha
        exact μ.up_left_mem le_rfl (Nat.le_succ _) ha
      have rank' : hcRank b ≤ n := by
        change a.1 + a.2 ≤ n+1 at rank
        change b.1+b.2 ≤ n
        rw [edge] at rank
        simp only [hcRight] at rank
        omega
      have lower : e.1 ≤ b.1 := by simpa only [edge,hcRight] using below.le
      have sidetail : ∀ z ∈ tail, e.2 < z.2 → e.1 < z.1 :=
        fun z hz => side z (List.mem_cons_of_mem _ hz)
      obtain ⟨ys,ok,hys⟩ := ih b tail next bmem rank' (fun _ => lower) sidetail
      have coord : (a.1,a.2-1) = b := by
        rw [edge]
        simp [hcRight]
      refine ⟨a::ys,?_,?_⟩
      · unfold hcBackDir at dir'
        simp only [hcBackPath, if_neg different, if_neg valid, dir']
        simp [coord, ok]
      · intro z hz he
        rcases List.mem_cons.mp hz with rfl | hz
        · exact below
        · exact hys z hz he
    | @north _ b tail edge dir next =>
      have dir' := dirEq.trans dir
      have bmem : b ∈ μ.cells := by
        rw [edge] at ha
        exact μ.up_left_mem (Nat.le_succ _) le_rfl ha
      have rank' : hcRank b ≤ n := by
        change a.1 + a.2 ≤ n+1 at rank
        change b.1+b.2 ≤ n
        rw [edge] at rank
        simp only [hcDown] at rank
        omega
      have east' : e.2 < b.2 := by simpa only [edge,hcDown] using east
      have sidetail : ∀ z ∈ tail, e.2 < z.2 → e.1 < z.1 :=
        fun z hz => side z (List.mem_cons_of_mem _ hz)
      obtain ⟨ys,ok,hys⟩ := ih b tail next bmem rank' (by intro h; omega) sidetail
      have coord : (a.1-1,a.2) = b := by
        rw [edge]
        simp [hcDown]
      refine ⟨a::ys,?_,?_⟩
      · unfold hcBackDir at dir'
        simp only [hcBackPath, if_neg different, if_neg valid, dir']
        simp [coord, ok]
      · intro z hz he
        rcases List.mem_cons.mp hz with rfl | hz
        · exact below
        · exact hys z hz he

end TableauFleet

namespace TableauFleet

/-- Recover the actual HC minimum-key comparison from geometric
separation on the two sides of the marked endpoint. -/
theorem hcPriority_of_sides {s : Finset Cell} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k b = some ys)
    (upper : b.1 < a.1 → ∃ z ∈ xs, b.2 < z.2 ∧ z.1 ≤ b.1)
    (lower : a.1 < b.1 → ∀ z ∈ ys, z.1 ≤ a.1 → z.2 ≤ a.2)
    (equal : a.1 = b.1 → xs=ys) :
    compare (hcPathKey xs) (hcPathKey ys) ≠ .gt := by
  intro gt
  have swap := Std.OrientedOrd.eq_swap (a := hcPathKey ys) (b := hcPathKey xs)
  rw [gt] at swap
  have rev : compare (hcPathKey ys) (hcPathKey xs) ≠ .gt := by simp [swap]
  rcases lt_trichotomy a.1 b.1 with ab | same | ba
  · obtain ⟨z,hz,east,above⟩ := hcEarlier_path_east hy hx rev ab
    have := lower ab z hz above
    omega
  · rw [equal same,Std.ReflOrd.compare_self] at gt
    contradiction
  · obtain ⟨z,hz,east,above⟩ := upper ba
    have := hcOther_beyond_endpoint hy hx rev hz east
    omega

end TableauFleet

namespace TableauFleet

/-- Extend any previously certified prefix and record the set of endpoint
observations of the actual successive forward evaluations. -/
theorem hcForwardWalk_history_visits {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (p : Cell) (covered : HCSuffixCovered s active p)
    (fuel : ℕ) (initial t : HCGrid) (a : Cell) (xs : List Cell)
    (history : HCSlideHistory s p initial t a xs) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    ∃ ys, HCSlideHistory s p initial (hcForwardWalk s fuel t a).1 (hcForwardWalk s fuel t a).2 ys ∧
      ∀ z ∈ ys, z ∈ xs ∨ ∃ m ≤ fuel, (hcForwardWalk s m t a).2 = z := by
  induction fuel generalizing t a xs with
  | zero => exact ⟨xs, history, fun _ hz => Or.inl hz⟩
  | succ fuel ih =>
    have bounds := history.trace.pivot_le
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop =>
      exact ⟨xs,by simpa only [hcForwardWalk,ch] using history,fun _ hz => Or.inl hz⟩
    | right =>
      have hb := R.next a ha _ (hcRightSupported s t a ch) (Or.inl rfl)
      have e : hcEdge a (hcRight a) := Or.inl rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcRight] using hcBackDir_after_right t covered ord (R.subset a ha) hb bounds.2)
      obtain ⟨hord,hpred⟩ := hcAdvance_right R t a ha ord pred ch
      obtain ⟨ys, hy, visits⟩ := ih _ _ _
        (by simpa [hcStepSign,hcRight] using hst) hb hord hpred
      refine ⟨ys,by simpa only [hcForwardWalk,ch] using hy,fun z hz => ?_⟩
      rcases visits z hz with old | ⟨m,hm,eq⟩
      · rcases List.mem_cons.mp old with he | prior
        · have first : (hcForwardWalk s 1 t a).2 = hcRight a := by
            rw [hcForwardWalk,ch]
            rfl
          exact Or.inr ⟨1, by omega, first.trans he.symm⟩
        · exact Or.inl prior
      · exact Or.inr ⟨m+1,by omega,by simpa only [hcForwardWalk,ch] using eq⟩
    | down =>
      have hb := R.next a ha _ (hcDownSupported s t a ch) (Or.inr rfl)
      have e : hcEdge a (hcDown a) := Or.inr rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcDown] using hcBackDir_after_down t covered ord (R.subset a ha) hb bounds.1)
      obtain ⟨hord,hpred⟩ := hcAdvance_down R t a ha ord pred ch
      obtain ⟨ys, hy, visits⟩ := ih _ _ _
        (by simpa [hcStepSign,hcDown] using hst) hb hord hpred
      refine ⟨ys,by simpa only [hcForwardWalk,ch] using hy,fun z hz => ?_⟩
      rcases visits z hz with old | ⟨m,hm,eq⟩
      · rcases List.mem_cons.mp old with he | prior
        · have first : (hcForwardWalk s 1 t a).2 = hcDown a := by
            rw [hcForwardWalk,ch]
            rfl
          exact Or.inr ⟨1, by omega, first.trans he.symm⟩
        · exact Or.inl prior
      · exact Or.inr ⟨m+1,by omega,by simpa only [hcForwardWalk,ch] using eq⟩

theorem hcForwardWalk_reciprocal_visits {shape : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion shape.cells active) (p : Cell) (covered : HCSuffixCovered shape.cells active p)
    (t : HCGrid) (hp : p ∈ active) (ord : HCOrderedExcept active (hcNormal t) p)
    (pred : HCPredecessorBound active (hcNormal t) p) (path : List Cell)
    (ok : let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
          hcBackPath shape.cells out.1 p (shape.cells.card + 1) out.2 = some path) :
    ∀ z ∈ path, ∃ m ≤ hcFuel shape.cells, (hcForwardWalk shape.cells m t p).2 = z := by
  let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
  obtain ⟨ys,hy,visits⟩ := hcForwardWalk_history_visits R p covered _ t t p [p]
    (hcSlideHistory_start _ _ _) hp ord pred
  obtain ⟨hend,_,_⟩ := hcWalk_order_except R (hcFuel shape.cells) t p hp ord pred
  have room := hcRank_succ_le_card (μ := shape) (R.subset _ hend)
  have truly := hy.readback out.1 (fun _ _ => rfl) (shape.cells.card+1) (by omega)
  have h : ys = path := Option.some.inj (truly.symm.trans ok)
  subst path
  intro z hz
  rcases visits z hz with root | later
  · exact ⟨0,Nat.zero_le _,(List.mem_singleton.mp root).symm⟩
  · exact later

end TableauFleet

/-! # Replay one complete HC insertion, including the full hook grid -/

namespace TableauFleet

theorem hcInsert_unrecord (s : Finset Cell) (t h : HCGrid) (p : Cell)
    (hp : p ∈ s) (zero : h p = 0) :
    let last := (hcForwardWalk s (hcFuel s) t p).2
    let newHook := (hcInsert s (t,h) p).2
    (fun c : Cell => if c.2 = p.2 then
      hcUnrecord p.1 last.1 (fun r => newHook (r,p.2)) c.1 else newHook c) = h := by
  let last := (hcForwardWalk s (hcFuel s) t p).2
  have row : p.1 ≤ last.1 := (hcWalk_preserves s (hcFuel s) t p hp).2.1
  let oldCol := fun r => h (r,p.2)
  let newCol := hcRecord p.1 last.1 ((last.2 : ℤ)-p.2) oldCol
  have value : (fun r => (hcInsert s (t,h) p).2 (r,p.2)) = newCol := by
    funext r
    change (if p.2 = p.2 then newCol r else h (r,p.2)) = newCol r
    simp
  have recovered : hcUnrecord p.1 last.1 newCol = oldCol :=
    hcUnrecord_record _ _ row _ _ zero
  funext c
  by_cases same : c.2 = p.2
  · change (if c.2 = p.2 then hcUnrecord p.1 last.1
       (fun r => (hcInsert s (t,h) p).2 (r,p.2)) c.1 else (hcInsert s (t,h) p).2 c) = h c
    rw [if_pos same,value,recovered]
    change h (c.1,p.2) = h c
    exact congrArg h (Prod.ext rfl same.symm)
  · rw [if_neg same]
    change (if c.2 = p.2 then _ else h c) = h c
    rw [if_neg same]

/-- Once the chosen path is identified with the genuine forward path, the
entire inverse step recovers the original two grids. This includes every
entry in other columns and all rows outside the recorded segment. -/
theorem hcExtract_after_insert (s : Finset Cell) (t h : HCGrid) (p : Cell)
    (hp : p ∈ s) (zero : h p = 0) (path : List Cell)
    (trace : HCBackTrace p (hcForwardWalk s (hcFuel s) t p).2 path)
    (pick : hcPickPath s (hcInsert s (t,h) p).1 (hcInsert s (t,h) p).2 p = some path)
    (undo : hcUndoPath path (hcInsert s (t,h) p).1 = t) :
    hcExtract s (hcInsert s (t,h) p) p = some (t,h) := by
  have head : path.head? = some (hcForwardWalk s (hcFuel s) t p).2 := by
    obtain ⟨tail,eq⟩ := trace.head
    simp [eq]
  have bindSome {α β : Type} (v : α) (f : α → Option β) : (some v >>= f) = f v := rfl
  simp only [hcExtract, pick, bindSome, head, undo, hcInsert_unrecord s t h p hp zero]
  rfl

end TableauFleet

/-! # The recorded endpoint is the first candidate of the reverse hook-content algorithm -/

namespace TableauFleet

/-- Every competing hook gives a successful path, and the true forward
path precedes it in the actual ordering used by HC*. -/
theorem hcForward_candidate_priority (μ : YoungDiagram) (t h : HCGrid) (p : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p) (path : List Cell)
    (raw : let out := hcForwardWalk μ.cells (hcFuel μ.cells) t p
      hcBackPath μ.cells out.1 p (μ.cells.card+1) out.2 = some path)
    (visits : ∀ z ∈ path, ∃ n, (hcForwardWalk μ.cells n t p).2 = z)
    (c : Cell) (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c) :
    ∃ ys, hcCandidatePath μ.cells (hcInsert μ.cells (t,h) p).1
      (hcInsert μ.cells (t,h) p).2 p c ys ∧
      compare (hcPathKey path) (hcPathKey ys) ≠ .gt := by
  let out := hcForwardWalk μ.cells (hcFuel μ.cells) t p
  let e := out.2
  let u := out.1
  let v := (hcInsert μ.cells (t,h) p).2
  let a := hcHookStart v p c
  have ok : hcBackPath μ.cells u p (μ.cells.card+1) e = some path := raw
  have tr := (hcBackPath_compared _ _ _ _ _ _ ok).trace
  have ar : a.1 = c.1 := rfl
  have ac : p.2 ≤ a.2 := Nat.le_add_right _ _
  obtain ⟨em,er,ec,_⟩ := hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp
  change p.1 ≤ e.1 at er
  change p.2 ≤ e.2 at ec
  rcases lt_trichotomy c.1 e.1 with above | same | below
  · let d : Cell := (c.1+1,p.2)
    let b := hcHookStart h (hcDown p) d
    obtain ⟨xs,older,shift,strict⟩ := hcUpper_oldCandidate μ t h p c hp prev enroll above
    have bm : b ∈ μ.cells := older.2.1
    have old := hcBackPath_compared _ _ _ _ _ _ older.2.2
    have supp := hcBackPath_mem _ _ _ _ _ _ bm older.2.2
    have eq : b = hcDown (hcRight a) := shift
    have br : b.1 = a.1+1 := congrArg Prod.fst eq
    have bc : b.2 = a.2+1 := congrArg Prod.snd eq
    have am : a ∈ μ.cells := μ.up_left_mem
      (show a.1 ≤ b.1 from (Nat.le_succ a.1).trans_eq br.symm)
      (show a.2 ≤ b.2 from (Nat.le_succ a.2).trans_eq bc.symm) bm
    obtain ⟨z,hz,east,row⟩ := hcShifted_east_witness μ t (hcDown p) p b e xs path
      old supp tr visits hp rfl rfl strict (by omega)
    have east' : a.2 < z.2 := by omega
    have row' : z.1 = a.1 := by omega
    obtain ⟨ys,hy⟩ := hcBackPath_below_vertex ok am ac hz east'.le row'.le
    refine ⟨ys,⟨enroll,am,hy⟩,hcPriority_of_sides ok hy ?_ ?_ ?_⟩
    · exact fun _ => ⟨z,hz,east',row'.le⟩
    · intro h; omega
    · intro h; omega
  · have cm : c = (e.1,p.2) := Prod.ext same enroll.2.1
    have hend := hcNew_endpoint_candidate μ t h p hp path raw
    refine ⟨path,by simpa only [cm] using hend,?_⟩
    rw [Std.ReflOrd.compare_self]
    decide
  · obtain ⟨xs,older,shift⟩ := hcLower_oldCandidate μ t h p c hp prev enroll below
    have eq : hcHookStart h (hcDown p) c = a := shift
    have bm : a ∈ μ.cells := eq ▸ older.2.1
    have oldOk : hcBackPath μ.cells t (hcDown p) (μ.cells.card+1) a = some xs := by
      simpa only [← eq] using older.2.2
    have old := hcBackPath_compared _ _ _ _ _ _ oldOk
    have supp := hcBackPath_mem _ _ _ _ _ _ bm oldOk
    have beyond := hcOld_beyond μ t (hcDown p) p a xs old supp hp rfl rfl (hcFuel μ.cells)
    have unchanged : ∀ z, e.1 < z.1 ∨ e.2 < z.2 → u z = t z :=
      fun z hz => hcWalk_unchanged_beyond μ.cells (hcFuel μ.cells) t p z hp hz
    have join : ∀ x ∈ μ.cells, p.2 ≤ x.2 → x.2 ≤ e.2 → e.1 ≤ x.1 →
        ∀ n, hcRank x ≤ n → ∃ ys, hcBackPath μ.cells u p n x = some ys := by
      intro x hx lo hi down n room
      have endpoint : e ∈ path := by
        obtain ⟨rest,eq⟩ := tr.head
        simp [eq]
      have flo := ((hcOwnFloor_mono p path hi).trans (tr.at_ownFloor e endpoint)).trans down
      obtain ⟨ys,hy,_⟩ := hcBackPath_in_barrier (hcBarrier_of_own_path ok) n x hx lo hi flo room
      exact ⟨ys,hy⟩
    have room := hcRank_succ_le_card (μ := μ) bm
    obtain ⟨ys,hy,sep⟩ := hcFollow_lower (oldP := hcDown p) (p := p) (e := e) rfl ec er unchanged join
      (μ.cells.card+1) a xs old bm (by omega) (by intro _; omega) beyond
    refine ⟨ys,⟨enroll,bm,hy⟩,hcPriority_of_sides ok hy ?_ ?_ ?_⟩
    · intro h; omega
    · intro _ z hz row
      by_contra! east
      have := sep z hz east
      omega
    · intro h; omega

/-- One insertion can be replayed immediately and provides the entire
candidate-family invariant needed for the next pivot one row higher. -/
theorem hcInsert_replay_and_candidates {μ : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion μ.cells active) (t h : HCGrid) (p : Cell)
    (hp : p ∈ active) (covered : HCSuffixCovered μ.cells active p)
    (ord : HCOrderedExcept active (hcNormal t) p) (pred : HCPredecessorBound active (hcNormal t) p)
    (zero : h p = 0) (prev : HCOldCandidates μ t h p) :
    let out := hcInsert μ.cells (t,h) p
    hcExtract μ.cells out p = some (t,h) ∧ HCAllCandidates μ.cells out.1 out.2 p := by
  let out := hcInsert μ.cells (t,h) p
  have pm := R.subset p hp
  obtain ⟨path,tr,raw,undo⟩ := hcForwardWalk_reciprocal R p covered t hp ord pred
  have recordedVisits := hcForwardWalk_reciprocal_visits R p covered t hp ord pred path raw
  have priority := hcForward_candidate_priority μ t h p pm prev path raw (fun z hz => by
    obtain ⟨m,_,hm⟩ := recordedVisits z hz
    exact ⟨m,hm⟩)
  have all : HCAllCandidates μ.cells out.1 out.2 p := by
    intro c hc
    obtain ⟨ys,hy,_⟩ := priority c hc
    exact ⟨ys,hy⟩
  have mark := hcNew_endpoint_candidate μ t h p pm path raw
  have pick := hcPickPath_eq_of_minimum mark all (by
    intro c ys hy
    obtain ⟨xs,hx,least⟩ := priority c hy.1
    have eq := Option.some.inj (hx.2.2.symm.trans hy.2.2)
    exact eq ▸ least)
  exact ⟨hcExtract_after_insert μ.cells t h p pm zero path tr pick undo,all⟩

end TableauFleet

/-! # The reverse hook-content scan recovers each forward integer grid -/

namespace TableauFleet

theorem hcInsert_before_hook (s : Finset Cell) (st : HCGrid × HCGrid) (p c : Cell)
    (before : hcBefore c p) : (hcInsert s st p).2 c = st.2 c := by
  rcases st with ⟨t,h⟩
  change (if c.2 = p.2 then _ else h c) = h c
  by_cases eq : c.2 = p.2
  · have early : c.1 < p.1 := by unfold hcBefore at before; omega
    have impossible : ∀ r, ¬(p.1 ≤ c.1 ∧ c.1 ≤ r) := by intro r; omega
    rw [if_pos eq]
    simp only [hcRecord,impossible,if_false]
    exact congrArg h (Prod.ext rfl eq.symm)
  · exact if_neg eq

theorem hcForwardList_earlier_hook (s : Finset Cell) (t : HCGrid) (xs : List Cell) (c : Cell)
    (before : ∀ p ∈ xs, hcBefore c p) :
    (xs.foldr (fun x st => hcInsert s st x) (t,fun _ => 0)).2 c = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldr_cons,hcInsert_before_hook _ _ p c (before p List.mem_cons_self)]
    exact ih (fun a ha => before a (List.mem_cons_of_mem p ha))

private theorem hcSuffix_previous {μ : YoungDiagram} {p : Cell} {tail : List Cell}
    (h : HCSuffixLayout μ (p::tail)) (t hook : HCGrid)
    (prev : ∀ q, tail.head? = some q → HCAllCandidates μ.cells t hook q) :
    HCOldCandidates μ t hook p := by
  have later (c : Cell) (hm : c ∈ μ.cells) (col : c.2 = p.2) (row : p.1 < c.1) :
      c ∈ tail := by
    have full := h.complete p List.mem_cons_self c hm (Or.inr ⟨col.symm,row.le⟩)
    have ne : c ≠ p := by intro eq; rw [eq] at row; omega
    exact (List.mem_cons.mp full).resolve_left ne
  cases tail with
  | nil =>
    left
    intro c hm col
    by_contra! below
    have invalid := later c hm col below
    simp at invalid
  | cons q rest =>
    rcases h.successor with eq | next
    · right
      exact eq ▸ prev q rfl
    · left
      intro c hm col
      by_contra! below
      have lo := h.tail.col_le c (later c hm col below)
      omega

/-- Fold the insertions from right to left in column-major order and retain
the head's complete candidate family together with the exact inverse fold. -/
theorem hcForwardSuffix_replay (μ : YoungDiagram) (initial : HCGrid) (cells : List Cell)
    (layout : HCSuffixLayout μ cells) :
    let st := cells.foldr (fun p old => hcInsert μ.cells old p) (initial,fun _ => 0)
    HCOrdered {c | c ∈ cells} (hcNormal st.1) ∧
    (∀ p, cells.head? = some p → HCAllCandidates μ.cells st.1 st.2 p) ∧
    cells.foldlM (hcExtract μ.cells) st = some (initial,fun _ => 0) := by
  induction cells with
  | nil => simp [HCOrdered]
  | cons p tail ih =>
    let prev := tail.foldr (fun c old => hcInsert μ.cells old c) (initial,fun _ => 0)
    let active : Set Cell := {c | c ∈ p::tail}
    have hp : p ∈ active := List.mem_cons_self
    have R : HCActiveRegion μ.cells active := layout.region
    obtain ⟨sorted,known,back⟩ := ih layout.tail
    have earlier := (List.pairwise_cons.mp layout.sorted).1
    have ord : HCOrderedExcept active (hcNormal prev.1) p := by
      intro a ha b hb edge diff
      have atail : a ∈ tail := (List.mem_cons.mp ha).resolve_left diff
      have btail := layout.tail.region.next a atail b (R.subset b hb) edge
      exact sorted a atail b btail edge
    have pred : HCPredecessorBound active (hcNormal prev.1) p := by
      intro a ha edge
      rcases List.mem_cons.mp ha with rfl|ht
      · exact False.elim (hcEdge_ne edge rfl)
      · exact False.elim ((hcBefore_asymm (earlier a ht)) (hcEdge_before edge))
    have zero : prev.2 p = 0 := hcForwardList_earlier_hook μ.cells initial tail p earlier
    have old := hcSuffix_previous layout prev.1 prev.2 known
    obtain ⟨step,all⟩ := hcInsert_replay_and_candidates R prev.1 prev.2 p hp
      (layout.complete p hp) ord pred zero old
    have ordered := hcWalk_ordered R prev.1 p hp ord pred
    refine ⟨ordered,?_,?_⟩
    · intro q he
      have eq : p = q := Option.some.inj he
      exact eq ▸ all
    · have step' : hcExtract μ.cells (hcInsert μ.cells prev p) p = some prev := step
      change (do
        let st ← hcExtract μ.cells (hcInsert μ.cells prev p) p
        tail.foldlM (hcExtract μ.cells) st) = some (initial,fun _ => 0)
      rw [step']
      exact back

/-- HC* is a left inverse of HC on all integer grids, including padded
content tabloids and the empty shape. -/
theorem hcBackward_forward (μ : YoungDiagram) (t : HCGrid) :
    hcBackward μ.cells (hcForward μ.cells t).1 (hcForward μ.cells t).2 =
      some (t,fun _ => 0) := by
  have back := (hcForwardSuffix_replay μ t _ (hcColumnOrder_layout μ)).2.2
  simpa only [hcBackward,hcForward,List.foldl_reverse] using back

end TableauFleet

namespace TableauFleet

/-- A fine entry stays close to the lift of its distinct coarse label. -/
def InBand (spacing radius rank value : ℤ) : Prop :=
  spacing * rank - radius ≤ value ∧ value ≤ spacing * rank + radius

theorem inBand_add (spacing radius rank value shift step : ℤ)
    (h : InBand spacing radius rank value) (hs : -step ≤ shift ∧ shift ≤ step) :
    InBand spacing (radius + step) rank (value + shift) := by
  unfold InBand at *
  omega

theorem inBand_strict_order {spacing radius a b x y : ℤ}
    (hgap : 2 * radius < spacing) (hD : 0 ≤ radius)
    (ha : InBand spacing radius a x) (hb : InBand spacing radius b y)
    (hab : a < b) : x < y := by
  have hm := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
    (show 0 ≤ spacing by omega)
  rw [mul_add, mul_one] at hm
  unfold InBand at ha hb
  omega

/-- The comparison of distinct entries is unchanged even after independent fine adjustments.
The extra unit permits the tie-breaking offset in the bounded jeu-de-taquin rule. -/
theorem inBand_compare {spacing radius a b x y : ℤ}
    (hgap : 2 * radius + 1 < spacing) (hD : 0 ≤ radius)
    (ha : InBand spacing radius a x) (hb : InBand spacing radius b y)
    (hne : a ≠ b) :
    (x < y ↔ a < b) ∧ (x ≤ y ↔ a < b) ∧ (x + 1 < y ↔ a < b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hm := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega)
      (show 0 ≤ spacing by omega)
    rw [mul_add, mul_one] at hm
    unfold InBand at ha hb
    omega
  · have hm := mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega)
      (show 0 ≤ spacing by omega)
    rw [mul_add, mul_one] at hm
    unfold InBand at ha hb
    omega

/-- Descend an invertible fine map through stable coordinate bands with specified lifts.
Only the finitely many lifted configurations and their round trips need stability. -/
def coarseSlideEquiv {A B X Y : Type*} (e : X ≃ Y)
    (liftA : A → X) (decodeA : X → A) (liftB : B → Y) (decodeB : Y → B)
    (leftLift : ∀ a, decodeA (liftA a) = a) (rightLift : ∀ b, decodeB (liftB b) = b)
    (leftStable : ∀ a, decodeA (e.symm (liftB (decodeB (e (liftA a))))) =
      decodeA (e.symm (e (liftA a))))
    (rightStable : ∀ b, decodeB (e (liftA (decodeA (e.symm (liftB b))))) =
      decodeB (e (e.symm (liftB b)))) : A ≃ B where
  toFun a := decodeB (e (liftA a))
  invFun b := decodeA (e.symm (liftB b))
  left_inv a := by
    change decodeA (e.symm (liftB (decodeB (e (liftA a))))) = a
    rw [leftStable, e.symm_apply_apply, leftLift]
  right_inv b := by
    change decodeB (e (liftA (decodeA (e.symm (liftB b))))) = b
    rw [rightStable, e.apply_symm_apply, rightLift]

end TableauFleet

namespace TableauFleet

/-- Ordinary jeu de taquin compares the distinct coarse entries. -/
def npsForwardChoice (a : ℤ) : Option ℤ → Option ℤ → HCDirection
  | none, none => .stop
  | some b, none => if a < b then .stop else .right
  | none, some c => if a < c then .stop else .down
  | some b, some c =>
      if a < b ∧ a < c then .stop else if b < c then .right else .down

theorem npsForward_both {M D a b c x y z : ℤ}
    (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hc : InBand M D c z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hcForwardChoice x (some y) (some z) = npsForwardChoice a (some b) (some c) := by
  simp only [hcForwardChoice, npsForwardChoice, (inBand_compare hm hd ha hb hab).2.1, (inBand_compare hm hd ha hc hac).1,
    (inBand_compare hm hd hb hc hbc).2.2]

theorem npsForward_horiz {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcForwardChoice x (some y) none = npsForwardChoice a (some b) none := by
  simp only [hcForwardChoice, npsForwardChoice, (inBand_compare hm hd ha hb hab).2.1]

theorem npsForward_vert {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcForwardChoice x none (some y) = npsForwardChoice a none (some b) := by
  simp only [hcForwardChoice, npsForwardChoice, (inBand_compare hm hd ha hb hab).1]

theorem npsBackward_both {M D a b x y : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D)
    (ha : InBand M D a x) (hb : InBand M D b y) (hab : a ≠ b) :
    hcBackwardChoice (some x) (some y) =
      (if b < a then HCDirection.right else HCDirection.down) := by
  have hx : x - 1 > y ↔ b < a := by
    have he := (inBand_compare hm hd hb ha hab.symm).2.2
    omega
  simp only [hcBackwardChoice, hx]

def swapEntries {ι : Type*} [DecidableEq ι] (a b : ι) (entry : ι → ℤ) (c : ι) : ℤ :=
  if c = a then entry b else if c = b then entry a else entry c

theorem hcSlideEdge_bands {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (coarse fine : ι → ℤ) {M D step : ℤ} (hs : -1 ≤ step ∧ step ≤ 1)
    (h : ∀ c, InBand M D (coarse c) (fine c)) (c : ι) :
    InBand M (D + 1) (swapEntries a b coarse c) (hcSlideEdge a b hab step fine c) := by
  by_cases hca : c = a
  · subst c
    simpa [swapEntries, hcSlideEdge, hab] using inBand_add M D (coarse b) (fine b) step 1 (h b) hs
  by_cases hcb : c = b
  · subst c
    simpa [swapEntries, hcSlideEdge, hab.symm] using
      inBand_add M D (coarse a) (fine a) 0 1 (h a) (by omega)
  · simpa [swapEntries, hcSlideEdge, hca, hcb] using
      inBand_add M D (coarse c) (fine c) 0 1 (h c) (by omega)

theorem hcSlideEdge_symm_bands {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (coarse fine : ι → ℤ) {M D step : ℤ} (hs : -1 ≤ step ∧ step ≤ 1)
    (h : ∀ c, InBand M D (coarse c) (fine c)) (c : ι) :
    InBand M (D + 1) (swapEntries a b coarse c) ((hcSlideEdge a b hab step).symm fine c) := by
  by_cases hca : c = a
  · subst c
    simpa [swapEntries, hcSlideEdge, hab] using
      inBand_add M D (coarse b) (fine b) 0 1 (h b) (by omega)
  by_cases hcb : c = b
  · subst c
    simpa [swapEntries, hcSlideEdge, hab.symm, sub_eq_add_neg] using
      inBand_add M D (coarse a) (fine a) (-step) 1 (h a) (by omega)
  · simpa [swapEntries, hcSlideEdge, hca, hcb] using
      inBand_add M D (coarse c) (fine c) 0 1 (h c) (by omega)

end TableauFleet

namespace TableauFleet

theorem inBand_mono {M D E a x : ℤ} (h : InBand M D a x) (hDE : D ≤ E) :
    InBand M E a x := by
  unfold InBand at *
  omega

theorem swapEntries_injective {ι : Type*} [DecidableEq ι] (a b : ι)
    {f : ι → ℤ} (hf : Function.Injective f) :
    Function.Injective (swapEntries a b f) := by
  have eq (i : ι) : swapEntries a b f i = f (Equiv.swap a b i) := by
    by_cases hia : i = a
    · subst i
      simp [swapEntries]
    by_cases hib : i = b
    · subst i
      simp [swapEntries, hia]
    · simp [swapEntries, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  intro i j hij
  rw [eq, eq] at hij
  exact (Equiv.swap a b).injective (hf hij)

theorem hcForwardChoice_coarse (s : Finset Cell) (c : Cell) (rank fine : HCGrid)
    {M D : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D) (inj : Function.Injective rank)
    (h : ∀ i, InBand M D (rank i) (fine i)) :
    hcForwardChoice (fine c) (hcRead s fine (hcRight c)) (hcRead s fine (hcDown c)) =
      npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) := by
  have hrd : hcRight c ≠ hcDown c := by
    intro he
    have hr := congrArg Prod.fst he
    change c.1 = c.1 + 1 at hr
    omega
  by_cases hr : hcRight c ∈ s <;> by_cases hd' : hcDown c ∈ s
  · simpa only [hcRead, if_pos hr, if_pos hd'] using
      npsForward_both hm hd (h c) (h (hcRight c)) (h (hcDown c))
        (inj.ne (hc_ne_right c)) (inj.ne (hc_ne_down c)) (inj.ne hrd)
  · simpa only [hcRead, if_pos hr, if_neg hd'] using
      npsForward_horiz hm hd (h c) (h (hcRight c)) (inj.ne (hc_ne_right c))
  · simpa only [hcRead, if_neg hr, if_pos hd'] using
      npsForward_vert hm hd (h c) (h (hcDown c)) (inj.ne (hc_ne_down c))
  · simp [hcRead, hr, hd', hcForwardChoice, npsForwardChoice]

def npsForwardWalk (s : Finset Cell) : ℕ → HCGrid → Cell → HCGrid × Cell
  | 0, rank, c => (rank, c)
  | fuel+1, rank, c =>
      match npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) with
      | .stop => (rank, c)
      | .right => npsForwardWalk s fuel (swapEntries c (hcRight c) rank) (hcRight c)
      | .down => npsForwardWalk s fuel (swapEntries c (hcDown c) rank) (hcDown c)

/-- The ordinary and hook-content forward paths end at the same cell. Every
integer entry stays within one additional unit of its coarse band per edge. -/
theorem npsForwardWalk_bands (s : Finset Cell) (fuel : ℕ) (c : Cell)
    (rank fine : HCGrid) {M D : ℤ} (hM : 2 * (D + fuel) + 1 < M) (hD : 0 ≤ D)
    (hi : Function.Injective rank) (h : ∀ i, InBand M D (rank i) (fine i)) :
    (hcForwardWalk s fuel fine c).2 = (npsForwardWalk s fuel rank c).2 ∧
    Function.Injective (npsForwardWalk s fuel rank c).1 ∧
    ∀ i, InBand M (D + fuel) ((npsForwardWalk s fuel rank c).1 i)
      ((hcForwardWalk s fuel fine c).1 i) := by
  induction fuel generalizing c rank fine D with
  | zero => simpa [hcForwardWalk, npsForwardWalk] using And.intro (rfl : c = c) (And.intro hi h)
  | succ fuel ih =>
    have cEq := hcForwardChoice_coarse s c rank fine (by omega : 2 * D + 1 < M) hD hi h
    have radius : D + ((fuel + 1 : ℕ) : ℤ) = D + 1 + (fuel : ℤ) := by
      push_cast
      ring
    cases hc : npsForwardChoice (rank c) (hcRead s rank (hcRight c)) (hcRead s rank (hcDown c)) with
    | stop =>
      have fineStop : hcForwardWalk s (fuel+1) fine c = (fine,c) := by
        simp only [hcForwardWalk,cEq,hc]
      have rankStop : npsForwardWalk s (fuel+1) rank c = (rank,c) := by
        simp only [npsForwardWalk,hc]
      rw [fineStop, rankStop]
      exact ⟨rfl, hi, fun i => inBand_mono (h i) (by omega)⟩
    | right =>
      have Q := ih (hcRight c) (swapEntries c (hcRight c) rank)
        (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 fine) (D := D+1) (by omega) (by omega)
        (swapEntries_injective _ _ hi)
        (hcSlideEdge_bands _ _ (hc_ne_right c) rank fine (by omega) h)
      simpa only [hcForwardWalk,npsForwardWalk,cEq,hc,radius] using Q
    | down =>
      have Q := ih (hcDown c) (swapEntries c (hcDown c) rank)
        (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) fine) (D := D+1) (by omega) (by omega)
        (swapEntries_injective _ _ hi)
        (hcSlideEdge_bands _ _ (hc_ne_down c) rank fine (by omega) h)
      simpa only [hcForwardWalk,npsForwardWalk,cEq,hc,radius] using Q

end TableauFleet

namespace TableauFleet

/-- Two integer coordinate systems for the same distinct coarse entries make
the same backward comparison, including at a boundary with a missing cell. -/
theorem backwardChoice_bands_agree
    {ι : Type*} (rank f g : ι → ℤ) (left above : Option ι)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i)) :
    hcBackwardChoice (left.map f) (above.map f) =
      hcBackwardChoice (left.map g) (above.map g) := by
  cases left with
  | none => cases above <;> rfl
  | some l =>
    cases above with
    | none => rfl
    | some a =>
      by_cases hla : l = a
      · subst a
        simp [hcBackwardChoice, show ¬ f l - 1 > f l by omega,
          show ¬ g l - 1 > g l by omega]
      · exact (npsBackward_both hm hd (hf l) (hf a) (inj.ne hla)).trans
          (npsBackward_both hn he (hg l) (hg a) (inj.ne hla)).symm

def backwardPort (s : Finset Cell) (p : Prop) [Decidable p] (c : Cell) : Option Cell :=
  if p ∧ c ∈ s then some c else none

theorem backwardPort_map (s : Finset Cell) (p : Prop) [Decidable p]
    (f : HCGrid) (c : Cell) :
    (backwardPort s p c).map f = if p then hcRead s f c else none := by
  by_cases hp : p <;> by_cases hc : c ∈ s <;> simp [backwardPort, hcRead, hp, hc]

/-- All candidates trace identical backward paths in the two embeddings.
The same assertion also covers paths that fail to reach the pivot. -/
theorem hcBackPath_bands_agree (s : Finset Cell) (pivot : Cell) (rank f g : HCGrid)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i))
    (fuel : ℕ) (c : Cell) :
    hcBackPath s f pivot fuel c = hcBackPath s g pivot fuel c := by
  have choice (i : Cell) := backwardChoice_bands_agree rank f g
    (backwardPort s (pivot.2 < i.2) (i.1, i.2 - 1))
    (backwardPort s (0 < i.1) (i.1 - 1, i.2)) hm hn hd he inj hf hg
  simp only [backwardPort_map] at choice
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih => simp only [hcBackPath, choice c, ih]

/-- The hook offsets determine the candidate list and all paths agree, so the
algorithm selects exactly the same winning candidate in either embedding. -/
theorem hcPickPath_bands_agree (s : Finset Cell) (pivot : Cell) (rank f g hook : HCGrid)
    {M N D E : ℤ} (hm : 2 * D + 1 < M) (hn : 2 * E + 1 < N)
    (hd : 0 ≤ D) (he : 0 ≤ E) (inj : Function.Injective rank)
    (hf : ∀ i, InBand M D (rank i) (f i)) (hg : ∀ i, InBand N E (rank i) (g i)) :
    hcPickPath s f hook pivot = hcPickPath s g hook pivot := by
  have eqpath := fun c => hcBackPath_bands_agree s pivot rank f g hm hn hd he inj hf hg
    (s.card + 1) c
  unfold hcPickPath
  simp_rw [eqpath]

/-- The corresponding inverse motion on unadjusted, pairwise distinct labels. -/
def npsUndoPath : List Cell → HCGrid → HCGrid
  | c :: prev :: rest, rank => npsUndoPath (prev :: rest) (swapEntries prev c rank)
  | _, rank => rank

theorem inverseEdge_bands (prev c : Cell) (rank fine : HCGrid) {M D step : ℤ}
    (hs : -1 ≤ step ∧ step ≤ 1) (h : ∀ i, InBand M D (rank i) (fine i)) (i : Cell) :
    InBand M (D + 1) (swapEntries prev c rank i)
      (if i = prev then fine c else if i = c then fine prev - step else fine i) := by
  by_cases hip : i = prev
  · simp only [swapEntries, if_pos hip]
    exact inBand_mono (h c) (by omega)
  by_cases hic : i = c
  · simp only [swapEntries, if_neg hip, if_pos hic]
    simpa only [sub_eq_add_neg] using inBand_add M D (rank prev) (fine prev)
      (-step) 1 (h prev) (by omega)
  · simp only [swapEntries, if_neg hip, if_neg hic]
    exact inBand_mono (h i) (by omega)

theorem npsUndoPath_bands (M : ℤ) :
    ∀ (path : List Cell) (rank fine : HCGrid) (D : ℤ),
      Function.Injective rank → (∀ i, InBand M D (rank i) (fine i)) →
      Function.Injective (npsUndoPath path rank) ∧
      ∀ i, InBand M (D + path.length) (npsUndoPath path rank i) (hcUndoPath path fine i)
  | [], _, _, _, inj, h => by simpa [npsUndoPath, hcUndoPath] using And.intro inj h
  | [_], _, _, _, inj, h => by
      refine ⟨inj, fun i => inBand_mono (h i) ?_⟩
      simp
  | c :: b :: tail, rank, fine, D, inj, h => by
      let δ : ℤ := if b.1 = c.1 then 1 else -1
      let next : HCGrid := fun i => if i = b then fine c else if i = c then fine b - δ else fine i
      have hs : -1 ≤ δ ∧ δ ≤ 1 := by unfold δ; split <;> decide
      have tailResult := npsUndoPath_bands M (b :: tail) (swapEntries b c rank) next (D + 1)
        (swapEntries_injective b c inj) (inverseEdge_bands b c rank fine hs h)
      have radius : D + ((c :: b :: tail).length : ℤ) = (D+1) + ((b :: tail).length : ℤ) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      rw [radius]
      exact tailResult

end TableauFleet

namespace TableauFleet

/-- Ordinary insertion records the same hook offset when a slide ends at the
same cell, independently of the values stored in the moving tableau. -/
def npsInsert (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    HCGrid × HCGrid :=
  let (t, last) := npsForwardWalk s (hcFuel s) state.1 pivot
  (t, fun c => if c.2 = pivot.2 then
       hcRecord pivot.1 last.1 ((last.2 : ℤ) - pivot.2) (fun i => state.2 (i, pivot.2)) c.1
     else state.2 c)

def npsForward (s : Finset Cell) (rank : HCGrid) : HCGrid × HCGrid :=
  (hcColumnOrder s).reverse.foldl (npsInsert s) (rank, fun _ => 0)

theorem npsInsert_bands (s : Finset Cell) (pivot : Cell)
    (rankState fineState : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℕ)) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rankState.1) (hh : rankState.2 = fineState.2)
    (hb : ∀ i, InBand M D (rankState.1 i) (fineState.1 i)) :
    (npsInsert s rankState pivot).2 = (hcInsert s fineState pivot).2 ∧
    Function.Injective (npsInsert s rankState pivot).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℕ))
      ((npsInsert s rankState pivot).1 i) ((hcInsert s fineState pivot).1 i) := by
  have h := npsForwardWalk_bands s (hcFuel s) pivot rankState.1 fineState.1 hm hd hi hb
  unfold npsInsert hcInsert
  rcases hp : npsForwardWalk s (hcFuel s) rankState.1 pivot with ⟨r, p⟩
  rcases hq : hcForwardWalk s (hcFuel s) fineState.1 pivot with ⟨f, q⟩
  rw [hp, hq] at h
  obtain ⟨he, hinj, hb'⟩ := h
  change q = p at he
  subst q
  exact ⟨by simp only [hh], hinj, hb'⟩

/-- Run an arbitrary list of insertions. The maximal accumulated disturbance
is one per edge and at most the walk fuel per insertion. -/
theorem npsInsert_fold_bands (s : Finset Cell) (pivots : List Cell)
    (rankState fineState : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℤ) * (pivots.length : ℤ)) + 1 < M)
    (hd : 0 ≤ D) (hi : Function.Injective rankState.1) (hh : rankState.2 = fineState.2)
    (hb : ∀ i, InBand M D (rankState.1 i) (fineState.1 i)) :
    (pivots.foldl (npsInsert s) rankState).2 = (pivots.foldl (hcInsert s) fineState).2 ∧
    Function.Injective (pivots.foldl (npsInsert s) rankState).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℤ) * (pivots.length : ℤ))
      ((pivots.foldl (npsInsert s) rankState).1 i) ((pivots.foldl (hcInsert s) fineState).1 i) := by
  induction pivots generalizing rankState fineState D with
  | nil => simpa using And.intro hh (And.intro hi hb)
  | cons p ps ih =>
    have hstep : 2 * (D + (hcFuel s : ℤ)) + 1 < M := by
      have hz : 0 ≤ (hcFuel s : ℤ) * (ps.length : ℤ) := by positivity
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hm
      omega
    obtain ⟨hooks, inj, bands⟩ := npsInsert_bands s p rankState fineState hstep hd hi hh hb
    have step :
        D + (hcFuel s : ℤ) * ((p :: ps).length : ℤ) =
        (D + (hcFuel s : ℤ)) + (hcFuel s : ℤ) * (ps.length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      ring
    rw [step] at hm ⊢
    exact ih (npsInsert s rankState p) (hcInsert s fineState p)
      (D := D + (hcFuel s : ℤ)) hm (by positivity) inj hooks bands

theorem hcColumnOrder_length (s : Finset Cell) : (hcColumnOrder s).length = s.card := by
  have nd : (hcColumnOrder s).Nodup := (hcColumnOrder_pairwise s).imp (by
    intro a b h eq
    subst b
    exact (hcBefore_asymm h) h)
  have elems : (hcColumnOrder s).toFinset = s := by
    ext c
    simpa only [List.mem_toFinset] using (hcColumnOrder_mem (s := s) (c := c))
  rw [← List.toFinset_card_of_nodup nd, elems]

/-- The whole bounded forward algorithm produces exactly the ordinary hook
record and moves every entry by at most the number of cells times the walk fuel. -/
theorem npsForward_bands (s : Finset Cell) (rank fine : HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℤ) * s.card) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i)) :
    (npsForward s rank).2 = (hcForward s fine).2 ∧
    Function.Injective (npsForward s rank).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℤ) * s.card)
      ((npsForward s rank).1 i) ((hcForward s fine).1 i) := by
  have hm' :
      2 * (D + (hcFuel s : ℤ) * ((hcColumnOrder s).reverse.length : ℤ)) + 1 < M := by
    simpa [hcColumnOrder_length] using hm
  simpa [npsForward, hcForward, hcColumnOrder_length] using
    npsInsert_fold_bands s (hcColumnOrder s).reverse (rank, fun _ => 0) (fine, fun _ => 0)
      hm' hd hi rfl hb

end TableauFleet

namespace TableauFleet

def scaledRank (r : HCGrid) : HCGrid := fun i => 3 * r i

theorem scaledRank_bands (r : HCGrid) (i : Cell) :
    InBand 3 0 (r i) (scaledRank r i) := by simp [InBand, scaledRank]

/-- Backwards ordinary jeu de taquin uses the same candidate paths as any
sufficiently separated embedding. A constant spacing three implements the
strict coarse comparisons with the bounded algorithm's integer tie breaker. -/
def npsExtract (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    Option (HCGrid × HCGrid) := do
  let path ← hcPickPath s (scaledRank state.1) state.2 pivot
  let last ← path.head?
  return (npsUndoPath path state.1, fun c => if c.2 = pivot.2 then
      hcUnrecord pivot.1 last.1 (fun i => state.2 (i, pivot.2)) c.1 else state.2 c)

def npsBackward (s : Finset Cell) (rank hook : HCGrid) :=
  (hcColumnOrder s).foldlM (npsExtract s) (rank, hook)

theorem npsExtract_bands (s : Finset Cell) (pivot : Cell)
    (rank fine hook : HCGrid) (out : HCGrid × HCGrid) (bound : ℕ)
    {M D : ℤ} (hm : 2 * D + 1 < M) (hd : 0 ≤ D) (hinj : Function.Injective rank)
    (hb : ∀ i, InBand M D (rank i) (fine i))
    (lengths : ∀ path, hcPickPath s fine hook pivot = some path → path.length ≤ bound)
    (ok : hcExtract s (fine, hook) pivot = some out) :
    ∃ r : HCGrid, npsExtract s (rank, hook) pivot = some (r, out.2) ∧
      Function.Injective r ∧ ∀ i, InBand M (D + bound) (r i) (out.1 i) := by
  have same := hcPickPath_bands_agree s pivot rank (scaledRank rank) fine hook
    (by decide : 2 * (0 : ℤ) + 1 < 3) hm (by decide) hd hinj (scaledRank_bands rank) hb
  cases hpick : hcPickPath s fine hook pivot with
  | none => simp [hcExtract, hpick] at ok
  | some path =>
    cases hhead : path.head? with
    | none => simp [hcExtract, hpick, hhead] at ok
    | some last =>
      obtain ⟨hi, hr⟩ := npsUndoPath_bands M path rank fine D hinj hb
      have hl := lengths path hpick
      have outEq : (hcUndoPath path fine, fun c : Cell => if c.2 = pivot.2 then
          hcUnrecord pivot.1 last.1 (fun i => hook (i, pivot.2)) c.1 else hook c) = out := by
        simpa [hcExtract, hpick, hhead] using ok
      subst out
      exact ⟨npsUndoPath path rank, by simp [npsExtract, same, hpick, hhead], hi,
        fun i => inBand_mono (hr i) (by omega)⟩

/-- The result of the full inverse fine scan can be rounded to the ordinary
inverse scan. Every coarse step uses the genuine hook array and the same
winning candidate. -/
theorem npsExtract_fold_bands (s : Finset Cell) (pivots : List Cell) (bound : ℕ)
    (lengths : ∀ (f h : HCGrid) (c : Cell) path,
      hcPickPath s f h c = some path → path.length ≤ bound)
    (rank fine hook : HCGrid) (out : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (bound : ℤ) * (pivots.length : ℤ)) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i))
    (ok : pivots.foldlM (hcExtract s) (fine, hook) = some out) :
    ∃ r : HCGrid, pivots.foldlM (npsExtract s) (rank, hook) = some (r, out.2) ∧
      Function.Injective r ∧ ∀ i, InBand M (D + (bound : ℤ) * (pivots.length : ℤ)) (r i) (out.1 i) := by
  induction pivots generalizing rank fine hook D with
  | nil =>
    have he : (fine, hook) = out := Option.some.inj ok
    subst out
    exact ⟨rank, rfl, hi, by simpa using hb⟩
  | cons c cs ih =>
    have arith : D + (bound : ℤ) * ((c :: cs).length : ℤ) =
        D + (bound : ℤ) + (bound : ℤ) * (cs.length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      ring
    have hz : 0 ≤ (bound : ℤ) * (cs.length : ℤ) := by positivity
    have hc : 2 * D + 1 < M := by rw [arith] at hm; omega
    cases step : hcExtract s (fine,hook) c with
    | none => simp [List.foldlM, step] at ok
    | some next =>
      obtain ⟨r, hstep, hInjective, hBands⟩ := npsExtract_bands s c rank fine hook next
        bound hc hd hi hb (lengths fine hook c) step
      have tailOk : cs.foldlM (hcExtract s) (next.1,next.2) = some out := by
        simpa [List.foldlM, step] using ok
      obtain ⟨last, hlast, hlastInj, hlastBands⟩ := ih r next.1 next.2
        (D := D + (bound : ℤ)) (arith ▸ hm) (by positivity) hInjective hBands tailOk
      refine ⟨last, ?_, hlastInj, ?_⟩
      · simpa [List.foldlM, hstep] using hlast
      · rw [arith]
        exact hlastBands

end TableauFleet

namespace TableauFleet

theorem hcBackPath_gridPad (s : Finset Cell) (outside t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (c : Cell) :
    hcBackPath s (gridPad s outside t) pivot fuel c = hcBackPath s t pivot fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih => simp only [hcBackPath, hcRead_gridPad, ih]

theorem hcPickPath_gridPad (s : Finset Cell) (outside t hook : HCGrid) (pivot : Cell) :
    hcPickPath s (gridPad s outside t) hook pivot = hcPickPath s t hook pivot := by
  unfold hcPickPath
  simp_rw [hcBackPath_gridPad]

def undoEdge (a b : Cell) (d : ℤ) (f : HCGrid) (x : Cell) :=
  if x = a then f b else if x = b then f a - d else f x

theorem undoEdge_gridPad (s : Finset Cell) (outside t : HCGrid) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (d : ℤ) :
    undoEdge a b d (gridPad s outside t) = gridPad s outside (undoEdge a b d t) := by
  funext i
  by_cases hi : i ∈ s
  · simp [gridPad, undoEdge, hi, ha, hb]
  · have hia : i ≠ a := fun he => hi (he ▸ ha)
    have hib : i ≠ b := fun he => hi (he ▸ hb)
    simp [gridPad, undoEdge, hi, hia, hib]

theorem hcUndoPath_gridPad (s : Finset Cell) (outside : HCGrid) :
    ∀ (path : List Cell) (t : HCGrid), (∀ i ∈ path, i ∈ s) →
      hcUndoPath path (gridPad s outside t) = gridPad s outside (hcUndoPath path t)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: b :: tail, t, hp => by
      let d : ℤ := if b.1 = c.1 then 1 else -1
      change hcUndoPath (b :: tail) (undoEdge b c d (gridPad s outside t)) =
        gridPad s outside (hcUndoPath (b :: tail) (undoEdge b c d t))
      rw [undoEdge_gridPad s outside t b c (hp b (by simp)) (hp c (by simp))]
      exact hcUndoPath_gridPad s outside (b :: tail) _ (fun i hi => hp i (List.mem_cons_of_mem _ hi))

theorem hcExtract_gridPad (s : Finset Cell) (outside : HCGrid) (st : HCGrid × HCGrid)
    (c : Cell) :
    hcExtract s (gridPadState s outside st) c = (hcExtract s st c).map (gridPadState s outside) := by
  rcases st with ⟨t, hook⟩
  cases hp : hcPickPath s t hook c with
  | none => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp]
  | some p =>
    have hs := (hcPickPath_supported s t hook c p hp).1
    cases hhead : p.head? with
    | none => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp, hhead]
    | some a => simp [hcExtract, gridPadState, hcPickPath_gridPad, hp, hhead,
        hcUndoPath_gridPad s outside p t hs]

theorem hcExtract_fold_gridPad (s : Finset Cell) (outside : HCGrid)
    (pivots : List Cell) (st : HCGrid × HCGrid) :
    pivots.foldlM (hcExtract s) (gridPadState s outside st) =
      (pivots.foldlM (hcExtract s) st).map (gridPadState s outside) := by
  induction pivots generalizing st with
  | nil => rfl
  | cons p ps ih =>
    cases hh : hcExtract s st p with
    | none => simp [List.foldlM, hcExtract_gridPad, hh]
    | some u => simpa [List.foldlM, hcExtract_gridPad, hh] using ih u

theorem hcBackward_gridPad (s : Finset Cell) (outside t hook : HCGrid) :
    hcBackward s (gridPad s outside t) hook =
      (hcBackward s t hook).map (gridPadState s outside) :=
  hcExtract_fold_gridPad s outside (hcColumnOrder s) (t,hook)

/-- A successful full fine inverse determines an ordinary inverse with the
same final hook grid, with maximal fine error p(p+2). -/
theorem npsBackward_bands (s : Finset Cell) (rank fine hook : HCGrid) (out : HCGrid × HCGrid)
    {M D : ℤ} (hm : 2 * (D + ((s.card : ℤ) + 2) * s.card) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i))
    (ok : hcBackward s fine hook = some out) :
    ∃ r : HCGrid, npsBackward s rank hook = some (r,out.2) ∧ Function.Injective r ∧
      ∀ i, InBand M (D + ((s.card : ℤ) + 2) * s.card) (r i) (out.1 i) := by
  have hm' : 2 * (D + ((s.card + 2 : ℕ) : ℤ) * ((hcColumnOrder s).length : ℤ)) + 1 < M := by
    simpa [hcColumnOrder_length] using hm
  simpa [npsBackward, hcColumnOrder_length] using
    npsExtract_fold_bands s (hcColumnOrder s) (s.card + 2)
      (fun f h c p hp => (hcPickPath_supported s f h c p hp).2) rank fine hook out hm' hd hi hb ok

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

/-- Positive ranks on the diagram and distinct negative sentinels off it give
an injective total grid for the coarse comparison theorems. -/
def paddedRank (s : Finset Cell) (labels : Labeling s) (c : Cell) : ℤ :=
  if h : c ∈ s then ((labels ⟨c, h⟩).val : ℤ) + 1 else -(Encodable.encode c : ℤ) - 1

theorem paddedRank_injective (s : Finset Cell) (labels : Labeling s) :
    Function.Injective (paddedRank s labels) := by
  intro a b hab
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · simp only [paddedRank, dif_pos ha, dif_pos hb] at hab
    have he : labels ⟨a, ha⟩ = labels ⟨b, hb⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (labels.injective he)
  · simp only [paddedRank, dif_pos ha, dif_neg hb] at hab
    omega
  · simp only [paddedRank, dif_neg ha, dif_pos hb] at hab
    omega
  · simp only [paddedRank, dif_neg ha, dif_neg hb] at hab
    exact Encodable.encode_injective (by omega)

theorem paddedRank_inside (s : Finset Cell) (labels : Labeling s) (c : ↥s) :
    1 ≤ paddedRank s labels c.val ∧ paddedRank s labels c.val ≤ s.card := by
  have hu := (labels c).isLt
  simp only [paddedRank, dif_pos c.property]
  omega

theorem paddedRank_swap (s : Finset Cell) (labels : Labeling s) (a b : ↥s) :
    paddedRank s ((Equiv.swap a b).trans labels) =
      swapEntries a.val b.val (paddedRank s labels) := by
  funext c
  by_cases hc : c ∈ s
  · let C : ↥s := ⟨c, hc⟩
    by_cases hca : C = a
    · have hval := congrArg Subtype.val hca
      change c = a.val at hval
      subst c
      simp [paddedRank, swapEntries, a.property, b.property]
    by_cases hcb : C = b
    · have hval := congrArg Subtype.val hcb
      change c = b.val at hval
      subst c
      have hba : b.val ≠ a.val := fun he => hca (Subtype.ext he)
      simp [paddedRank, swapEntries, a.property, b.property, hba]
    · have hca' : c ≠ a.val := fun he => hca (Subtype.ext he)
      have hcb' : c ≠ b.val := fun he => hcb (Subtype.ext he)
      simp [paddedRank, swapEntries, hc, hca', hcb', Equiv.swap_apply_of_ne_of_ne hca hcb, C]
  · have hca : c ≠ a.val := fun he => hc (he ▸ a.property)
    have hcb : c ≠ b.val := fun he => hc (he ▸ b.property)
    simp [paddedRank, swapEntries, hc, hca, hcb]

/-- A multiple of every positive rank lies inside the signed content interval
as soon as the spacing is larger than every occupied row number. -/
def liftRankContent (s : Finset Cell) (labels : Labeling s) (spacing : ℕ)
    (rows : ∀ c ∈ s, c.1 < spacing) : HCSignedContent (spacing * (s.card + 1)) s :=
  fun c => ⟨(spacing : ℤ) * paddedRank s labels c.val, by
    obtain ⟨hl, hu⟩ := paddedRank_inside s labels c
    have hrow := rows c.val c.property
    have hn : 0 ≤ (spacing : ℤ) := by positivity
    have low := mul_le_mul_of_nonneg_left hl hn
    have high := mul_le_mul_of_nonneg_left hu hn
    simp only [mul_one] at low
    push_cast
    constructor
    · omega
    · rw [mul_add, mul_one]
      omega⟩

/-- A standard filling lifted with positive spacing is an actual bounded
semistandard tableau. Its registered off-diagram value is one. -/
def liftRankTableau (shape : YoungDiagram) (T : StandardTableau shape.cells)
    (spacing : ℕ) (pos : 0 < spacing) : HCTableau shape (spacing * (shape.card + 1)) where
  entry i j := if (i,j) ∈ shape.cells then (spacing : ℤ) * paddedRank shape.cells T.val (i,j) else 1
  positive i j := by
    by_cases h : (i,j) ∈ shape.cells
    · simp only [if_pos h]
      have hl := (paddedRank_inside shape.cells T.val ⟨(i,j),h⟩).1
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ (spacing : ℤ) by positivity)
      simp only [mul_one] at this
      omega
    · simp [h]
  bounded i j h := by
    have hc : (i,j) ∈ shape.cells := h
    simp only [if_pos hc]
    have hu := (paddedRank_inside shape.cells T.val ⟨(i,j),hc⟩).2
    have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ (spacing : ℤ) by positivity)
    change _ ≤ ((spacing * (shape.cells.card + 1) : ℕ) : ℤ)
    calc
      _ ≤ (spacing : ℤ) * (shape.cells.card : ℤ) := hm
      _ ≤ ((spacing * (shape.cells.card + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left spacing (Nat.le_succ shape.cells.card)
  rows {i j₁ j₂} hj h := by
    have hr : (i,j₁) ∈ shape.cells := shape.up_left_mem le_rfl hj.le h
    have hs : (i,j₂) ∈ shape.cells := h
    simp only [if_pos hr, if_pos hs, paddedRank, dif_pos hr, dif_pos hs]
    have hh := T.property.1 ⟨(i,j₁),hr⟩ ⟨(i,j₂),hs⟩ rfl hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (Nat.succ_le_succ (Fin.le_def.mp hh.le))
  cols {i₁ i₂ j} hi h := by
    have hr : (i₁,j) ∈ shape.cells := shape.up_left_mem hi.le le_rfl h
    have hs : (i₂,j) ∈ shape.cells := h
    simp only [if_pos hr, if_pos hs, paddedRank, dif_pos hr, dif_pos hs]
    have hh := T.property.2 ⟨(i₁,j),hr⟩ ⟨(i₂,j),hs⟩ rfl hi
    apply mul_lt_mul_of_pos_left _ (by exact_mod_cast pos)
    exact_mod_cast (Nat.succ_lt_succ (Fin.lt_def.mp hh))
  outside i j h := by
    have hc : (i,j) ∉ shape.cells := h
    simp [hc]

end TableauFleet

namespace TableauFleet

/-- A grid records an actual permutation of precisely the labels on s. -/
def PackedRanks (s : Finset Cell) (rank : HCGrid) : Prop :=
  ∃ L : Labeling s, paddedRank s L = rank

theorem paddedRank_inj (s : Finset Cell) : Function.Injective (paddedRank s) := by
  intro L K he
  apply Equiv.ext
  intro c
  have ranks : ((L c).val : ℤ) + 1 = ((K c).val : ℤ) + 1 := by
    simpa only [paddedRank, dif_pos c.property] using congrFun he c.val
  have same : ((L c).val : ℤ) = ((K c).val : ℤ) := add_right_cancel ranks
  exact Fin.ext (by exact_mod_cast same)

theorem packed_swap {s : Finset Cell} {rank : HCGrid} (hr : PackedRanks s rank)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) :
    PackedRanks s (swapEntries a b rank) := by
  obtain ⟨L, rfl⟩ := hr
  exact ⟨(Equiv.swap (⟨a,ha⟩ : ↥s) ⟨b,hb⟩).trans L,
    paddedRank_swap s L ⟨a,ha⟩ ⟨b,hb⟩⟩

theorem npsForwardWalk_packed (s : Finset Cell) (fuel : ℕ) (r : HCGrid) (p : Cell)
    (hp : p ∈ s) (hr : PackedRanks s r) : PackedRanks s (npsForwardWalk s fuel r p).1 := by
  induction fuel generalizing r p with
  | zero => exact hr
  | succ fuel ih =>
    obtain ⟨L, rfl⟩ := hr
    let ranks := paddedRank s L
    let fine := scaledRank ranks
    have choice := hcForwardChoice_coarse s p ranks fine
      (by decide : 2*(0:ℤ)+1 < 3) (by decide) (paddedRank_injective s L) (scaledRank_bands ranks)
    change PackedRanks s (npsForwardWalk s (fuel+1) ranks p).1
    rw [npsForwardWalk]
    cases h : npsForwardChoice (ranks p) (hcRead s ranks (hcRight p)) (hcRead s ranks (hcDown p)) with
    | stop => exact ⟨L, rfl⟩
    | right =>
      have hn := forwardChoice_right_mem s fine p (choice.trans h)
      exact ih _ _ hn (packed_swap ⟨L,rfl⟩ _ _ hp hn)
    | down =>
      have hn := forwardChoice_down_mem s fine p (choice.trans h)
      exact ih _ _ hn (packed_swap ⟨L,rfl⟩ _ _ hp hn)

theorem npsInsert_packed (s : Finset Cell) (st : HCGrid × HCGrid) (p : Cell)
    (hp : p ∈ s) (hr : PackedRanks s st.1) : PackedRanks s (npsInsert s st p).1 := by
  have h := npsForwardWalk_packed s (hcFuel s) st.1 p hp hr
  unfold npsInsert
  cases walk : npsForwardWalk s (hcFuel s) st.1 p with
  | mk grid endpoint => simpa only [walk] using h

theorem npsInsert_fold_packed (s : Finset Cell) (pivots : List Cell) (st : HCGrid × HCGrid)
    (hm : ∀ p ∈ pivots, p ∈ s) (hr : PackedRanks s st.1) :
    PackedRanks s (pivots.foldl (npsInsert s) st).1 := by
  induction pivots generalizing st with
  | nil => exact hr
  | cons p ps ih =>
    exact ih _ (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      (npsInsert_packed s st p (hm p (by simp)) hr)

theorem npsForward_packed (s : Finset Cell) (r : HCGrid) (hr : PackedRanks s r) :
    PackedRanks s (npsForward s r).1 :=
  npsInsert_fold_packed s (hcColumnOrder s).reverse (r,fun _ => 0)
    (fun _ hp => hcColumnOrder_mem.mp (List.mem_reverse.mp hp)) hr

theorem npsUndoPath_packed (s : Finset Cell) :
    ∀ (p : List Cell) (r : HCGrid), (∀ c ∈ p, c ∈ s) → PackedRanks s r →
      PackedRanks s (npsUndoPath p r)
  | [], _, _, hr => hr
  | [_], _, _, hr => hr
  | c :: b :: tail, r, h, hr =>
    npsUndoPath_packed s (b :: tail) (swapEntries b c r)
      (fun i hi => h i (List.mem_cons_of_mem _ hi))
      (packed_swap hr b c (h b (by simp)) (h c (by simp)))

theorem npsExtract_packed (s : Finset Cell) (st out : HCGrid × HCGrid) (p : Cell)
    (hr : PackedRanks s st.1) (ok : npsExtract s st p = some out) : PackedRanks s out.1 := by
  cases hp : hcPickPath s (scaledRank st.1) st.2 p with
  | none => simp [npsExtract, hp] at ok
  | some path =>
    cases hh : path.head? with
    | none => simp [npsExtract, hp, hh] at ok
    | some last =>
      simp [npsExtract, hp, hh] at ok
      subst out
      exact npsUndoPath_packed s path st.1 (hcPickPath_supported s _ _ _ _ hp).1 hr

theorem npsExtract_fold_packed (s : Finset Cell) (pivots : List Cell) (st out : HCGrid × HCGrid)
    (hr : PackedRanks s st.1) (ok : pivots.foldlM (npsExtract s) st = some out) :
    PackedRanks s out.1 := by
  induction pivots generalizing st with
  | nil =>
    have he : st = out := Option.some.inj ok
    exact he ▸ hr
  | cons p ps ih =>
    cases h : npsExtract s st p with
    | none => simp [List.foldlM, h] at ok
    | some u =>
      exact ih u (npsExtract_packed s st u p hr h) (by simpa [List.foldlM, h] using ok)

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

abbrev forwardCost (s : Finset Cell) : ℤ := (hcFuel s : ℤ) * s.card
abbrev backwardCost (s : Finset Cell) : ℤ := ((s.card : ℤ) + 2) * s.card

/-- Agreement inside the shape suffices to identify the underlying labeling. -/
theorem labeling_eq_of_close {s : Finset Cell} {M D E : ℤ}
    (hm : 0 ≤ M) (gap : D + E < M) (L K : Labeling s) (t : HCGrid)
    (hL : ∀ c ∈ s, InBand M D (paddedRank s L c) (t c))
    (hK : ∀ c ∈ s, InBand M E (paddedRank s K c) (t c)) : L = K := by
  apply Equiv.ext
  intro c
  let a : ℤ := ((L c).val : ℤ) + 1
  let b : ℤ := ((K c).val : ℤ) + 1
  have h₁ : InBand M D a (t c.val) := by
    simpa only [a, paddedRank, dif_pos c.property] using hL c.val c.property
  have h₂ : InBand M E b (t c.val) := by
    simpa only [b, paddedRank, dif_pos c.property] using hK c.val c.property
  have step (r s : ℤ) (hrs : r < s) : M*r + M ≤ M*s := by
    calc
      M*r + M = M * (r+1) := by ring
      _ ≤ M*s := mul_le_mul_of_nonneg_left (by omega) hm
  have same : a = b := by
    rcases lt_trichotomy a b with hab | he | hba
    · have apart := step a b hab
      have top := h₁.2
      have bottom := h₂.1
      omega
    · exact he
    · have apart := step b a hba
      have top := h₂.2
      have bottom := h₁.1
      omega
  have values : ((L c).val : ℤ) = ((K c).val : ℤ) := add_right_cancel same
  exact Fin.ext (by exact_mod_cast values)

theorem gridPad_bands {s : Finset Cell} (rank t : HCGrid) {M D : ℤ} (hd : 0 ≤ D)
    (h : ∀ c ∈ s, InBand M D (rank c) (t c)) (c : Cell) :
    InBand M D (rank c) (gridPad s (fun i => M * rank i) t c) := by
  by_cases hc : c ∈ s
  · simpa only [gridPad, if_pos hc] using h c hc
  · simp only [gridPad, if_neg hc, InBand]
    omega

theorem forward_signed_bands {shape : YoungDiagram} {k : ℕ} (e : HCTraceEquiv shape k)
    (content : HCSignedContent k shape.cells) (L : Labeling shape.cells) {M D : ℤ}
    (hm : 2 * (D + forwardCost shape.cells) + 1 < M) (hd : 0 ≤ D)
    (h : ∀ i ∈ shape.cells, InBand M D (paddedRank shape.cells L i) (hcContentGrid content i)) :
    ∃ K : Labeling shape.cells,
      npsForward shape.cells (paddedRank shape.cells L) =
        (paddedRank shape.cells K, hcHookGrid (e.equiv content).2) ∧
      ∀ i ∈ shape.cells, InBand M (D + forwardCost shape.cells) (paddedRank shape.cells K i)
        (hcTableauGrid (e.equiv content).1 i) := by
  let s := shape.cells
  let r := paddedRank s L
  let pad := fun i => M * r i
  let t := hcContentGrid content
  have fine : hcForward s (gridPad s pad t) =
      gridPadState s pad (hcTableauGrid (e.equiv content).1, hcHookGrid (e.equiv content).2) := by
    rw [hcForward_gridPad, e.forward]
  obtain ⟨hooks, _, bands⟩ := npsForward_bands s r (gridPad s pad t) hm hd
    (paddedRank_injective s L) (gridPad_bands r t hd h)
  rw [fine] at hooks bands
  obtain ⟨K, hK⟩ := npsForward_packed s r ⟨L,rfl⟩
  refine ⟨K, Prod.ext hK.symm hooks, fun i hi => ?_⟩
  change i ∈ s at hi
  change InBand M (D + forwardCost s) (paddedRank s K i) (hcTableauGrid (e.equiv content).1 i)
  simpa only [← hK, gridPadState, gridPad, if_pos hi] using bands i

theorem backward_signed_bands {shape : YoungDiagram} {k : ℕ} (e : HCTraceEquiv shape k)
    (T : HCTableau shape k) (H : HCSignedHook shape.cells) (K : Labeling shape.cells)
    {M D : ℤ} (hm : 2 * (D + backwardCost shape.cells) + 1 < M) (hd : 0 ≤ D)
    (h : ∀ i ∈ shape.cells, InBand M D (paddedRank shape.cells K i) (hcTableauGrid T i)) :
    ∃ L : Labeling shape.cells,
      npsBackward shape.cells (paddedRank shape.cells K) (hcHookGrid H) =
        some (paddedRank shape.cells L, fun _ => 0) ∧
      ∀ i ∈ shape.cells, InBand M (D + backwardCost shape.cells) (paddedRank shape.cells L i)
        (hcContentGrid (e.equiv.symm (T,H)) i) := by
  let s := shape.cells
  let r := paddedRank s K
  let pad := fun i => M * r i
  let content := hcContentGrid (e.equiv.symm (T,H))
  have ok : hcBackward s (gridPad s pad (hcTableauGrid T)) (hcHookGrid H) =
      some (gridPad s pad content, fun _ => 0) := by
    rw [hcBackward_gridPad, e.backward]
    rfl
  obtain ⟨q,hq,_,bands⟩ := npsBackward_bands s r _ _ _ hm hd
    (paddedRank_injective s K) (gridPad_bands r _ hd h) ok
  obtain ⟨L,hL⟩ := npsExtract_fold_packed s (hcColumnOrder s) (r,hcHookGrid H)
    (q,fun _ => 0) ⟨K,rfl⟩ hq
  change paddedRank s L = q at hL
  refine ⟨L, ?_, fun i hi => ?_⟩
  · change npsBackward s r (hcHookGrid H) = some (paddedRank s L, fun _ => 0)
    rw [hL]
    exact hq
  · change i ∈ s at hi
    change InBand M (D + backwardCost s) (paddedRank s L i) (content i)
    rw [hL]
    simpa only [gridPad, if_pos hi] using bands i

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

/-- Strict coarse ranks recover the standard order even from a weak row
inequality in the bounded tableau. -/
theorem standard_order_of_bands {shape : YoungDiagram} {k : ℕ} (t : HCTableau shape k)
    (L : Labeling shape.cells) {M D : ℤ} (gap : 2 * D + 1 < M) (hd : 0 ≤ D)
    (h : ∀ c ∈ shape.cells, InBand M D (paddedRank shape.cells L c) (hcTableauGrid t c)) :
    (∀ a b : ↥shape.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → L a < L b) ∧
    (∀ a b : ↥shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → L a < L b) := by
  constructor
  · rintro ⟨⟨i,j⟩,ha⟩ ⟨⟨i',j'⟩,hb⟩ hr hj
    change i = i' at hr
    subst i'
    have hn : (i,j) ≠ (i,j') := fun he => (ne_of_lt hj) (congrArg Prod.snd he)
    have hc := ((inBand_compare gap hd (h _ ha) (h _ hb)
      ((paddedRank_injective _ L).ne hn)).2.1).1 (t.rows hj hb)
    simp only [paddedRank, dif_pos ha, dif_pos hb] at hc
    apply Fin.lt_def.mpr
    omega
  · rintro ⟨⟨i,j⟩,ha⟩ ⟨⟨i',j'⟩,hb⟩ hc hi
    change j = j' at hc
    subst j'
    have hn : (i,j) ≠ (i',j) := fun he => (ne_of_lt hi) (congrArg Prod.fst he)
    have hh := ((inBand_compare gap hd (h _ ha) (h _ hb)
      ((paddedRank_injective _ L).ne hn)).1).1 (t.cols hi hb)
    simp only [paddedRank, dif_pos ha, dif_pos hb] at hh
    apply Fin.lt_def.mpr
    omega

def StandardSlideRel (shape : YoungDiagram) (L : Labeling shape.cells)
    (out : StandardTableau shape.cells × HCSignedHook shape.cells) : Prop :=
  npsForward shape.cells (paddedRank shape.cells L) =
    (paddedRank shape.cells out.1.val, hcHookGrid out.2) ∧
  npsBackward shape.cells (paddedRank shape.cells out.1.val) (hcHookGrid out.2) =
    some (paddedRank shape.cells L, fun _ => 0)

theorem hcHookGrid_injective (shape : YoungDiagram) :
    Function.Injective (@hcHookGrid shape) := by
  intro A B he
  funext c
  apply Subtype.ext
  simpa only [hcHookGrid, dif_pos c.property] using congrFun he c.val

theorem standardSlide_right_unique {shape : YoungDiagram} {L : Labeling shape.cells}
    {x y : StandardTableau shape.cells × HCSignedHook shape.cells}
    (hx : StandardSlideRel shape L x) (hy : StandardSlideRel shape L y) : x = y := by
  have he := hx.1.symm.trans hy.1
  apply Prod.ext
  · exact Subtype.ext (paddedRank_inj _ (congrArg Prod.fst he))
  · exact hcHookGrid_injective _ (congrArg Prod.snd he)

theorem standardSlide_left_unique {shape : YoungDiagram} {L K : Labeling shape.cells}
    {x : StandardTableau shape.cells × HCSignedHook shape.cells}
    (hL : StandardSlideRel shape L x) (hK : StandardSlideRel shape K x) : L = K := by
  have he := Option.some.inj (hL.2.symm.trans hK.2)
  exact paddedRank_inj _ (congrArg Prod.fst he)

/-- The continuous-looking spacing is an integer. It is required to exceed
twice the total perturbation in one forward-plus-backward round trip. -/
theorem standardSlide_forward_total (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (rows : ∀ c ∈ shape.cells, c.1 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1))) (L : Labeling shape.cells) :
    ∃ z, StandardSlideRel shape L z := by
  let s := shape.cells
  let input := liftRankContent shape.cells L M rows
  let Q := e.equiv input
  have hf : 0 ≤ forwardCost s := by positivity
  have hb : 0 ≤ backwardCost s := by positivity
  have initial (i : Cell) (hi : i ∈ s) :
      InBand M 0 (paddedRank s L i) (hcContentGrid input i) := by
    simp [input, hcContentGrid, liftRankContent, hi, s, InBand] at *
  obtain ⟨K, fwd, bands⟩ := forward_signed_bands e input L
    (M := (M : ℤ)) (D := 0) (by dsimp [s] at hf hb; omega) (by decide) initial
  have mid (i : Cell) (hi : i ∈ s) :
      InBand M (forwardCost s) (paddedRank s K i) (hcTableauGrid Q.1 i) := by
    simpa only [zero_add] using bands i hi
  have ord := standard_order_of_bands Q.1 K (M := (M : ℤ))
    (D := forwardCost s) (by dsimp [s] at hf hb ⊢; omega) hf mid
  obtain ⟨L', back, finish⟩ := backward_signed_bands e Q.1 Q.2 K gap hf mid
  have eQ : e.equiv.symm (Q.1,Q.2) = input := e.equiv.symm_apply_apply input
  have same : L' = L :=
    labeling_eq_of_close (M := (M : ℤ)) (D := forwardCost s + backwardCost s) (E := 0)
      (by positivity) (by dsimp [s] at hf hb ⊢; omega) L' L (hcContentGrid input)
      (fun i hi => by simpa only [eQ] using finish i hi) initial
  subst L'
  exact ⟨(⟨K,ord⟩,Q.2), fwd, back⟩

theorem standardSlide_backward_total (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1)))
    (z : StandardTableau shape.cells × HCSignedHook shape.cells) :
    ∃ L, StandardSlideRel shape L z := by
  let s := shape.cells
  let T := liftRankTableau shape z.1 M pos
  let H := z.2
  let input := e.equiv.symm (T,H)
  have hf : 0 ≤ forwardCost s := by positivity
  have hb : 0 ≤ backwardCost s := by positivity
  have initial (i : Cell) (hi : i ∈ s) :
      InBand M 0 (paddedRank s z.1.val i) (hcTableauGrid T i) := by
    rcases i with ⟨a,b⟩
    have cell : (a,b) ∈ shape.cells := hi
    let value := (M : ℤ) * paddedRank shape.cells z.1.val (a,b)
    change InBand (M : ℤ) 0 (paddedRank shape.cells z.1.val (a,b))
      (if (a,b) ∈ shape.cells then value else 1)
    rw [if_pos cell]
    constructor <;> simp [value]
  obtain ⟨L, back, bands⟩ := backward_signed_bands e T H z.1.val
    (M := (M : ℤ)) (D := 0) (by dsimp [s] at hf hb; omega) (by decide) initial
  have mid (i : Cell) (hi : i ∈ s) :
      InBand M (backwardCost s) (paddedRank s L i) (hcContentGrid input i) := by
    simpa only [zero_add] using bands i hi
  obtain ⟨K, fwd, finish⟩ := forward_signed_bands e input L (M := (M : ℤ))
    (D := backwardCost s) (by dsimp [s] at hf hb ⊢; omega) hb mid
  have eQ : e.equiv input = (T,H) := e.equiv.apply_symm_apply (T,H)
  have same : K = z.1.val :=
    labeling_eq_of_close (M := (M : ℤ)) (D := backwardCost s + forwardCost s) (E := 0)
      (by positivity) (by dsimp [s] at hf hb ⊢; omega) K z.1.val (hcTableauGrid T)
      (fun i hi => by simpa only [eQ] using finish i hi) initial
  subst K
  exact ⟨L, by simpa only [eQ] using fwd, back⟩

/-- Ordinary standard hook sliding follows from the bounded algorithm with
its literal forward and inverse traces. -/
noncomputable def standardSlidesAt (shape : YoungDiagram) (M : ℕ) (pos : 0 < M)
    (rows : ∀ c ∈ shape.cells, c.1 < M)
    (gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ))
    (e : HCTraceEquiv shape (M * (shape.card + 1))) :
    (StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells := by
  choose g hg using standardSlide_forward_total shape M pos rows gap e
  have injective : Function.Injective g := by
    intro a b h
    apply standardSlide_left_unique (hg a)
    rw [h]
    exact hg b
  have surjective : Function.Surjective g := by
    intro z
    obtain ⟨L,hL⟩ := standardSlide_backward_total shape M pos gap e z
    exact ⟨L, standardSlide_right_unique (hg L) hL⟩
  exact ((Equiv.refl _).prodCongr (hookToSigned shape.cells)).trans
    (Equiv.ofBijective g ⟨injective,surjective⟩).symm

end TableauFleet

namespace TableauFleet

private def gatherLeft {A B C H K R G : Type*} :
    ((A × B × C) × (H × K × R × G)) ≃
      (((A × H) × (B × K) × G) × (C × R)) where
  toFun
    | ((a, b, c), (h, k, r, g)) => (((a, h), (b, k), g), (c, r))
  invFun
    | (((a, h), (b, k), g), (c, r)) => ((a, b, c), (h, k, r, g))
  left_inv := by rintro ⟨⟨a, b, c⟩, h, k, r, g⟩; rfl
  right_inv := by rintro ⟨⟨⟨a, h⟩, ⟨b, k⟩, g⟩, c, r⟩; rfl

private def gatherRight {J S U H K R G : Type*} :
    ((J × S × U) × (H × K × R × G)) ≃
      ((K × R) × (J × (S × H) × (U × G))) where
  toFun
    | ((j, s, u), (h, k, r, g)) => ((k, r), j, (s, h), (u, g))
  invFun
    | ((k, r), j, (s, h), (u, g)) => ((j, s, u), (h, k, r, g))
  left_inv := by rintro ⟨⟨j, s, u⟩, h, k, r, g⟩; rfl
  right_inv := by rintro ⟨⟨k, r⟩, j, ⟨s, h⟩, u, g⟩; rfl

/-- Assemble the fixed-shape tableau correspondence with the same finite tag on both sides.
The first two maps are bounded hook-content bijections. The next three decorate standard tableaux
of the rectangle, the original shape, and its skew complement with their respective hook factors. -/
def fixedShapeTagged
    {A B C J S U H K R G CA CB LR LS LU : Type*}
    (hcA : (A × H) ≃ CA) (hcB : (B × K) ≃ CB)
    (rect : (C × R) ≃ LR) (small : (S × H) ≃ LS) (skew : (U × G) ≃ LU)
    (hooks : (CA × CB × G) ≃ (H × R)) (transpose : K ≃ H)
    (cut : LR ≃ (J × LS × LU)) :
    ((A × B × C) × (H × K × R × G)) ≃ ((J × S × U) × (H × K × R × G)) := by
  let leftContent := (hcA.prodCongr (hcB.prodCongr (Equiv.refl G))).trans hooks
  let left := gatherLeft.trans (leftContent.prodCongr rect)
  let rightLabels := ((Equiv.refl J).prodCongr (small.prodCongr skew)).trans cut.symm
  let right := gatherRight.trans ((transpose.prodCongr (Equiv.refl R)).prodCongr rightLabels)
  exact left.trans right.symm

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

/-- Restriction to diagram cells determines a bounded tableau, since all
off-diagram entries are zero in Mathlib's definition. -/
instance finiteBoundedTableau (shape : YoungDiagram) (k : ℕ) :
    Finite (BoundedTableau shape k) := by
  let entries (t : BoundedTableau shape k) (c : ↥shape.cells) : Fin k :=
    ⟨t.val c.val.1 c.val.2, t.property c.val c.property⟩
  refine Finite.of_injective entries ?_
  intro t u h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases inside : (i,j) ∈ shape.cells
  · exact congrArg Fin.val (congrFun h ⟨(i,j), inside⟩)
  · exact (t.val.zeros inside).trans (u.val.zeros inside).symm

instance finiteStandardTableau (cells : Finset Cell) : Finite (StandardTableau cells) := by
  let entries (t : StandardTableau cells) : ↥cells → Fin cells.card := fun c => t.val c
  refine Finite.of_injective entries ?_
  intro t u h
  apply Subtype.ext
  exact Equiv.ext (congrFun h)

/-- A row-index filling witnesses nonemptiness throughout the given alphabet. -/
theorem nonemptyBoundedTableau (shape : YoungDiagram) (k : ℕ)
    (rows : ∀ c ∈ shape.cells, c.1 < k) : Nonempty (BoundedTableau shape k) := by
  refine ⟨SemistandardYoungTableau.highestWeight shape, ?_⟩
  intro c hc
  have hmem : (c.1,c.2) ∈ shape := hc
  simpa only [SemistandardYoungTableau.highestWeight_apply, if_pos hmem] using rows c hc

theorem nonemptyHookTabloid (s : Finset Cell) : Nonempty (HookTabloid s) :=
  ⟨fun c => ⟨0, hookLength_pos s c.val⟩⟩

theorem nonemptyContentTabloid (k : ℕ) (s : Finset Cell)
    (rows : ∀ c ∈ s, c.1 < k) : Nonempty (ContentTabloid k s) := by
  refine ⟨fun c => ⟨0, ?_⟩⟩
  have h := rows c.val c.property
  unfold contentLength
  omega

end TableauFleet

namespace TableauFleet

/-- Split a permutation that carries one predicate onto another into the two
actual restrictions. The inverse joins those restrictions pointwise. -/
noncomputable def alignedPermEquiv {X : Type*} (p q : X → Prop) :
    {e : Equiv.Perm X // ∀ x, p x ↔ q (e x)} ≃
      ({x // p x} ≃ {x // q x}) × ({x // ¬ p x} ≃ {x // ¬ q x}) := by
  classical
  let join (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x}) :=
    Equiv.subtypeCongr f g
  have pos (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x})
      (x : X) (h : p x) : join f g x = (f ⟨x,h⟩).val := by
    simp [join, Equiv.subtypeCongr, h]
  have neg (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x})
      (x : X) (h : ¬ p x) : join f g x = (g ⟨x,h⟩).val := by
    simp [join, Equiv.subtypeCongr, h]
  refine
    { toFun := fun e => (e.val.subtypeEquiv e.property,
        e.val.subtypeEquiv (fun x => not_congr (e.property x)))
      invFun := fun w => ⟨join w.1 w.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases h : p x
    · exact iff_of_true h ((pos w.1 w.2 x h).symm ▸ (w.1 ⟨x,h⟩).property)
    · exact iff_of_false h ((neg w.1 w.2 x h).symm ▸ (w.2 ⟨x,h⟩).property)
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases h : p x
    · exact pos _ _ x h
    · exact neg _ _ x h
  · rintro ⟨f,g⟩
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact pos f g x.val x.property
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact neg f g x.val x.property

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

/-- Row-major numbering is a standard filling of every finite cell set,
including a skew shape and the empty cell set. -/
noncomputable def rowMajorTableau (s : Finset Cell) : StandardTableau s := by
  classical
  let embed : Cell ↪ Lex Cell := toLex.toEmbedding
  let ordered := s.map embed
  let e : ↥s ≃ ↥ordered := {
    toFun x := ⟨embed x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    invFun y := ⟨ofLex y.val, by
      obtain ⟨a,mem,eq⟩ := Finset.mem_map.mp y.property
      rw [← eq]
      exact mem⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let rank := (ordered.orderIsoOfFin (show ordered.card = s.card by simp [ordered])).symm
  refine ⟨e.trans rank.toEquiv, ?_, ?_⟩
  · intro a b hr hc
    change rank (e a) < rank (e b)
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hr, hc⟩)
  · intro a b _ hr
    change rank (e a) < rank (e b)
    apply rank.strictMono
    change toLex a.val < toLex b.val
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)

theorem nonemptyStandardTableau (s : Finset Cell) : Nonempty (StandardTableau s) :=
  ⟨rowMajorTableau s⟩

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

private def includeCells {s R : Finset Cell} (hs : s ⊆ R) :
    ↥s ≃ {x : ↥R // x.val ∈ s} where
  toFun c := ⟨⟨c.val, hs c.property⟩, c.property⟩
  invFun c := ⟨c.val.val, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def excludeCells (R s : Finset Cell) :
    ↥(R \ s) ≃ {x : ↥R // x.val ∉ s} where
  toFun c := ⟨⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩, (Finset.mem_sdiff.mp c.property).2⟩
  invFun c := ⟨c.val.val, Finset.mem_sdiff.mpr ⟨c.val.property, c.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def imageChoice {R s : Finset Cell} (hs : s ⊆ R) (e : Equiv.Perm ↥R) :
    ↥(R.powersetCard s.card) := by
  classical
  let f : ↥s → Cell := fun x => (e ⟨x.val, hs x.property⟩).val
  have fi : Function.Injective f := by
    intro a b h
    have same : (⟨a.val, hs a.property⟩ : ↥R) = ⟨b.val, hs b.property⟩ :=
      e.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun c : ↥R => c.val) same)
  refine ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (e ⟨x.val, hs x.property⟩).property
  · rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_coe]

private theorem imageChoice_mem {R s : Finset Cell} (hs : s ⊆ R)
    (e : Equiv.Perm ↥R) (x : ↥R) :
    (e x).val ∈ (imageChoice hs e).val ↔ x.val ∈ s := by
  classical
  change (e x).val ∈ Finset.univ.image (fun a : ↥s => (e ⟨a.val, hs a.property⟩).val) ↔ _
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have eq : (⟨a.val, hs a.property⟩ : ↥R) = x := e.injective (Subtype.ext ha)
    exact eq ▸ a.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨x.val,h⟩, Finset.mem_univ _, rfl⟩

private theorem imageChoice_eq_iff {R s : Finset Cell} (hs : s ⊆ R)
    (e : Equiv.Perm ↥R) (b : ↥(R.powersetCard s.card)) :
    imageChoice hs e = b ↔ ∀ x : ↥R, x.val ∈ s ↔ (e x).val ∈ b.val := by
  constructor
  · intro h x
    rw [← h]
    exact (imageChoice_mem hs e x).symm
  · intro h
    apply Subtype.ext
    ext c
    by_cases hc : c ∈ R
    · let y : ↥R := ⟨c,hc⟩
      have equivalence := (imageChoice_mem hs e (e.symm y)).trans (h (e.symm y))
      simpa [y] using equivalence
    · exact iff_of_false
        (fun h1 => hc ((Finset.mem_powersetCard.mp (imageChoice hs e).property).1 h1))
        (fun h2 => hc ((Finset.mem_powersetCard.mp b.property).1 h2))

private noncomputable def labelFiber {R s : Finset Cell} (hs : s ⊆ R)
    (b : ↥(R.powersetCard s.card)) :
    {e : Equiv.Perm ↥R // imageChoice hs e = b} ≃ Labeling s × Labeling (R \ s) := by
  classical
  obtain ⟨hb, card⟩ := Finset.mem_powersetCard.mp b.property
  have comp : (R \ b.val).card = (R \ s).card := by
    rw [Finset.card_sdiff_of_subset hb, Finset.card_sdiff_of_subset hs, card]
  let first : {x : ↥R // x.val ∈ b.val} ≃ Fin s.card :=
    (includeCells hb).symm.trans ((rowMajorTableau b.val).val.trans (finCongr card))
  let second : {x : ↥R // x.val ∉ b.val} ≃ Fin (R \ s).card :=
    (excludeCells R b.val).symm.trans ((rowMajorTableau (R \ b.val)).val.trans (finCongr comp))
  exact (Equiv.subtypeEquivRight (fun e => imageChoice_eq_iff hs e b)).trans
    ((alignedPermEquiv (fun x : ↥R => x.val ∈ s) (fun x => x.val ∈ b.val)).trans
      ((Equiv.equivCongr (includeCells hs).symm first).prodCongr
       (Equiv.equivCongr (excludeCells R s).symm second)))

/-- The first component records precisely where the labels assigned to `s`
lie in the fixed row-major enumeration of `R`. The other two components
retain the relative label orders on `s` and its complement. -/
noncomputable def splitLabeling (R s : Finset Cell) (hs : s ⊆ R) :
    Labeling R ≃ ↥(R.powersetCard s.card) × Labeling s × Labeling (R \ s) := by
  let reorder : Labeling R ≃ Equiv.Perm ↥R :=
    Equiv.equivCongr (Equiv.refl ↥R) (rowMajorTableau R).val.symm
  exact reorder.trans ((Equiv.sigmaFiberEquiv (imageChoice hs)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (labelFiber hs)))

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

def rowPosition (μ : YoungDiagram) (m i : ℕ) : ℕ := μ.rowLen i + (m - 1 - i)
def colPosition (μ : YoungDiagram) (m j : ℕ) : ℕ := m + j - μ.colLen j

theorem bounds_of_rectangle {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (∀ i, μ.rowLen i ≤ n) ∧ (∀ j, μ.colLen j ≤ m) := by
  constructor
  · intro i
    by_contra! he
    have h : (i,n) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr he
    have hn := (Finset.mem_product.mp (hs h)).2
    exact (Nat.lt_irrefl n) (Finset.mem_range.mp hn)
  · intro j
    by_contra! he
    have h : (m,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr he
    have hm := (Finset.mem_product.mp (hs h)).1
    exact (Nat.lt_irrefl m) (Finset.mem_range.mp hm)

theorem rowPosition_lt {μ : YoungDiagram} {m n i : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) : rowPosition μ m i < m+n := by
  have h := (bounds_of_rectangle hs).1 i
  unfold rowPosition
  omega

theorem colPosition_lt {μ : YoungDiagram} {m n j : ℕ} (hj : j < n) :
    colPosition μ m j < m+n := by
  unfold colPosition
  omega

theorem rowPosition_anti {μ : YoungDiagram} {m i k : ℕ} (hik : i < k) (hk : k < m) :
    rowPosition μ m k < rowPosition μ m i := by
  have h := μ.rowLen_anti i k hik.le
  unfold rowPosition
  omega

theorem colPosition_mono {μ : YoungDiagram} {m n j k : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hjk : j < k) : colPosition μ m j < colPosition μ m k := by
  have hb := (bounds_of_rectangle hs).2 j
  have h := μ.colLen_anti j k hjk.le
  unfold colPosition
  omega

theorem boundary_cell_lt {μ : YoungDiagram} {m n i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) (hc : (i,j) ∈ μ) : colPosition μ m j < rowPosition μ m i := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hb := (bounds_of_rectangle hs).2 j
  unfold colPosition rowPosition
  omega

theorem boundary_missing_lt {μ : YoungDiagram} {m i j : ℕ} (hi : i < m) (h : (i,j) ∉ μ) :
    rowPosition μ m i < colPosition μ m j := by
  have hr : μ.rowLen i ≤ j := by
    by_contra! hh
    exact h (YoungDiagram.mem_iff_lt_rowLen.mpr hh)
  have hc : μ.colLen j ≤ i := by
    by_contra! hh
    exact h (YoungDiagram.mem_iff_lt_colLen.mpr hh)
  unfold colPosition rowPosition
  omega

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

private theorem memExplicitProduct {α β : Type*} {s : Finset α} {t : Finset β} {a : α} {b : β} :
    (a,b) ∈ s.product t ↔ a ∈ s ∧ b ∈ t := Finset.mem_product

theorem explicitProductCard {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card*t.card := Finset.card_product _ _

theorem rightArmCells (μ : YoungDiagram) (i j : ℕ) :
    (μ.cells.filter fun u => u.1 = i ∧ j < u.2) =
      ({i} : Finset ℕ).product (Finset.Ico (j+1) (μ.rowLen i)) := by
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, memExplicitProduct,
    Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨h, rfl, hj⟩
    exact ⟨rfl, by omega, h⟩
  · rintro ⟨rfl, hj, h⟩
    exact ⟨h, rfl, by omega⟩

theorem belowLegCells (μ : YoungDiagram) (i j : ℕ) :
    (μ.cells.filter fun u => u.2 = j ∧ i < u.1) =
      (Finset.Ico (i+1) (μ.colLen j)).product ({j} : Finset ℕ) := by
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, memExplicitProduct,
    Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨h, rfl, hi⟩
    exact ⟨⟨by omega, h⟩, rfl⟩
  · rintro ⟨⟨hi,h⟩, rfl⟩
    exact ⟨h, rfl, by omega⟩

theorem hookLength_position {μ : YoungDiagram} {m n i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) (hc : (i,j) ∈ μ) :
    hookLength μ.cells (i,j) = rowPosition μ m i - colPosition μ m j := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hb := (bounds_of_rectangle hs).2 j
  simp only [hookLength, rightArmCells, belowLegCells, explicitProductCard, Finset.card_singleton,
    one_mul, mul_one, Nat.card_Ico, rowPosition, colPosition]
  omega

end TableauFleet

namespace TableauFleet

theorem card_transpose_filter (μ : YoungDiagram) (P : Cell → Prop) [DecidablePred P] :
    (μ.transpose.cells.filter (fun c => P c.swap)).card = (μ.cells.filter P).card := by
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨YoungDiagram.mem_transpose.mp hm,hp⟩
  · intro c _ e _ he
    simpa only [Prod.swap_swap] using congrArg Prod.swap he
  · intro c hc
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hc
    have ht : c.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr (by simpa using hm)
    exact ⟨c.swap,Finset.mem_filter.mpr ⟨ht,by simpa using hp⟩,Prod.swap_swap c⟩

/-- Transposition exchanges the right arm and the lower leg of each hook. -/
theorem hookLength_transpose (μ : YoungDiagram) (c : Cell) :
    hookLength μ.transpose.cells c.swap = hookLength μ.cells c := by
  obtain ⟨i,j⟩ := c
  have hr := card_transpose_filter μ (fun x => x.2 = j ∧ i < x.1)
  have hl := card_transpose_filter μ (fun x => x.1 = i ∧ j < x.2)
  change (μ.transpose.cells.filter (fun x => x.1 = j ∧ i < x.2)).card =
    (μ.cells.filter (fun x => x.2 = j ∧ i < x.1)).card at hr
  change (μ.transpose.cells.filter (fun x => x.2 = i ∧ j < x.1)).card =
    (μ.cells.filter (fun x => x.1 = i ∧ j < x.2)).card at hl
  unfold hookLength
  change 1 + (μ.transpose.cells.filter (fun x => x.1 = j ∧ i < x.2)).card +
    (μ.transpose.cells.filter (fun x => x.2 = i ∧ j < x.1)).card =
    1 + (μ.cells.filter (fun x => x.1 = i ∧ j < x.2)).card +
      (μ.cells.filter (fun x => x.2 = j ∧ i < x.1)).card
  omega

/-- Reindex hook entries by the actual transpose of each cell. -/
def transposeHookTabloid (μ : YoungDiagram) :
    HookTabloid μ.transpose.cells ≃ HookTabloid μ.cells where
  toFun h c := Fin.cast (hookLength_transpose μ c.val)
    (h ⟨c.val.swap,YoungDiagram.mem_transpose.mpr (by
      rw [Prod.swap_swap]
      exact (YoungDiagram.mem_cells c.val).mp c.property)⟩)
  invFun h c := Fin.cast (by simpa using (hookLength_transpose μ c.val.swap).symm)
    (h ⟨c.val.swap,YoungDiagram.mem_transpose.mp c.property⟩)
  left_inv h := by
    funext c
    apply Fin.ext
    rfl
  right_inv h := by
    funext c
    apply Fin.ext
    rfl

end TableauFleet

namespace TableauFleet

/-- Enumerate indices of the first component before those of the second. -/
def sumRanks {A B : Type*} {a b : ℕ} (u : A ≃ Fin a) (v : B ≃ Fin b) :
    (A ⊕ B) ≃ Fin (a + b) :=
  (u.sumCongr v).trans finSumFinEquiv

/-- Split the fiber of a disjoint union into the fibers of its two parts. -/
private def sumValueFiber {A B : Type*} (f : A → ℕ) (g : B → ℕ) (k : ℕ) :
    {i : A ⊕ B // Sum.elim f g i = k} ≃ ({a // f a = k} ⊕ {b // g b = k}) where
  toFun
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
  invFun
    | .inl a => ⟨.inl a.val, a.property⟩
    | .inr b => ⟨.inr b.val, b.property⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

theorem sumValueFiber_card {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℕ) (g : B → ℕ) (k : ℕ) :
    Fintype.card {i : A ⊕ B // Sum.elim f g i = k} =
      Fintype.card {a // f a = k} + Fintype.card {b // g b = k} := by
  rw [Fintype.card_congr (sumValueFiber f g k), Fintype.card_sum]

/-- A multiplicity in the multiset of weights counts exactly one cell fiber. -/
theorem cellValueFiber_card {A : Type*} (s : Finset A) (f : A → ℕ) (k : ℕ) :
    Fintype.card {i : ↥s // f i.val = k} = (s.val.map f).count k := by
  classical
  let e : {i : ↥s // f i.val = k} ≃ ↥(s.filter (fun x => k = f x)) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property, i.property.symm⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
        (Finset.mem_filter.mp x.property).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.count_map]
  rfl

/-- Match the j-th index of a given weight to the j-th index of that same
weight in the second enumeration. Then transport the actual entry in its
original finite alphabet. -/
noncomputable def rankedArrayEquiv {A B : Type*} [Fintype A] [Fintype B]
    {a b : ℕ} (u : A ≃ Fin a) (v : B ≃ Fin b) (f : A → ℕ) (g : B → ℕ)
    (h : ∀ k, Fintype.card {x // f x = k} = Fintype.card {y // g y = k}) :
    ((i : A) → Fin (f i)) ≃ ((j : B) → Fin (g j)) := by
  let _ : LinearOrder A := LinearOrder.lift' u u.injective
  let _ : LinearOrder B := LinearOrder.lift' v v.injective
  let matchAt (k : ℕ) : {x // f x = k} ≃ {y // g y = k} :=
    (Fintype.orderIsoFinOfCardEq {x // f x = k} rfl).symm.toEquiv.trans
      (Fintype.orderIsoFinOfCardEq {y // g y = k} (h k).symm).toEquiv
  exact Equiv.piCongr (Equiv.ofFiberEquiv matchAt) fun i =>
    finCongr (Equiv.ofFiberEquiv_map matchAt i).symm

/-- Join two arrays into a single array on their disjoint union. -/
def sumArrays {A B : Type*} (f : A → ℕ) (g : B → ℕ) :
    (((a : A) → Fin (f a)) × ((b : B) → Fin (g b))) ≃
      ((i : A ⊕ B) → Fin (Sum.elim f g i)) where
  toFun p
    | .inl a => p.1 a
    | .inr b => p.2 b
  invFun z := (fun a => z (.inl a), fun b => z (.inr b))
  left_inv _ := rfl
  right_inv z := by funext i; cases i <;> rfl

end TableauFleet

namespace TableauFleet

/-- For two Boolean tests on each position, count both endpoints and the
backward transitions. Each position contributes one, plus an extra unit
precisely on a forward transition. -/
theorem boundarySwitchCount {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (s.filter q).card + (s.filter (fun i => ¬p i)).card +
        (s.filter (fun i => p i ∧ ¬q i)).card =
      s.card + (s.filter (fun i => ¬p i ∧ q i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : p i <;> by_cases hq : q i <;>
      simp [Finset.filter_insert, hi, hp, hq] at * <;> omega

/-- At positive distance d, hooks of a shape and its rotated complement
give the two opposite kinds of boundary transition. -/
theorem boundaryDistanceCount (L d : ℕ) (V : Finset ℕ) :
    ((Finset.range (L-d)).filter (fun i => i+d ∈ V)).card +
      ((Finset.range (L-d)).filter (fun i => i ∉ V)).card +
      ((Finset.range (L-d)).filter (fun i => i ∈ V ∧ i+d ∉ V)).card =
    L-d + ((Finset.range (L-d)).filter (fun i => i ∉ V ∧ i+d ∈ V)).card := by
  simpa only [Finset.card_range] using
    boundarySwitchCount (Finset.range (L-d)) (fun i => i ∈ V) (fun i => i+d ∈ V)

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

def verticalPositions (μ : YoungDiagram) (m : ℕ) : Finset ℕ :=
  (Finset.range m).image (rowPosition μ m)

def horizontalPositions (μ : YoungDiagram) (m n : ℕ) : Finset ℕ :=
  (Finset.range n).image (colPosition μ m)

theorem vertical_card (μ : YoungDiagram) (m : ℕ) : (verticalPositions μ m).card = m := by
  unfold verticalPositions
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk heq
  have hi' := Finset.mem_range.mp hi
  have hk' := Finset.mem_range.mp hk
  rcases lt_trichotomy i k with h | h | h
  · exact ((rowPosition_anti h hk').ne heq.symm).elim
  · exact h
  · exact ((rowPosition_anti h hi').ne heq).elim

theorem horizontal_card {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (horizontalPositions μ m n).card = n := by
  unfold horizontalPositions
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i _ k _ heq
  rcases lt_trichotomy i k with h | h | h
  · exact ((colPosition_mono hs h).ne heq).elim
  · exact h
  · exact ((colPosition_mono hs h).ne heq.symm).elim

theorem positions_disjoint {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    Disjoint (verticalPositions μ m) (horizontalPositions μ m n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  by_cases cell : (i,j) ∈ μ
  · exact (boundary_cell_lt hs hi' cell).ne he
  · exact (boundary_missing_lt hi' cell).ne he.symm

theorem positions_cover {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    verticalPositions μ m ∪ horizontalPositions μ m n = Finset.range (m+n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi,rfl⟩ := Finset.mem_image.mp h
      exact rowPosition_lt hs (Finset.mem_range.mp hi)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact colPosition_lt (Finset.mem_range.mp hj)
  · rw [Finset.card_range, Finset.card_union_of_disjoint (positions_disjoint hs),
      vertical_card, horizontal_card hs]

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

theorem countMappedCells {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ) :
    (s.val.map f).count d = (s.filter fun a => f a = d).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    by_cases h : f x = d
    · simp [Finset.filter_insert, hx, h, ih, eq_comm]
    · simp [Finset.filter_insert, hx, h, Ne.symm h, ih]

theorem horizontal_iff_not_vertical {μ : YoungDiagram} {m n x : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hx : x < m+n) :
    x ∈ horizontalPositions μ m n ↔ x ∉ verticalPositions μ m := by
  constructor
  · intro hh hv
    exact (Finset.disjoint_left.mp (positions_disjoint hs)) hv hh
  · intro hv
    have hh : x ∈ verticalPositions μ m ∪ horizontalPositions μ m n := by
      rw [positions_cover hs]
      exact Finset.mem_range.mpr hx
    exact (Finset.mem_union.mp hh).resolve_left hv

theorem rowPosition_inj {μ : YoungDiagram} {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : rowPosition μ m i = rowPosition μ m j) : i=j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((rowPosition_anti lt hj).ne h.symm).elim
  · exact eq
  · exact ((rowPosition_anti gt hi).ne h).elim

theorem colPosition_inj {μ : YoungDiagram} {m n i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (h : colPosition μ m i = colPosition μ m j) : i=j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((colPosition_mono hs lt).ne h).elim
  · exact eq
  · exact ((colPosition_mono hs gt).ne h.symm).elim

theorem boundary_of_hook {μ : YoungDiagram} {m n d i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hc : (i,j) ∈ μ) (hd : hookLength μ.cells (i,j) = d) :
    rowPosition μ m i = colPosition μ m j + d := by
  have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hc)).1
  have he := hookLength_position hs hi hc
  have hl := boundary_cell_lt hs hi hc
  omega

theorem count_shape_hooks {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hd : 0 < d) :
    (hookMultiset μ.cells).count d =
      ((Finset.range (m+n-d)).filter (fun u =>
        u ∉ verticalPositions μ m ∧ u+d ∈ verticalPositions μ m)).card := by
  rw [hookMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => colPosition μ m c.2)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hm)).1
    have hj : j ∈ Finset.range n := (Finset.mem_product.mp (hs hm)).2
    have he := boundary_of_hook hs hm hh
    have hl := rowPosition_lt hs hi
    have hj' : colPosition μ m j ∈ horizontalPositions μ m n :=
      Finset.mem_image.mpr ⟨j,hj,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by change colPosition μ m j < m+n-d; omega), ?_, ?_⟩
    · exact (horizontal_iff_not_vertical hs (colPosition_lt (Finset.mem_range.mp hj))).1 hj'
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hai,had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbi,hbd⟩ := Finset.mem_filter.mp hb
    have eqcol : j=l := colPosition_inj hs h
    have h₁ := boundary_of_hook hs hai had
    have h₂ := boundary_of_hook hs hbi hbd
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hai)).1
    have hk : k < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hbi)).1
    have eqrow : i=k := rowPosition_inj (μ := μ) hi hk
      (h₁.trans ((congrArg (fun q => colPosition μ m q + d) eqcol).trans h₂.symm))
    exact Prod.ext eqrow eqcol
  · intro u hu
    obtain ⟨hr,hn,hv⟩ := Finset.mem_filter.mp hu
    have hu' := Finset.mem_range.mp hr
    have hhor := (horizontal_iff_not_vertical hs (by omega : u < m+n)).2 hn
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hhor
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hcell : (i,j) ∈ μ := by
      by_contra hno
      have := boundary_missing_lt hi' hno
      omega
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨hcell,?_⟩, hej⟩
    rw [hookLength_position hs hi' hcell,hei,hej]
    omega

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

def rowBefore (a b : Cell) : Prop := a.1 = b.1 ∧ a.2 < b.2
def colBefore (a b : Cell) : Prop := a.2 = b.2 ∧ a.1 < b.1

theorem rotateCell_mem {m n : ℕ} {c : Cell} (hc : c ∈ rectangle m n) :
    rotateCell m n c ∈ rectangle m n := by
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hc
  apply Finset.mem_product.mpr
  rw [Finset.mem_range] at hi hj
  constructor <;> apply Finset.mem_range.mpr <;> dsimp [rotateCell] <;> omega

theorem rotateCell_invol {m n : ℕ} {c : Cell} (hc : c ∈ rectangle m n) :
    rotateCell m n (rotateCell m n c) = c := by
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hc
  rw [Finset.mem_range] at hi hj
  ext <;> dsimp [rotateCell] <;> omega

def rotateCellsEquiv (m n : ℕ) (s : Finset Cell) :
    ↥(rectangle m n \ s) ≃ ↥(rotComplement m n s) where
  toFun a := ⟨rotateCell m n a.val, Finset.mem_image_of_mem _ a.property⟩
  invFun b := ⟨rotateCell m n b.val, by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    rw [← hab, rotateCell_invol (Finset.mem_sdiff.mp ha).1]
    exact ha⟩
  left_inv a := Subtype.ext (rotateCell_invol (Finset.mem_sdiff.mp a.property).1)
  right_inv b := by
    apply Subtype.ext
    apply rotateCell_invol
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    rw [← hab]
    exact rotateCell_mem (Finset.mem_sdiff.mp ha).1

def reverseLabels {a b : ℕ} (h : a = b) : Fin a ≃ Fin b := by
  subst b
  exact ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

theorem reverseLabels_lt {a b : ℕ} (h : a = b) (i j : Fin a) :
    reverseLabels h i < reverseLabels h j ↔ j < i := by
  subst b
  change i.rev < j.rev ↔ j < i
  simp

def rotateFilling (m n : ℕ) (s : Finset Cell) :
    Labeling (rectangle m n \ s) ≃ Labeling (rotComplement m n s) := by
  let e := rotateCellsEquiv m n s
  have h : (rectangle m n \ s).card = (rotComplement m n s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  exact Equiv.equivCongr e (reverseLabels h)

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

theorem rect_mem_iff (m n : ℕ) (c : Cell) :
    c ∈ rectangle m n ↔ c.1 < m ∧ c.2 < n := by
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩

theorem rotComplement_mem_iff (m n : ℕ) (s : Finset Cell) (c : Cell) :
    c ∈ rotComplement m n s ↔ c ∈ rectangle m n ∧ rotateCell m n c ∉ s := by
  constructor
  · intro hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have h := Finset.mem_sdiff.mp ha
    exact ⟨rotateCell_mem h.1, by rw [rotateCell_invol h.1]; exact h.2⟩
  · rintro ⟨hc,hn⟩
    exact Finset.mem_image.mpr ⟨rotateCell m n c,
      Finset.mem_sdiff.mpr ⟨rotateCell_mem hc,hn⟩,rotateCell_invol hc⟩

def complementDiagram (m n : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := rotComplement m n μ.cells
  isLowerSet := by
    intro a b hle hc
    have h := (rotComplement_mem_iff m n μ.cells _).1 hc
    obtain ⟨hi,hj⟩ := (rect_mem_iff m n _).1 h.1
    apply (rotComplement_mem_iff m n μ.cells _).2
    refine ⟨(rect_mem_iff m n _).2 ⟨hle.1.trans_lt hi,hle.2.trans_lt hj⟩, ?_⟩
    intro hc'
    apply h.2
    exact μ.up_left_mem (Nat.sub_le_sub_left hle.1 _) (Nat.sub_le_sub_left hle.2 _) hc'

theorem complement_subset (m n : ℕ) (μ : YoungDiagram) :
    (complementDiagram m n μ).cells ⊆ rectangle m n :=
  fun c hc => ((rotComplement_mem_iff m n μ.cells c).1 hc).1

private theorem length_eq_of_lt {a b : ℕ} (h : ∀ t, t < a ↔ t < b) : a=b := by
  have h₁ := h a
  have h₂ := h b
  omega

theorem complement_rowLen {m n i : ℕ} {μ : YoungDiagram} (hi : i < m) :
    (complementDiagram m n μ).rowLen (m-1-i) = n-μ.rowLen i := by
  apply length_eq_of_lt
  intro t
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (m-1-i,t) ∈ rotComplement m n μ.cells ↔ _
  rw [rotComplement_mem_iff, rect_mem_iff]
  change (m-1-i < m ∧ t < n) ∧ (m-1-(m-1-i),n-1-t) ∉ μ ↔ _
  have he : m-1-(m-1-i) = i := by omega
  rw [he, YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem complement_colLen {m n j : ℕ} {μ : YoungDiagram} (hj : j < n) :
    (complementDiagram m n μ).colLen (n-1-j) = m-μ.colLen j := by
  apply length_eq_of_lt
  intro t
  rw [← YoungDiagram.mem_iff_lt_colLen]
  change (t,n-1-j) ∈ rotComplement m n μ.cells ↔ _
  rw [rotComplement_mem_iff, rect_mem_iff]
  change (t < m ∧ n-1-j < n) ∧ (m-1-t,n-1-(n-1-j)) ∉ μ ↔ _
  have he : n-1-(n-1-j) = j := by omega
  rw [he, YoungDiagram.mem_iff_lt_colLen]
  omega

theorem complement_hook_position {μ : YoungDiagram} {m n i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hi : i < m) (hj : j < n) (hc : (i,j) ∉ μ) :
    hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) =
      colPosition μ m j - rowPosition μ m i := by
  have hrect : (i,j) ∈ rectangle m n := (rect_mem_iff m n _).2 ⟨hi,hj⟩
  have hrot : rotateCell m n (i,j) ∈ (complementDiagram m n μ).cells :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_sdiff.mpr ⟨hrect,hc⟩,rfl⟩
  have hri : m-1-i < m := by omega
  have h := hookLength_position (complement_subset m n μ) hri hrot
  change hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) =
    rowPosition (complementDiagram m n μ) m (m-1-i) -
      colPosition (complementDiagram m n μ) m (n-1-j) at h
  rw [h]
  unfold rowPosition colPosition
  rw [complement_rowLen hi, complement_colLen hj]
  have hw := (bounds_of_rectangle hs).1 i
  have hh := (bounds_of_rectangle hs).2 j
  omega

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

theorem content_count_rows {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count d =
      ((Finset.range m).filter (fun i => m-1-i < d ∧ d ≤ rowPosition μ m i)).card := by
  rw [contentMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => c.1)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hc
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hm)).1
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hm
    change m+j-i=d at hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hi,?_,?_⟩
    · change m-1-i < d
      omega
    · change d ≤ μ.rowLen i + (m-1-i)
      omega
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hma,hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmb,hdb⟩ := Finset.mem_filter.mp hb
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hma)).1
    change i=k at h
    change m+j-i=d at hda
    change m+l-k=d at hdb
    exact Prod.ext h (by omega)
  · intro i hi
    obtain ⟨hm,hlo,hhi⟩ := Finset.mem_filter.mp hi
    have him := Finset.mem_range.mp hm
    unfold rowPosition at hhi
    let j := d+i-m
    have hj : j < μ.rowLen i := by dsimp [j]; omega
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj,?_⟩, rfl⟩
    change m+j-i=d
    dsimp [j]
    omega

theorem threshold_partition {α : Type*} (s : Finset α) (low high : α → ℕ) (d : ℕ)
    (h : ∀ i ∈ s, low i ≤ high i) :
    (s.filter (fun i => low i < d ∧ d ≤ high i)).card +
      (s.filter (fun i => d ≤ low i)).card = (s.filter (fun i => d ≤ high i)).card := by
  classical
  have dis : Disjoint (s.filter (fun i => low i < d ∧ d ≤ high i))
      (s.filter (fun i => d ≤ low i)) := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hb).2) (Finset.mem_filter.mp ha).2.1
  rw [← Finset.card_union_of_disjoint dis]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hi : i ∈ s
  · have h' := h i hi
    simp only [hi,true_and]
    omega
  · simp [hi]

def emptyRowEnds (m d : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => d ≤ m-1-i)).card

theorem content_and_baseline {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count d + emptyRowEnds m d =
      ((Finset.range m).filter (fun i => d ≤ rowPosition μ m i)).card := by
  rw [content_count_rows hs, emptyRowEnds]
  exact threshold_partition _ _ _ _ (by intro i _; unfold rowPosition; omega)

theorem transpose_subset {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    μ.transpose.cells ⊆ rectangle n m := by
  rintro ⟨j,i⟩ hc
  have h : (i,j) ∈ μ := YoungDiagram.mem_transpose.mp hc
  obtain ⟨hi,hj⟩ := (rect_mem_iff m n _).1 (hs h)
  exact (rect_mem_iff n m _).2 ⟨hj,hi⟩

theorem transpose_position_sum {μ : YoungDiagram} {m n j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hj : j < n) :
    rowPosition μ.transpose n j + colPosition μ m j = m+n-1 := by
  have hb := (bounds_of_rectangle hs).2 j
  simp only [rowPosition, colPosition, YoungDiagram.rowLen_transpose]
  omega

theorem count_vertical_ends {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    ((Finset.range m).filter (fun i => d ≤ rowPosition μ m i)).card =
      ((Finset.range (m+n-d)).filter (fun u => u+d ∈ verticalPositions μ m)).card := by
  apply Finset.card_bij (fun i _ => rowPosition μ m i - d)
  · intro i hi
    obtain ⟨hir,hd⟩ := Finset.mem_filter.mp hi
    have hl := rowPosition_lt hs (Finset.mem_range.mp hir)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨i,hir,by omega⟩⟩
  · intro i hi k hk h
    obtain ⟨hri,hdi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hrk,hdk⟩ := Finset.mem_filter.mp hk
    apply rowPosition_inj (μ := μ) (Finset.mem_range.mp hri) (Finset.mem_range.mp hrk)
    omega
  · intro u hu
    obtain ⟨_,hv⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,?_⟩ <;> omega

theorem count_horizontal_ends {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    ((Finset.range n).filter (fun j => d ≤ rowPosition μ.transpose n j)).card =
      ((Finset.range (m+n-d)).filter (fun u => u ∉ verticalPositions μ m)).card := by
  apply Finset.card_bij (fun j _ => colPosition μ m j)
  · intro j hj
    obtain ⟨hjr,hd⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hjr
    have he := transpose_position_sum hs hj'
    have hl : colPosition μ m j < m+n := colPosition_lt hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (horizontal_iff_not_vertical hs hl).1 (Finset.mem_image.mpr ⟨j,hjr,rfl⟩)⟩
  · intro i _ k _ h
    exact colPosition_inj hs h
  · intro u hu
    obtain ⟨hur,hn⟩ := Finset.mem_filter.mp hu
    have hl := Finset.mem_range.mp hur
    have hh := (horizontal_iff_not_vertical hs (by omega : u < m+n)).2 hn
    obtain ⟨j,hjr,he⟩ := Finset.mem_image.mp hh
    have he' := transpose_position_sum hs (Finset.mem_range.mp hjr)
    refine ⟨j,Finset.mem_filter.mpr ⟨hjr,by omega⟩,he⟩

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

theorem count_rotated_hooks {m n d : ℕ} (s : Finset Cell) :
    (hookMultiset (rotComplement m n s)).count d =
      (((rectangle m n) \ s).filter (fun c =>
        hookLength (rotComplement m n s) (rotateCell m n c) = d)).card := by
  rw [hookMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => rotateCell m n c)
  · intro c hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := (rotComplement_mem_iff m n s c).1 hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨rotateCell_mem hr,hn⟩,?_⟩
    rwa [rotateCell_invol hr]
  · intro c hc e he h
    have h₁ := ((rotComplement_mem_iff m n s c).1 (Finset.mem_filter.mp hc).1).1
    have h₂ := ((rotComplement_mem_iff m n s e).1 (Finset.mem_filter.mp he).1).1
    simpa only [rotateCell_invol h₁,rotateCell_invol h₂] using congrArg (rotateCell m n) h
  · intro c hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hm
    have hi : rotateCell m n c ∈ rotComplement m n s := Finset.mem_image.mpr ⟨c,hm,rfl⟩
    exact ⟨rotateCell m n c,Finset.mem_filter.mpr ⟨hi,hh⟩,rotateCell_invol hr⟩

theorem boundary_of_complement_hook {μ : YoungDiagram} {m n d i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hr : (i,j) ∈ rectangle m n)
    (hc : (i,j) ∉ μ) (hd : hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) = d) :
    colPosition μ m j = rowPosition μ m i + d := by
  have ⟨hi,hj⟩ : i < m ∧ j < n := (rect_mem_iff m n _).1 hr
  have diff : colPosition μ m j - rowPosition μ m i = d :=
    (complement_hook_position (i := i) (j := j) hs hi hj hc).symm.trans hd
  have ordered : rowPosition μ m i < colPosition μ m j :=
    boundary_missing_lt (i := i) (j := j) hi hc
  omega

theorem count_complement_hooks {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hd : 0 < d) :
    (hookMultiset (rotComplement m n μ.cells)).count d =
      ((Finset.range (m+n-d)).filter (fun u =>
        u ∈ verticalPositions μ m ∧ u+d ∉ verticalPositions μ m)).card := by
  rw [count_rotated_hooks]
  apply Finset.card_bij (fun c _ => rowPosition μ m c.1)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hi,hj⟩ : i < m ∧ j < n := (rect_mem_iff m n _).1 hr
    have he := boundary_of_complement_hook hs hr hn hh
    have hl : colPosition μ m j < m+n := colPosition_lt hj
    have hh' : colPosition μ m j ∈ horizontalPositions μ m n :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change rowPosition μ m i < m+n-d; omega),
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
    rw [← he]
    exact (horizontal_iff_not_vertical hs hl).1 hh'
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hma,hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmb,hdb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hra,hna⟩ := Finset.mem_sdiff.mp hma
    obtain ⟨hrb,hnb⟩ := Finset.mem_sdiff.mp hmb
    have hi : i < m := ((rect_mem_iff m n _).1 hra).1
    have hk : k < m := ((rect_mem_iff m n _).1 hrb).1
    change rowPosition μ m i = rowPosition μ m k at h
    have eqrow : i=k := rowPosition_inj (μ := μ) hi hk h
    have h₁ := boundary_of_complement_hook hs hra hna hda
    have h₂ := boundary_of_complement_hook hs hrb hnb hdb
    have eqcol : j=l := colPosition_inj hs (h₁.trans ((congrArg (· + d) h).trans h₂.symm))
    exact Prod.ext eqrow eqcol
  · intro u hu
    obtain ⟨hr,hv,hn⟩ := Finset.mem_filter.mp hu
    have hu' := Finset.mem_range.mp hr
    have hh := (horizontal_iff_not_vertical hs (by omega : u+d < m+n)).2 hn
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hh
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hno : (i,j) ∉ μ := by
      intro hc
      have := boundary_cell_lt hs hi' hc
      omega
    have hrect := (rect_mem_iff m n (i,j)).2 ⟨hi',hj'⟩
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrect,hno⟩,?_⟩,hei⟩
    rw [complement_hook_position hs hi' hj' hno,hei,hej]
    omega

end TableauFleet

namespace TableauFleet
open OMA.S_mo_270482

private theorem positive_distance_balance {μ : YoungDiagram} {m n d : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hd : 0 < d) :
    (contentMultiset m μ.cells).count d + (contentMultiset n μ.transpose.cells).count d +
      (hookMultiset (rotComplement m n μ.cells)).count d + emptyRowEnds m d + emptyRowEnds n d =
      (m+n-d) + (hookMultiset μ.cells).count d := by
  have h₁ := (content_and_baseline (d := d) hs).trans (count_vertical_ends hs)
  have h₂ := (content_and_baseline (d := d) (transpose_subset hs)).trans (count_horizontal_ends hs)
  have h₃ := count_complement_hooks hs hd
  have h₄ := count_shape_hooks hs hd
  have h := boundaryDistanceCount (m+n) d (verticalPositions μ m)
  omega

private abbrev noCells : YoungDiagram := ⊥

private theorem noCells_transpose : noCells.transpose.cells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have h := YoungDiagram.mem_transpose.mp hc
  exact Finset.notMem_empty _ h

private theorem rotComplement_empty (m n : ℕ) :
    rotComplement m n ∅ = rectangle m n := by
  ext c
  rw [rotComplement_mem_iff]
  simp

private theorem hook_count_zero (s : Finset Cell) : (hookMultiset s).count 0 = 0 := by
  rw [hookMultiset,countMappedCells]
  have h : s.filter (fun c => hookLength s c = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact (hookLength_pos s c).ne' (Finset.mem_filter.mp hc).2
  simp [h]

private theorem content_count_zero {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count 0 = 0 := by
  rw [content_count_rows hs]
  simp

/-- For a Young diagram inside a rectangle, match the hook lengths of the
diagram and the rectangle to the two content multisets and the hook lengths
of the rotated complement. The equality preserves all multiplicities. -/
theorem rectangleHookIdentity {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    hookMultiset μ.cells + hookMultiset (rectangle m n) =
      (contentMultiset m μ.cells + contentMultiset n μ.transpose.cells) +
        hookMultiset (rotComplement m n μ.cells) := by
  apply Multiset.ext.mpr
  intro d
  simp only [Multiset.count_add]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hook_count_zero, hook_count_zero, content_count_zero hs,
      content_count_zero (transpose_subset hs), hook_count_zero]
  · have h₁ := positive_distance_balance hs hd
    have hs₀ : noCells.cells ⊆ rectangle m n := Finset.empty_subset _
    have h₂ := positive_distance_balance hs₀ hd
    have h₀ : noCells.cells = ∅ := rfl
    have hrect : (hookMultiset (rectangle m n)).count d + emptyRowEnds m d + emptyRowEnds n d =
        m+n-d := by
      simpa [h₀, noCells_transpose, rotComplement_empty, contentMultiset, hookMultiset] using h₂
    omega

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

/-- Relabel the three hook/content arrays by matching positions of equal
length, in component order and then row-major order within each length. -/
noncomputable def rectangleHookArrays {shape : YoungDiagram} {m n : ℕ}
    (hs : shape.cells ⊆ rectangle m n) :
    (ContentTabloid m shape.cells × ContentTabloid n shape.transpose.cells ×
      HookTabloid (rotComplement m n shape.cells)) ≃
    (HookTabloid shape.cells × HookTabloid (rectangle m n)) := by
  let s := shape.cells
  let t := shape.transpose.cells
  let r := rectangle m n
  let c := rotComplement m n shape.cells
  let a (i : ↥s) := contentLength m i.val
  let b (i : ↥t) := contentLength n i.val
  let d (i : ↥c) := hookLength c i.val
  let e (i : ↥s) := hookLength s i.val
  let f (i : ↥r) := hookLength r i.val
  let u := sumRanks (rowMajorTableau s).val
    (sumRanks (rowMajorTableau t).val (rowMajorTableau c).val)
  let v := sumRanks (rowMajorTableau s).val (rowMajorTableau r).val
  let src := Sum.elim a (Sum.elim b d)
  let dst := Sum.elim e f
  have counts (k : ℕ) :
      Fintype.card {i // src i = k} = Fintype.card {j // dst j = k} := by
    dsimp only [src, dst]
    rw [sumValueFiber_card, sumValueFiber_card, sumValueFiber_card]
    change Fintype.card {i : ↥s // contentLength m i.val = k} +
        (Fintype.card {i : ↥t // contentLength n i.val = k} +
         Fintype.card {i : ↥c // hookLength c i.val = k}) =
      Fintype.card {i : ↥s // hookLength s i.val = k} +
      Fintype.card {i : ↥r // hookLength r i.val = k}
    simp only [cellValueFiber_card]
    have q := congrArg (Multiset.count k) (rectangleHookIdentity hs).symm
    simpa only [hookMultiset, contentMultiset, Multiset.count_add, Nat.add_assoc,
      s, t, r, c] using q
  let joinLeft := ((Equiv.refl (ContentTabloid m s)).prodCongr (sumArrays b d)).trans
    (sumArrays a (Sum.elim b d))
  exact joinLeft.trans ((rankedArrayEquiv u v src dst counts).trans (sumArrays e f).symm)

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

def forwardInCell (a b : Cell) := rowBefore a b ∨ colBefore a b

theorem rotateCell_forward_iff {m n : ℕ} {a b : Cell}
    (ha : a ∈ rectangle m n) (hb : b ∈ rectangle m n) :
    forwardInCell (rotateCell m n a) (rotateCell m n b) ↔ forwardInCell b a := by
  obtain ⟨hai, haj⟩ := Finset.mem_product.mp ha
  obtain ⟨hbi, hbj⟩ := Finset.mem_product.mp hb
  rw [Finset.mem_range] at hai haj hbi hbj
  unfold forwardInCell rowBefore colBefore rotateCell
  dsimp
  omega

def orderedLabels {s : Finset Cell} (L : Labeling s) : Prop :=
  ∀ a b : ↥s, forwardInCell a.val b.val → L a < L b

theorem orderedLabels_iff {s : Finset Cell} (L : Labeling s) :
    orderedLabels L ↔
    (∀ a b : ↥s, a.val.1 = b.val.1 → a.val.2 < b.val.2 → L a < L b) ∧
    (∀ a b : ↥s, a.val.2 = b.val.2 → a.val.1 < b.val.1 → L a < L b) := by
  constructor
  · intro h
    exact ⟨fun a b hab hlt => h a b (Or.inl ⟨hab, hlt⟩),
      fun a b hab hlt => h a b (Or.inr ⟨hab, hlt⟩)⟩
  · rintro ⟨hr, hc⟩ a b (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hr a b h h'
    · exact hc a b h h'

theorem rotateFilling_ordered_iff (m n : ℕ) (s : Finset Cell)
    (L : Labeling (rectangle m n \ s)) :
    orderedLabels (rotateFilling m n s L) ↔ orderedLabels L := by
  let e := rotateCellsEquiv m n s
  have hc : (rectangle m n \ s).card = (rotComplement m n s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have edges (a b : ↥(rectangle m n \ s)) :
      forwardInCell (e a).val (e b).val ↔ forwardInCell b.val a.val :=
    rotateCell_forward_iff (Finset.mem_sdiff.mp a.property).1 (Finset.mem_sdiff.mp b.property).1
  have value (a : ↥(rectangle m n \ s)) :
      rotateFilling m n s L (e a) = reverseLabels hc (L a) := by
    change reverseLabels hc (L (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  constructor
  · intro ord a b hab
    have h := ord (e b) (e a) ((edges b a).2 hab)
    rw [value, value] at h
    exact (reverseLabels_lt hc _ _).1 h
  · intro ord a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [value, value]
    exact (reverseLabels_lt hc _ _).2 (ord b a ((edges a b).1 hab))

/-- Rotate a skew standard tableau in the rectangular complement and reverse its labels. -/
def rotateStandardEquiv (m n : ℕ) (s : Finset Cell) :
    StandardTableau (rectangle m n \ s) ≃ StandardTableau (rotComplement m n s) := by
  let e := rotateFilling m n s
  refine ⟨fun t => ⟨e t.val, (orderedLabels_iff _).mp
    ((rotateFilling_ordered_iff m n s t.val).2 ((orderedLabels_iff _).mpr t.property))⟩,
    fun t => ⟨e.symm t.val, ?_⟩, ?_, ?_⟩
  · apply (orderedLabels_iff _).mp
    apply (rotateFilling_ordered_iff m n s _).1
    change orderedLabels (e (e.symm t.val))
    rw [e.apply_symm_apply]
    exact (orderedLabels_iff _).mpr t.property
  · intro t
    exact Subtype.ext (e.symm_apply_apply t.val)
  · intro t
    exact Subtype.ext (e.apply_symm_apply t.val)

end TableauFleet

namespace TableauFleet

private theorem tagRectCard {α T : Type*} [Fintype T] (a : Finset α) :
    (a.product (Finset.univ : Finset T)).card = a.card * Fintype.card T :=
  (Finset.card_product a (Finset.univ : Finset T)).trans (by rw [Finset.card_univ])

/-- Cancel a finite tag from a bijection while keeping each chosen output on an
edge traversed by the original bijection. -/
theorem cancelTag {X Y T : Type*} [Finite X] [Finite Y] [Finite T] [Nonempty T]
    (e : X × T ≃ Y × T) : ∃ σ : X ≃ Y, ∀ x, ∃ t : T, (e (x,t)).1 = σ x := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype T := Fintype.ofFinite T
  let neighbors : X → Finset Y := fun x =>
    Finset.univ.image (fun t : T => (e (x,t)).1)
  have positive : 0 < Fintype.card T := Fintype.card_pos
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion neighbors).card := by
    intro s
    have contained : (s.product (Finset.univ : Finset T)).map e.toEmbedding ⊆
        (s.biUnion neighbors).product (Finset.univ : Finset T) := by
      intro z hz
      obtain ⟨⟨x,t⟩, hxt, rfl⟩ := Finset.mem_map.mp hz
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨x, (Finset.mem_product.mp hxt).1, ?_⟩, Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have counted : s.card * Fintype.card T ≤ (s.biUnion neighbors).card * Fintype.card T := by
      have h := Finset.card_le_card contained
      rw [Finset.card_map, tagRectCard (T := T) s, tagRectCard (T := T) (s.biUnion neighbors)] at h
      exact h
    by_contra h
    exact (Nat.not_lt_of_le counted) (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) positive)
  obtain ⟨f, hf, edges⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  have same : Fintype.card X * Fintype.card T = Fintype.card Y * Fintype.card T := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have onto : Function.Surjective f := by
    by_contra h
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right
      (Fintype.card_lt_of_injective_not_surjective f hf h) positive)) same
  refine ⟨Equiv.ofBijective f ⟨hf, onto⟩, ?_⟩
  intro x
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (edges x)
  exact ⟨t, ht⟩

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

def rectangleYoung (m n : ℕ) : YoungDiagram where
  cells := rectangle m n
  isLowerSet := by
    intro a b hba ha
    obtain ⟨hi, hj⟩ := (rect_mem_iff m n a).1 ha
    exact (rect_mem_iff m n b).2 ⟨hba.1.trans_lt hi, hba.2.trans_lt hj⟩

/-- Compose the signed and ordinary slide correspondences into the literal
fixed-partition bijection. The cancellation matching only uses pairs actually
related by the tagged map. -/
theorem fixedShape_of_slides
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k))
    (standardSlides : ∀ shape : YoungDiagram,
      Nonempty ((StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells)) :
    type_of% @OMA.S_mo_270482.main := by
  intro m n _ _ shape hs
  let s := shape.cells
  let t := shape.transpose.cells
  let R := rectangle m n
  let μ := rotComplement m n s
  have rows : ∀ c ∈ shape.cells, c.1 < m := fun c hc => ((rect_mem_iff m n c).1 (hs hc)).1
  have cols : ∀ c ∈ shape.transpose.cells, c.1 < n := by
    intro c hc
    have ht : c ∈ shape.transpose := hc
    have hcell : c.swap ∈ shape.cells := YoungDiagram.mem_transpose.mp ht
    exact ((rect_mem_iff m n c.swap).1 (hs hcell)).2
  obtain ⟨hc₁⟩ := boundedSlides shape m rows
  obtain ⟨hc₂⟩ := boundedSlides shape.transpose n cols
  obtain ⟨regular⟩ := standardSlides shape
  obtain ⟨rectangleSlide⟩ := standardSlides (rectangleYoung m n)
  obtain ⟨complementSlide⟩ := standardSlides (complementDiagram m n shape)
  let skew : (StandardTableau (R \ s) × HookTabloid μ) ≃ Labeling (R \ s) :=
    ((rotateStandardEquiv m n s).prodCongr (Equiv.refl (HookTabloid μ))).trans
      (complementSlide.trans (rotateFilling m n s).symm)
  let e := fixedShapeTagged (hcCoordinates rows hc₁.equiv) (hcCoordinates cols hc₂.equiv)
    rectangleSlide regular skew (rectangleHookArrays hs) (transposeHookTabloid shape)
    (splitLabeling R s hs)
  let tag := HookTabloid s × HookTabloid t × HookTabloid (rectangleYoung m n).cells × HookTabloid μ
  have occupied : Nonempty tag :=
    ⟨(Classical.choice (nonemptyHookTabloid s), Classical.choice (nonemptyHookTabloid t),
      Classical.choice (nonemptyHookTabloid (rectangleYoung m n).cells),
      Classical.choice (nonemptyHookTabloid μ))⟩
  obtain ⟨bijection, _⟩ := @cancelTag _ _ tag _ _ _ occupied e
  exact ⟨bijection⟩

end TableauFleet

namespace TableauFleet

open OMA.S_mo_270482

theorem standardSlides_of_bounded
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k))
    (shape : YoungDiagram) :
    Nonempty ((StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells) := by
  let s := shape.cells
  let F := hcFuel s * s.card
  let B := (s.card + 2) * s.card
  let top := s.sup Prod.fst
  let M := 2 * (F + B) + top + 2
  have pos : 0 < M := by dsimp [M]; omega
  have rows (i : Cell) (hi : i ∈ s) : i.1 < M := by
    have h : i.1 ≤ top := Finset.le_sup (f := Prod.fst) hi
    dsimp [M]
    omega
  have bound : M ≤ M * (shape.card + 1) := by
    calc M = M * 1 := by simp
         _ ≤ M * (shape.card + 1) := Nat.mul_le_mul_left M (by omega)
  have liftRows (i : Cell) (hi : i ∈ shape.cells) := (rows i hi).trans_le bound
  obtain ⟨e⟩ := boundedSlides shape (M * (shape.card + 1)) liftRows
  have gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ) := by
    change 2 * (forwardCost s + backwardCost s) + 1 < ((2 * (F+B) + top + 2 : ℕ) : ℤ)
    dsimp only [F, B, forwardCost, backwardCost]
    push_cast
    omega
  exact ⟨standardSlidesAt shape M pos rows gap e⟩

/-- A single constructive signed hook-content correspondence with the
published two algorithm traces implies the registered fixed-shape bijection. -/
theorem fixedShape_of_bounded_traces
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k)) :
    type_of% @OMA.S_mo_270482.main :=
  fixedShape_of_slides boundedSlides (standardSlides_of_bounded boundedSlides)

end TableauFleet

/-- The fixed-shape correspondence of Panova and Śniady. The two modified
jeu-de-taquin scans give inverse signed hook–content maps. Their separated
integer labels give the ordinary hook bijection. Matching equal hook
lengths, cutting the labeling and cancelling the common finite tag yield
the bijection on the registered tableau and subset types. -/
theorem OMA.solution : type_of% @OMA.S_mo_270482.main :=
  TableauFleet.fixedShape_of_bounded_traces
    (fun shape k _ => ⟨TableauFleet.hcTrace_from_left shape k (TableauFleet.hcBackward_forward shape)⟩)
