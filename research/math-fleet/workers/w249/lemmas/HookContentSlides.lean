import HookContent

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
    · subst c; simp [hab, Ne.symm hab]
    by_cases hb : c = b
    · subst c; simp [hab, Ne.symm hab]
    · simp [ha, hb]
  right_inv f := by
    funext c
    by_cases ha : c = a
    · subst c; simp [hab, Ne.symm hab]
    by_cases hb : c = b
    · subst c; simp [hab, Ne.symm hab]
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
