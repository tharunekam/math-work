-- The orientation of the three exterior sides of a projective quadrangle.
-- Each side sends its two private axes and its consumed diagonal to its hole.
namespace W102.DiagonalCycles

inductive Axis where
  | t0 | t1 | t2
  | side01a | side01b | side12a | side12b | side20a | side20b
  deriving DecidableEq

open Axis

def head01 (b : Bool) : Axis := if b then t1 else t0
def head12 (b : Bool) : Axis := if b then t2 else t1
def head20 (b : Bool) : Axis := if b then t0 else t2

/-- An endpoint is a hole on exactly one side. -/
theorem orientation_is_cyclic (a b c : Bool)
    (h01 : head01 a ≠ head12 b) (h12 : head12 b ≠ head20 c)
    (h20 : head20 c ≠ head01 a) : a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;>
    simp_all [head01, head12, head20]

def follow (clockwise : Bool) : Axis → Axis
  | t0 => if clockwise then t1 else t2
  | t1 => if clockwise then t2 else t0
  | t2 => if clockwise then t0 else t1
  | side01a | side01b => head01 clockwise
  | side12a | side12b => head12 clockwise
  | side20a | side20b => head20 clockwise

def isDiagonal : Axis → Bool
  | t0 | t1 | t2 => true
  | _ => false

theorem fourth_equals_first (b : Bool) (x : Axis) :
    follow b (follow b (follow b (follow b x))) = follow b x := by
  cases b <;> cases x <;> rfl

theorem third_fixes_iff_diagonal (b : Bool) (x : Axis) :
    follow b (follow b (follow b x)) = x ↔ isDiagonal x = true := by
  cases b <;> cases x <;> decide

theorem no_cycles_of_length_one_or_two (b : Bool) (x : Axis) :
    follow b x ≠ x ∧ follow b (follow b x) ≠ x := by
  cases b <;> cases x <;> decide

def allAxes : List Axis :=
  [t0,t1,t2,side01a,side01b,side12a,side12b,side20a,side20b]

theorem preimage_count (b : Bool) (y : Axis) :
    (allAxes.filter (fun x => decide (follow b x = y))).length =
      (if isDiagonal y then 3 else 0) := by
  cases b <;> cases y <;> decide

/-- The vector host is unique for every nonshort direction. With host-indexed
    coordinates, the local rule therefore also proves the global identity. -/
def globalFollow {Host : Type} (orientation : Host → Bool) :
    Host × Axis → Host × Axis
  | (h,x) => (h, follow (orientation h) x)

theorem global_fourth_equals_first {Host : Type} (orientation : Host → Bool)
    (p : Host × Axis) :
    globalFollow orientation (globalFollow orientation
      (globalFollow orientation (globalFollow orientation p))) =
      globalFollow orientation p := by
  rcases p with ⟨h,x⟩
  exact congrArg (Prod.mk h) (fourth_equals_first (orientation h) x)

end W102.DiagonalCycles
