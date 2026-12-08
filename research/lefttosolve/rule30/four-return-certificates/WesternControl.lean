prelude
import Init

namespace Rule30WesternControl

abbrev Site := Bool × Bool

def nextSite (west s : Site) : Site :=
  let a := s.1 ^^ (west.1 || west.2)
  (a, s.2 ^^ (a || west.2))

def tick (west : Site) : List Site → List Site
  | [] => []
  | s :: tail => nextSite west s :: tick s tail

def oldSite (west s : Site) : Site :=
  (s.1 ^^ (west.1 || west.2), s.2 ^^ (s.1 || west.2))

def untick (west : Site) : List Site → List Site
  | [] => []
  | s :: tail =>
    let old := oldSite west s
    old :: untick old tail

theorem tick_untick (west : Site) (xs : List Site) :
    tick west (untick west xs) = xs := by
  induction xs generalizing west with
  | nil => rfl
  | cons s xs ih =>
    cases west with
    | mk wa wb =>
      cases s with
      | mk a b =>
        cases wa <;> cases wb <;> cases a <;> cases b <;>
          exact congrArg (List.cons _) (ih _)

theorem untick_tick (west : Site) (xs : List Site) :
    untick west (tick west xs) = xs := by
  induction xs generalizing west with
  | nil => rfl
  | cons s xs ih =>
    cases west with
    | mk wa wb =>
      cases s with
      | mk a b =>
        cases wa <;> cases wb <;> cases a <;> cases b <;>
          exact congrArg (List.cons _) (ih _)

def rotate (s : Site) : Site := (!s.1, s.2 ^^ !s.1)

def rotateHead : List Site → List Site
  | [] => []
  | x :: xs => rotate x :: xs

theorem lastPulse (xs : List Site) :
    tick (false, true) xs = rotateHead (tick (false, false) xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | mk a b => cases a <;> cases b <;> rfl

-- This relation additionally permits reversal. The positive-time theorem
-- follows from finiteness and bijectivity on every fixed length.
inductive Connected : List Site → List Site → Prop
  | refl (xs) : Connected xs xs
  | tick (b : Bool) (xs) : Connected xs (Rule30WesternControl.tick (false, b) xs)
  | symm {xs ys} : Connected xs ys → Connected ys xs
  | trans {xs ys zs} : Connected xs ys → Connected ys zs → Connected xs zs

private theorem rotate_head (x : Site) (xs : List Site) :
    Connected (x :: xs) (rotate x :: xs) := by
  let pre := untick (false, false) (x :: xs)
  have path := Connected.trans (Connected.symm (Connected.tick false pre)) (Connected.tick true pre)
  have h0 : tick (false, false) pre = x :: xs := tick_untick _ _
  have h1 : tick (false, true) pre = rotate x :: xs :=
    (lastPulse pre).trans (congrArg rotateHead h0)
  rw [h0, h1] at path
  exact path

private theorem change_head (x y : Site) (xs : List Site) :
    Connected (x :: xs) (y :: xs) := by
  have h1 := rotate_head x xs
  have h2 := Connected.trans h1 (rotate_head (rotate x) xs)
  have h3 := Connected.trans h2 (rotate_head (rotate (rotate x)) xs)
  cases x with
  | mk a b =>
    cases y with
    | mk u v =>
      cases a <;> cases b <;> cases u <;> cases v <;>
        first | exact Connected.refl _ | exact h1 | exact h2 | exact h3

private theorem lift_tick (x : Site) (b : Bool) (xs : List Site) :
    Connected (x :: xs) (x :: tick (false, b) xs) := by
  have mid : Connected ((false, b) :: xs) ((false, b) :: tick (false, b) xs) := by
    cases b <;> exact Connected.tick false _
  exact Connected.trans (change_head x (false, b) xs)
    (Connected.trans mid (change_head (false, b) x _))

private theorem lift_tail (x : Site) {xs ys : List Site} (p : Connected xs ys) :
    Connected (x :: xs) (x :: ys) := by
  induction p with
  | refl u => exact Connected.refl _
  | tick b u => exact lift_tick x b u
  | symm _ ih => exact Connected.symm ih
  | trans _ _ ih1 ih2 => exact Connected.trans ih1 ih2

theorem all_connected (xs ys : List Site) (h : xs.length = ys.length) :
    Connected xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Connected.refl _
    | cons y tail => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have tail : Connected xs ys := by
        apply ih
        exact Nat.succ.inj h
      exact Connected.trans (lift_tail x tail) (change_head x y ys)

#print axioms tick_untick
#print axioms untick_tick
#print axioms lastPulse
#print axioms all_connected

end Rule30WesternControl
