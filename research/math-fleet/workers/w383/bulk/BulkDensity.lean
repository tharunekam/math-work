import Std.Tactic

namespace Rule30Bulk

def bit (b : Bool) : Int := if b then 1 else 0

def current (left middle right : Bool) : Int :=
  (if left && !(middle || right) then 1 else 0) + 2 * bit middle

theorem current_bounds (left middle right : Bool) :
    0 ≤ current left middle right ∧ current left middle right ≤ 2 := by
  cases left <;> cases middle <;> cases right <;> decide

/-- A four-bit certificate. Overlapping occurrences of 100 cannot use the same zero. -/
theorem local_ceiling (far left middle right : Bool) :
    2 * bit (xor left (middle || right)) + 3 * bit middle ≤
      3 + current left middle right - current far left middle := by
  cases far <;> cases left <;> cases middle <;> cases right <;> decide

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum f n + f n

theorem telescope (f g : Nat → Int) (a : Int)
    (h : ∀ j, f j ≤ a + g (j + 1) - g j) (n : Nat) :
    sum f n ≤ a * (n : Int) + g n - g 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have hstep := h n
    have hs : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have hm : a * ((n + 1 : Nat) : Int) = a * (n : Int) + a := by
      rw [hs, Int.mul_add, Int.mul_one]
    simp only [sum]
    omega

theorem sum_two_three (f g : Nat → Int) (n : Nat) :
    sum (fun j => 2 * f j + 3 * g j) n = 2 * sum f n + 3 * sum g n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum]; omega

theorem sum_five (f : Nat → Int) (n : Nat) :
    sum (fun j => 5 * f j) n = 5 * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum]; omega

def count (r : Int → Bool) (start : Int) (width : Nat) : Int :=
  sum (fun j => bit (r (start + (j : Int)))) width

theorem count_nonneg (r : Int → Bool) (start : Int) (width : Nat) :
    0 ≤ count r start width := by
  unfold count
  induction width with
  | zero => simp [sum]
  | succ w ih =>
    have hb : 0 ≤ bit (r (start + (w : Int))) := by
      cases r (start + (w : Int)) <;> decide
    simp only [sum]
    omega

def flux (r : Int → Bool) (i : Int) : Int := current (r (i - 1)) (r i) (r (i + 1))

theorem site_ceiling (r : Int → Bool) (i : Int) :
    2 * bit (xor (r (i - 1)) (r i || r (i + 1))) + 3 * bit (r i) ≤
      3 + flux r i - flux r (i - 1) := by
  have hi : i - 1 + 1 = i := by omega
  simpa only [flux, hi] using local_ceiling
    (r (i - 1 - 1)) (r (i - 1)) (r i) (r (i + 1))

theorem row_ceiling (r : Nat → Int → Bool)
    (update : ∀ t i, r (t + 1) i = xor (r t (i - 1)) (r t i || r t (i + 1)))
    (t width : Nat) (start : Int) :
    2 * count (r (t + 1)) start width + 3 * count (r t) start width ≤
      3 * (width : Int) + 2 := by
  let b := fun j : Nat => bit (r (t + 1) (start + (j : Int)))
  let c := fun j : Nat => bit (r t (start + (j : Int)))
  let g := fun j : Nat => flux (r t) (start + (j : Int) - 1)
  have hl (j : Nat) : 2 * b j + 3 * c j ≤ 3 + g (j + 1) - g j := by
    dsimp only [b, c, g]
    rw [show start + ((j + 1 : Nat) : Int) - 1 = start + (j : Int) by omega, update t]
    exact site_ceiling (r t) _
  have bound := telescope (fun j => 2 * b j + 3 * c j) g 3 hl width
  rw [sum_two_three] at bound
  have gu : g width ≤ 2 := (current_bounds _ _ _).2
  have gl : 0 ≤ g 0 := (current_bounds _ _ _).1
  change 2 * sum b width + 3 * sum c width ≤ 3 * (width : Int) + 2
  omega

/-- The bound covers any finite time interval on any orbit, including the single-seed orbit. -/
theorem rectangle_ceiling (r : Nat → Int → Bool)
    (update : ∀ t i, r (t + 1) i = xor (r t (i - 1)) (r t i || r t (i + 1)))
    (first steps width : Nat) (start : Int) :
    5 * sum (fun t => count (r (first + t)) start width) steps ≤
      (3 * (width : Int) + 2) * (steps : Int) +
        2 * count (r first) start width - 2 * count (r (first + steps)) start width := by
  let b := fun t : Nat => count (r (first + t)) start width
  have hl (t : Nat) :
      5 * b t ≤ (3 * (width : Int) + 2) + (-2 * b (t + 1)) - (-2 * b t) := by
    have h := row_ceiling r update (first + t) width start
    change 5 * count (r (first + t)) start width ≤ (3 * (width : Int) + 2) +
      (-2 * count (r (first + t + 1)) start width) - (-2 * count (r (first + t)) start width)
    omega
  have h := telescope (fun t => 5 * b t) (fun t => -2 * b t) _ hl steps
  rw [sum_five] at h
  change 5 * sum b steps ≤ (3 * (width : Int) + 2) * (steps : Int) +
    2 * b 0 - 2 * b steps
  omega

def fiveMask (t : Nat) : Nat :=
  match t % 5 with
  | 0 => 19
  | 1 => 28
  | 2 => 7
  | 3 => 25
  | _ => 14

def torus (t i : Nat) : Bool := (fiveMask t).testBit (i % 5)

/-- Repeating these five phases in space and time attains density 3/5. -/
theorem extremal_torus :
    (∀ t i : Fin 5, torus (t.val + 1) i.val =
      xor (torus t.val (i.val + 4)) (torus t.val i.val || torus t.val (i.val + 1))) ∧
    (∀ t : Fin 5, sum (fun j => bit (torus t.val j)) 5 = 3) := by decide

end Rule30Bulk

#print axioms Rule30Bulk.local_ceiling
#print axioms Rule30Bulk.row_ceiling
#print axioms Rule30Bulk.rectangle_ceiling
#print axioms Rule30Bulk.extremal_torus
