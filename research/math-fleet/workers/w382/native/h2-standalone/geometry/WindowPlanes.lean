import TruthColumns

namespace Erdos142Interval90.WindowPlanes
open Erdos142Interval90.TruthColumns

/-- The least significant dynamic digit is the head of each bitplane list. -/
def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^^ y) :: increment (x &&& y) (plus xs ys)

theorem plus_value (i : Nat) (xs ys : List Nat) : value i (plus xs ys) = value i xs + value i ys := by
  induction xs generalizing ys with
  | nil => simp [plus,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,value]
    | cons y ys =>
      simp only [plus,value,value_increment,ih,Nat.testBit_xor,Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> simp <;> omega

/-- A differing higher digit decides the comparison; equal digits retain the lower result. -/
def higher (previous x y : Nat) : Nat :=
  let different := x ^^^ y
  (previous ^^^ (previous &&& different)) ||| (y &&& different)

def leBits : List Nat → List Nat → Nat → Nat
  | [], [], previous => previous
  | [], y :: ys, previous => leBits [] ys (higher previous 0 y)
  | x :: xs, [], previous => leBits xs [] (higher previous x 0)
  | x :: xs, y :: ys, previous => leBits xs ys (higher previous x y)
termination_by xs ys _ => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

private theorem step_value (i p x y X Y : Nat) :
    X + (if (higher p x y).testBit i then 0 else 1) ≤ Y ↔
    (if x.testBit i then 1 else 0) + 2*X + (if p.testBit i then 0 else 1) ≤
    (if y.testBit i then 1 else 0) + 2*Y := by
  simp only [higher,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> simp <;> omega

theorem leBits_at (i : Nat) (xs ys : List Nat) (previous : Nat) :
    (leBits xs ys previous).testBit i = true ↔
    value i xs + (if previous.testBit i then 0 else 1) ≤ value i ys := by
  induction xs generalizing ys previous with
  | nil =>
    induction ys generalizing previous with
    | nil => cases h : previous.testBit i <;> simp [leBits,value,h]
    | cons y ys ih =>
      rw [leBits,ih]
      simpa only [value,Nat.zero_testBit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.zero_add] using
        (step_value i previous 0 y 0 (value i ys))
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [leBits,ih]
      simpa only [value,Nat.zero_testBit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.zero_add] using
        (step_value i previous x 0 (value i xs) 0)
    | cons y ys =>
      rw [leBits,ih]
      exact step_value i previous x y (value i xs) (value i ys)

/-- Concatenate 2^depth consecutive rows in a balanced tree. -/
def assemble (stride : Nat) (row : Nat → Nat) : Nat → Nat → Nat
  | 0, base => row base
  | depth+1, base =>
    append (assemble stride row depth base) (assemble stride row depth (base+2^depth)) (stride*2^depth)

theorem assemble_get (stride : Nat) (row : Nat → Nat) (depth base j i : Nat)
    (within : j < 2^depth) (bit : i < stride) :
    (assemble stride row depth base).testBit (stride*j+i) = (row (base+j)).testBit i := by
  induction depth generalizing base j with
  | zero =>
    have e : j = 0 := by simpa using within
    subst j
    simp [assemble]
  | succ n ih =>
    rw [assemble,append_get]
    by_cases low : j < 2^n
    · have step : stride*(j+1) ≤ stride*2^n := Nat.mul_le_mul_left _ (by omega)
      have next : stride*(j+1) = stride*j+stride := Nat.mul_succ _ _
      rw [if_pos (by omega)]
      exact ih base j low
    · have ge : 2^n ≤ j := by omega
      have bound : j-2^n < 2^n := by have p := Nat.pow_succ 2 n; omega
      have hstep : stride*2^n ≤ stride*j := Nat.mul_le_mul_left _ ge
      have dec : stride*j = stride*2^n + stride*(j-2^n) := by
        rw [←Nat.mul_add]
        exact congrArg (fun z => stride*z) (by omega)
      rw [if_neg (by omega),show stride*j+i-stride*2^n=stride*(j-2^n)+i by omega,ih _ _ bound]
      have same : base+2^n+(j-2^n)=base+j := by omega
      rw [same]

/-- Repeat an identical row by doubling the previous word exactly once per layer. -/
def replicate (stride bits : Nat) : Nat → Nat
  | 0 => bits
  | n+1 => let prev := replicate stride bits n; append prev prev (stride*2^n)

theorem replicate_eq (stride bits depth base : Nat) :
    replicate stride bits depth = assemble stride (fun _ => bits) depth base := by
  induction depth generalizing base with
  | zero => rfl
  | succ n ih => simp only [replicate,assemble,←ih]

#print axioms plus_value
#print axioms leBits_at
#print axioms assemble_get
end Erdos142Interval90.WindowPlanes
