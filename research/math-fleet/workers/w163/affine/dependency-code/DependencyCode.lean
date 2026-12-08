import Mathlib

namespace W163.DependencyCode

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Exact coefficient-row implementation of the shared-index and matching equations.
-- Each unordered coordinate pair gets its own two nonoverlapping bit positions.
def mask (r i j c : Nat) : Nat :=
  2 ^ (2 * (r * min i j + max i j) + c)

def prodBit (ts : List Nat) (i j c : Nat) : Bool :=
  ((ts[i]?).getD 0).testBit c && ((ts[j]?).getD 0).testBit c

def xorAll (xs : List Nat) : Nat := xs.foldl Nat.xor 0

def dRow (ts : List Nat) (i j k : Nat) : Nat :=
  xorAll ((List.range 2).flatMap fun c =>
    [if prodBit ts i k c != prodBit ts j k c then mask ts.length i j c else 0,
     if prodBit ts i j c then mask ts.length i k c else 0,
     if prodBit ts i j c then mask ts.length j k c else 0])

def mRow (ts : List Nat) (i j k l : Nat) : Nat :=
  xorAll ((List.range 2).flatMap fun c =>
    [if prodBit ts j l c then mask ts.length i k c else 0,
     if prodBit ts j k c then mask ts.length i l c else 0,
     if prodBit ts i l c then mask ts.length j k c else 0,
     if prodBit ts i k c then mask ts.length j l c else 0])

def coeffRows (ts : List Nat) : List Nat :=
  let is := List.range ts.length
  (is.flatMap fun i => (is.filter (i < ·)).flatMap fun j =>
      (is.filter (j < ·)).flatMap fun k => [dRow ts i j k, dRow ts i k j]) ++
  (is.flatMap fun i => (is.filter (i < ·)).flatMap fun j =>
      (is.filter (j < ·)).flatMap fun k => (is.filter (k < ·)).flatMap fun l =>
        [mRow ts i j k l, mRow ts i k j l, mRow ts i l j k])

-- List of pivots in insertion order. Each newly appended pivot has zeroes in
-- all previously used pivot positions.
def insertRow (row : Nat) : List Nat → List Nat
  | [] => if row = 0 then [] else [row]
  | p :: ps => p :: insertRow (if row.testBit p.log2 then Nat.xor row p else row) ps

def localNullity (ts : List Nat) : Nat :=
  ts.length * (ts.length - 1) -
    ((coeffRows ts).foldl (fun ps row => insertRow row ps) []).length

theorem pattern_0_0_1_2 : localNullity [2, 3, 3] = 4 := by decide
theorem pattern_0_1_0_2 : localNullity [1, 3, 3] = 4 := by decide
theorem pattern_0_1_1_1 : localNullity [1, 2, 3] = 4 := by decide
theorem pattern_0_0_1_3 : localNullity [2, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_2_2 : localNullity [2, 2, 3, 3] = 3 := by decide
theorem pattern_0_1_0_3 : localNullity [1, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_1_2 : localNullity [1, 2, 3, 3] = 4 := by decide
theorem pattern_0_1_2_1 : localNullity [1, 2, 2, 3] = 3 := by decide
theorem pattern_0_2_0_2 : localNullity [1, 1, 3, 3] = 3 := by decide
theorem pattern_0_2_1_1 : localNullity [1, 1, 2, 3] = 3 := by decide
theorem pattern_0_2_2_0 : localNullity [1, 1, 2, 2] = 3 := by decide
theorem pattern_1_0_1_2 : localNullity [0, 2, 3, 3] = 4 := by decide
theorem pattern_1_1_0_2 : localNullity [0, 1, 3, 3] = 4 := by decide
theorem pattern_1_1_1_1 : localNullity [0, 1, 2, 3] = 4 := by decide
theorem pattern_0_0_1_4 : localNullity [2, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_2_3 : localNullity [2, 2, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_3_2 : localNullity [2, 2, 2, 3, 3] = 3 := by decide
theorem pattern_0_1_0_4 : localNullity [1, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_1_3 : localNullity [1, 2, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_2_2 : localNullity [1, 2, 2, 3, 3] = 3 := by decide
theorem pattern_0_1_3_1 : localNullity [1, 2, 2, 2, 3] = 3 := by decide
theorem pattern_0_2_0_3 : localNullity [1, 1, 3, 3, 3] = 3 := by decide
theorem pattern_0_2_1_2 : localNullity [1, 1, 2, 3, 3] = 3 := by decide
theorem pattern_0_2_2_1 : localNullity [1, 1, 2, 2, 3] = 3 := by decide
theorem pattern_0_2_3_0 : localNullity [1, 1, 2, 2, 2] = 3 := by decide
theorem pattern_0_3_0_2 : localNullity [1, 1, 1, 3, 3] = 3 := by decide
theorem pattern_0_3_1_1 : localNullity [1, 1, 1, 2, 3] = 3 := by decide
theorem pattern_0_3_2_0 : localNullity [1, 1, 1, 2, 2] = 3 := by decide
theorem pattern_1_0_1_3 : localNullity [0, 2, 3, 3, 3] = 3 := by decide
theorem pattern_1_0_2_2 : localNullity [0, 2, 2, 3, 3] = 3 := by decide
theorem pattern_1_1_0_3 : localNullity [0, 1, 3, 3, 3] = 3 := by decide
theorem pattern_1_1_1_2 : localNullity [0, 1, 2, 3, 3] = 4 := by decide
theorem pattern_1_1_2_1 : localNullity [0, 1, 2, 2, 3] = 3 := by decide
theorem pattern_1_2_0_2 : localNullity [0, 1, 1, 3, 3] = 3 := by decide
theorem pattern_1_2_1_1 : localNullity [0, 1, 1, 2, 3] = 3 := by decide
theorem pattern_1_2_2_0 : localNullity [0, 1, 1, 2, 2] = 3 := by decide
theorem pattern_2_0_1_2 : localNullity [0, 0, 2, 3, 3] = 4 := by decide
theorem pattern_2_1_0_2 : localNullity [0, 0, 1, 3, 3] = 4 := by decide
theorem pattern_2_1_1_1 : localNullity [0, 0, 1, 2, 3] = 4 := by decide
theorem pattern_0_0_1_5 : localNullity [2, 3, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_2_4 : localNullity [2, 2, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_3_3 : localNullity [2, 2, 2, 3, 3, 3] = 3 := by decide
theorem pattern_0_0_4_2 : localNullity [2, 2, 2, 2, 3, 3] = 3 := by decide
theorem pattern_0_1_0_5 : localNullity [1, 3, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_1_4 : localNullity [1, 2, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_2_3 : localNullity [1, 2, 2, 3, 3, 3] = 3 := by decide
theorem pattern_0_1_3_2 : localNullity [1, 2, 2, 2, 3, 3] = 3 := by decide
theorem pattern_0_1_4_1 : localNullity [1, 2, 2, 2, 2, 3] = 3 := by decide
theorem pattern_0_2_0_4 : localNullity [1, 1, 3, 3, 3, 3] = 3 := by decide
theorem pattern_0_2_1_3 : localNullity [1, 1, 2, 3, 3, 3] = 3 := by decide
theorem pattern_0_2_2_2 : localNullity [1, 1, 2, 2, 3, 3] = 3 := by decide
theorem pattern_0_2_3_1 : localNullity [1, 1, 2, 2, 2, 3] = 3 := by decide
theorem pattern_0_2_4_0 : localNullity [1, 1, 2, 2, 2, 2] = 3 := by decide
theorem pattern_0_3_0_3 : localNullity [1, 1, 1, 3, 3, 3] = 3 := by decide
theorem pattern_0_3_1_2 : localNullity [1, 1, 1, 2, 3, 3] = 3 := by decide
theorem pattern_0_3_2_1 : localNullity [1, 1, 1, 2, 2, 3] = 3 := by decide
theorem pattern_0_3_3_0 : localNullity [1, 1, 1, 2, 2, 2] = 3 := by decide
theorem pattern_0_4_0_2 : localNullity [1, 1, 1, 1, 3, 3] = 3 := by decide
theorem pattern_0_4_1_1 : localNullity [1, 1, 1, 1, 2, 3] = 3 := by decide
theorem pattern_0_4_2_0 : localNullity [1, 1, 1, 1, 2, 2] = 3 := by decide
theorem pattern_1_0_1_4 : localNullity [0, 2, 3, 3, 3, 3] = 3 := by decide
theorem pattern_1_0_2_3 : localNullity [0, 2, 2, 3, 3, 3] = 3 := by decide
theorem pattern_1_0_3_2 : localNullity [0, 2, 2, 2, 3, 3] = 3 := by decide
theorem pattern_1_1_0_4 : localNullity [0, 1, 3, 3, 3, 3] = 3 := by decide
theorem pattern_1_1_1_3 : localNullity [0, 1, 2, 3, 3, 3] = 3 := by decide
theorem pattern_1_1_2_2 : localNullity [0, 1, 2, 2, 3, 3] = 3 := by decide
theorem pattern_1_1_3_1 : localNullity [0, 1, 2, 2, 2, 3] = 3 := by decide
theorem pattern_1_2_0_3 : localNullity [0, 1, 1, 3, 3, 3] = 3 := by decide
theorem pattern_1_2_1_2 : localNullity [0, 1, 1, 2, 3, 3] = 3 := by decide
theorem pattern_1_2_2_1 : localNullity [0, 1, 1, 2, 2, 3] = 3 := by decide
theorem pattern_1_2_3_0 : localNullity [0, 1, 1, 2, 2, 2] = 3 := by decide
theorem pattern_1_3_0_2 : localNullity [0, 1, 1, 1, 3, 3] = 3 := by decide
theorem pattern_1_3_1_1 : localNullity [0, 1, 1, 1, 2, 3] = 3 := by decide
theorem pattern_1_3_2_0 : localNullity [0, 1, 1, 1, 2, 2] = 3 := by decide
theorem pattern_2_0_1_3 : localNullity [0, 0, 2, 3, 3, 3] = 3 := by decide
theorem pattern_2_0_2_2 : localNullity [0, 0, 2, 2, 3, 3] = 3 := by decide
theorem pattern_2_1_0_3 : localNullity [0, 0, 1, 3, 3, 3] = 3 := by decide
theorem pattern_2_1_1_2 : localNullity [0, 0, 1, 2, 3, 3] = 4 := by decide
theorem pattern_2_1_2_1 : localNullity [0, 0, 1, 2, 2, 3] = 3 := by decide
theorem pattern_2_2_0_2 : localNullity [0, 0, 1, 1, 3, 3] = 3 := by decide
theorem pattern_2_2_1_1 : localNullity [0, 0, 1, 1, 2, 3] = 3 := by decide
theorem pattern_2_2_2_0 : localNullity [0, 0, 1, 1, 2, 2] = 3 := by decide
theorem pattern_3_0_1_2 : localNullity [0, 0, 0, 2, 3, 3] = 4 := by decide
theorem pattern_3_1_0_2 : localNullity [0, 0, 0, 1, 3, 3] = 4 := by decide
theorem pattern_3_1_1_1 : localNullity [0, 0, 0, 1, 2, 3] = 4 := by decide

#print axioms pattern_0_0_1_2
#print axioms pattern_0_1_0_2
#print axioms pattern_0_1_1_1
#print axioms pattern_0_0_1_3
#print axioms pattern_0_0_2_2
#print axioms pattern_0_1_0_3
#print axioms pattern_0_1_1_2
#print axioms pattern_0_1_2_1
#print axioms pattern_0_2_0_2
#print axioms pattern_0_2_1_1
#print axioms pattern_0_2_2_0
#print axioms pattern_1_0_1_2
#print axioms pattern_1_1_0_2
#print axioms pattern_1_1_1_1
#print axioms pattern_0_0_1_4
#print axioms pattern_0_0_2_3
#print axioms pattern_0_0_3_2
#print axioms pattern_0_1_0_4
#print axioms pattern_0_1_1_3
#print axioms pattern_0_1_2_2
#print axioms pattern_0_1_3_1
#print axioms pattern_0_2_0_3
#print axioms pattern_0_2_1_2
#print axioms pattern_0_2_2_1
#print axioms pattern_0_2_3_0
#print axioms pattern_0_3_0_2
#print axioms pattern_0_3_1_1
#print axioms pattern_0_3_2_0
#print axioms pattern_1_0_1_3
#print axioms pattern_1_0_2_2
#print axioms pattern_1_1_0_3
#print axioms pattern_1_1_1_2
#print axioms pattern_1_1_2_1
#print axioms pattern_1_2_0_2
#print axioms pattern_1_2_1_1
#print axioms pattern_1_2_2_0
#print axioms pattern_2_0_1_2
#print axioms pattern_2_1_0_2
#print axioms pattern_2_1_1_1
#print axioms pattern_0_0_1_5
#print axioms pattern_0_0_2_4
#print axioms pattern_0_0_3_3
#print axioms pattern_0_0_4_2
#print axioms pattern_0_1_0_5
#print axioms pattern_0_1_1_4
#print axioms pattern_0_1_2_3
#print axioms pattern_0_1_3_2
#print axioms pattern_0_1_4_1
#print axioms pattern_0_2_0_4
#print axioms pattern_0_2_1_3
#print axioms pattern_0_2_2_2
#print axioms pattern_0_2_3_1
#print axioms pattern_0_2_4_0
#print axioms pattern_0_3_0_3
#print axioms pattern_0_3_1_2
#print axioms pattern_0_3_2_1
#print axioms pattern_0_3_3_0
#print axioms pattern_0_4_0_2
#print axioms pattern_0_4_1_1
#print axioms pattern_0_4_2_0
#print axioms pattern_1_0_1_4
#print axioms pattern_1_0_2_3
#print axioms pattern_1_0_3_2
#print axioms pattern_1_1_0_4
#print axioms pattern_1_1_1_3
#print axioms pattern_1_1_2_2
#print axioms pattern_1_1_3_1
#print axioms pattern_1_2_0_3
#print axioms pattern_1_2_1_2
#print axioms pattern_1_2_2_1
#print axioms pattern_1_2_3_0
#print axioms pattern_1_3_0_2
#print axioms pattern_1_3_1_1
#print axioms pattern_1_3_2_0
#print axioms pattern_2_0_1_3
#print axioms pattern_2_0_2_2
#print axioms pattern_2_1_0_3
#print axioms pattern_2_1_1_2
#print axioms pattern_2_1_2_1
#print axioms pattern_2_2_0_2
#print axioms pattern_2_2_1_1
#print axioms pattern_2_2_2_0
#print axioms pattern_3_0_1_2
#print axioms pattern_3_1_0_2
#print axioms pattern_3_1_1_1

end W163.DependencyCode
