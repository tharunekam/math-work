import Mathlib
import FormalConjectures.ErdosProblems.«30»

/-! Bounded search for completion of a finite integer Golomb ruler. -/

namespace W65.OptimalEight

/-- The list of old differences is extended once per accepted mark.
The branch interval leaves one integer per mark still required after x. -/
def completes (bound : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, first, marks, used =>
    (List.range' first (bound + 1 - (first + rem))).any fun x =>
      (marks.all fun a => !(used.contains (x - a))) &&
        completes bound rem (x + 1) (x :: marks) (marks.map (fun a => x - a) ++ used)

def differenceMask : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ d ||| differenceMask ds

theorem differenceMask_bit (used : List Nat) (j : Nat) :
    (differenceMask used).testBit j = used.contains j := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction used with
  | nil => simp [differenceMask]
  | cons d ds ih =>
    change (2 ^ d ||| differenceMask ds).testBit j = true ↔ j ∈ d :: ds
    rw [Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem differenceMask_append (xs ys : List Nat) :
    differenceMask (xs ++ ys) = differenceMask xs ||| differenceMask ys := by
  induction xs with
  | nil => simp [differenceMask]
  | cons x xs ih => simp [differenceMask, ih, Nat.or_assoc]

def packedCompletes (bound : Nat) : Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, first, marks, used =>
    (List.range' first (bound + 1 - (first + rem))).any fun x =>
      (marks.all fun a => !(used.testBit (x-a))) &&
        packedCompletes bound rem (x+1) (x::marks)
          (differenceMask (marks.map (fun a => x-a)) ||| used)

theorem packed_agrees (bound fuel first : Nat) (marks used : List Nat) :
    packedCompletes bound fuel first marks (differenceMask used)
      = completes bound fuel first marks used := by
  induction fuel generalizing first marks used with
  | zero => rfl
  | succ n ih =>
    simp only [packedCompletes, completes, differenceMask_bit, ← differenceMask_append, ih]


section NumericCertificate
set_option maxRecDepth 262144
set_option maxHeartbeats 0

private theorem packedFirst01Second02 : packedCompletes 34 6 3 [2, 1] 2 = false := by decide

private theorem packedFirst01Second03 : packedCompletes 34 6 4 [3, 1] 4 = false := by decide

private theorem packedFirst01Second04 : packedCompletes 34 6 5 [4, 1] 8 = false := by decide

private theorem packedFirst01Second05 : packedCompletes 34 6 6 [5, 1] 16 = false := by decide

private theorem packedFirst01Second06 : packedCompletes 34 6 7 [6, 1] 32 = false := by decide

private theorem packedFirst01Second07 : packedCompletes 34 6 8 [7, 1] 64 = false := by decide

private theorem packedFirst01Second08 : packedCompletes 34 6 9 [8, 1] 128 = false := by decide

private theorem packedFirst01Second09 : packedCompletes 34 6 10 [9, 1] 256 = false := by decide

private theorem packedFirst01Second10 : packedCompletes 34 6 11 [10, 1] 512 = false := by decide

private theorem packedFirst01Second11 : packedCompletes 34 6 12 [11, 1] 1024 = false := by decide

private theorem packedFirst01Second12 : packedCompletes 34 6 13 [12, 1] 2048 = false := by decide

private theorem packedFirst01Second13 : packedCompletes 34 6 14 [13, 1] 4096 = false := by decide

private theorem packedFirst01Second14 : packedCompletes 34 6 15 [14, 1] 8192 = false := by decide

private theorem packedFirst01Second15 : packedCompletes 34 6 16 [15, 1] 16384 = false := by decide

private theorem packedFirst01Second16 : packedCompletes 34 6 17 [16, 1] 32768 = false := by decide

private theorem packedFirst01Second17 : packedCompletes 34 6 18 [17, 1] 65536 = false := by decide

private theorem packedFirst01Second18 : packedCompletes 34 6 19 [18, 1] 131072 = false := by decide

private theorem packedFirst01Second19 : packedCompletes 34 6 20 [19, 1] 262144 = false := by decide

private theorem packedFirst01Second20 : packedCompletes 34 6 21 [20, 1] 524288 = false := by decide

private theorem packedFirst01Second21 : packedCompletes 34 6 22 [21, 1] 1048576 = false := by decide

private theorem packedFirst01Second22 : packedCompletes 34 6 23 [22, 1] 2097152 = false := by decide

private theorem packedFirst01Second23 : packedCompletes 34 6 24 [23, 1] 4194304 = false := by decide

private theorem packedFirst01Second24 : packedCompletes 34 6 25 [24, 1] 8388608 = false := by decide

private theorem packedFirst01Second25 : packedCompletes 34 6 26 [25, 1] 16777216 = false := by decide

private theorem packedFirst01Second26 : packedCompletes 34 6 27 [26, 1] 33554432 = false := by decide

private theorem packedFirst01Second27 : packedCompletes 34 6 28 [27, 1] 67108864 = false := by decide

private theorem packedFirst01Second28 : packedCompletes 34 6 29 [28, 1] 134217728 = false := by decide

private theorem packedFirst01 : packedCompletes 34 7 2 [1] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 2 (34 + 1 - (2 + 6)) = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst01Second02, packedFirst01Second03, packedFirst01Second04, packedFirst01Second05, packedFirst01Second06, packedFirst01Second07, packedFirst01Second08, packedFirst01Second09, packedFirst01Second10, packedFirst01Second11, packedFirst01Second12, packedFirst01Second13, packedFirst01Second14, packedFirst01Second15, packedFirst01Second16, packedFirst01Second17, packedFirst01Second18, packedFirst01Second19, packedFirst01Second20, packedFirst01Second21, packedFirst01Second22, packedFirst01Second23, packedFirst01Second24, packedFirst01Second25, packedFirst01Second26, packedFirst01Second27, packedFirst01Second28]

private theorem packedFirst02Second03 : packedCompletes 34 6 4 [3, 2] 2 = false := by decide

private theorem packedFirst02Second04 : packedCompletes 34 6 5 [4, 2] 4 = false := by decide

private theorem packedFirst02Second05 : packedCompletes 34 6 6 [5, 2] 8 = false := by decide

private theorem packedFirst02Second06 : packedCompletes 34 6 7 [6, 2] 16 = false := by decide

private theorem packedFirst02Second07 : packedCompletes 34 6 8 [7, 2] 32 = false := by decide

private theorem packedFirst02Second08 : packedCompletes 34 6 9 [8, 2] 64 = false := by decide

private theorem packedFirst02Second09 : packedCompletes 34 6 10 [9, 2] 128 = false := by decide

private theorem packedFirst02Second10 : packedCompletes 34 6 11 [10, 2] 256 = false := by decide

private theorem packedFirst02Second11 : packedCompletes 34 6 12 [11, 2] 512 = false := by decide

private theorem packedFirst02Second12 : packedCompletes 34 6 13 [12, 2] 1024 = false := by decide

private theorem packedFirst02Second13 : packedCompletes 34 6 14 [13, 2] 2048 = false := by decide

private theorem packedFirst02Second14 : packedCompletes 34 6 15 [14, 2] 4096 = false := by decide

private theorem packedFirst02Second15 : packedCompletes 34 6 16 [15, 2] 8192 = false := by decide

private theorem packedFirst02Second16 : packedCompletes 34 6 17 [16, 2] 16384 = false := by decide

private theorem packedFirst02Second17 : packedCompletes 34 6 18 [17, 2] 32768 = false := by decide

private theorem packedFirst02Second18 : packedCompletes 34 6 19 [18, 2] 65536 = false := by decide

private theorem packedFirst02Second19 : packedCompletes 34 6 20 [19, 2] 131072 = false := by decide

private theorem packedFirst02Second20 : packedCompletes 34 6 21 [20, 2] 262144 = false := by decide

private theorem packedFirst02Second21 : packedCompletes 34 6 22 [21, 2] 524288 = false := by decide

private theorem packedFirst02Second22 : packedCompletes 34 6 23 [22, 2] 1048576 = false := by decide

private theorem packedFirst02Second23 : packedCompletes 34 6 24 [23, 2] 2097152 = false := by decide

private theorem packedFirst02Second24 : packedCompletes 34 6 25 [24, 2] 4194304 = false := by decide

private theorem packedFirst02Second25 : packedCompletes 34 6 26 [25, 2] 8388608 = false := by decide

private theorem packedFirst02Second26 : packedCompletes 34 6 27 [26, 2] 16777216 = false := by decide

private theorem packedFirst02Second27 : packedCompletes 34 6 28 [27, 2] 33554432 = false := by decide

private theorem packedFirst02Second28 : packedCompletes 34 6 29 [28, 2] 67108864 = false := by decide

private theorem packedFirst02 : packedCompletes 34 7 3 [2] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 3 (34 + 1 - (3 + 6)) = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst02Second03, packedFirst02Second04, packedFirst02Second05, packedFirst02Second06, packedFirst02Second07, packedFirst02Second08, packedFirst02Second09, packedFirst02Second10, packedFirst02Second11, packedFirst02Second12, packedFirst02Second13, packedFirst02Second14, packedFirst02Second15, packedFirst02Second16, packedFirst02Second17, packedFirst02Second18, packedFirst02Second19, packedFirst02Second20, packedFirst02Second21, packedFirst02Second22, packedFirst02Second23, packedFirst02Second24, packedFirst02Second25, packedFirst02Second26, packedFirst02Second27, packedFirst02Second28]

private theorem packedFirst03Second04 : packedCompletes 34 6 5 [4, 3] 2 = false := by decide

private theorem packedFirst03Second05 : packedCompletes 34 6 6 [5, 3] 4 = false := by decide

private theorem packedFirst03Second06 : packedCompletes 34 6 7 [6, 3] 8 = false := by decide

private theorem packedFirst03Second07 : packedCompletes 34 6 8 [7, 3] 16 = false := by decide

private theorem packedFirst03Second08 : packedCompletes 34 6 9 [8, 3] 32 = false := by decide

private theorem packedFirst03Second09 : packedCompletes 34 6 10 [9, 3] 64 = false := by decide

private theorem packedFirst03Second10 : packedCompletes 34 6 11 [10, 3] 128 = false := by decide

private theorem packedFirst03Second11 : packedCompletes 34 6 12 [11, 3] 256 = false := by decide

private theorem packedFirst03Second12 : packedCompletes 34 6 13 [12, 3] 512 = false := by decide

private theorem packedFirst03Second13 : packedCompletes 34 6 14 [13, 3] 1024 = false := by decide

private theorem packedFirst03Second14 : packedCompletes 34 6 15 [14, 3] 2048 = false := by decide

private theorem packedFirst03Second15 : packedCompletes 34 6 16 [15, 3] 4096 = false := by decide

private theorem packedFirst03Second16 : packedCompletes 34 6 17 [16, 3] 8192 = false := by decide

private theorem packedFirst03Second17 : packedCompletes 34 6 18 [17, 3] 16384 = false := by decide

private theorem packedFirst03Second18 : packedCompletes 34 6 19 [18, 3] 32768 = false := by decide

private theorem packedFirst03Second19 : packedCompletes 34 6 20 [19, 3] 65536 = false := by decide

private theorem packedFirst03Second20 : packedCompletes 34 6 21 [20, 3] 131072 = false := by decide

private theorem packedFirst03Second21 : packedCompletes 34 6 22 [21, 3] 262144 = false := by decide

private theorem packedFirst03Second22 : packedCompletes 34 6 23 [22, 3] 524288 = false := by decide

private theorem packedFirst03Second23 : packedCompletes 34 6 24 [23, 3] 1048576 = false := by decide

private theorem packedFirst03Second24 : packedCompletes 34 6 25 [24, 3] 2097152 = false := by decide

private theorem packedFirst03Second25 : packedCompletes 34 6 26 [25, 3] 4194304 = false := by decide

private theorem packedFirst03Second26 : packedCompletes 34 6 27 [26, 3] 8388608 = false := by decide

private theorem packedFirst03Second27 : packedCompletes 34 6 28 [27, 3] 16777216 = false := by decide

private theorem packedFirst03Second28 : packedCompletes 34 6 29 [28, 3] 33554432 = false := by decide

private theorem packedFirst03 : packedCompletes 34 7 4 [3] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 4 (34 + 1 - (4 + 6)) = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst03Second04, packedFirst03Second05, packedFirst03Second06, packedFirst03Second07, packedFirst03Second08, packedFirst03Second09, packedFirst03Second10, packedFirst03Second11, packedFirst03Second12, packedFirst03Second13, packedFirst03Second14, packedFirst03Second15, packedFirst03Second16, packedFirst03Second17, packedFirst03Second18, packedFirst03Second19, packedFirst03Second20, packedFirst03Second21, packedFirst03Second22, packedFirst03Second23, packedFirst03Second24, packedFirst03Second25, packedFirst03Second26, packedFirst03Second27, packedFirst03Second28]

private theorem packedFirst04Second05 : packedCompletes 34 6 6 [5, 4] 2 = false := by decide

private theorem packedFirst04Second06 : packedCompletes 34 6 7 [6, 4] 4 = false := by decide

private theorem packedFirst04Second07 : packedCompletes 34 6 8 [7, 4] 8 = false := by decide

private theorem packedFirst04Second08 : packedCompletes 34 6 9 [8, 4] 16 = false := by decide

private theorem packedFirst04Second09 : packedCompletes 34 6 10 [9, 4] 32 = false := by decide

private theorem packedFirst04Second10 : packedCompletes 34 6 11 [10, 4] 64 = false := by decide

private theorem packedFirst04Second11 : packedCompletes 34 6 12 [11, 4] 128 = false := by decide

private theorem packedFirst04Second12 : packedCompletes 34 6 13 [12, 4] 256 = false := by decide

private theorem packedFirst04Second13 : packedCompletes 34 6 14 [13, 4] 512 = false := by decide

private theorem packedFirst04Second14 : packedCompletes 34 6 15 [14, 4] 1024 = false := by decide

private theorem packedFirst04Second15 : packedCompletes 34 6 16 [15, 4] 2048 = false := by decide

private theorem packedFirst04Second16 : packedCompletes 34 6 17 [16, 4] 4096 = false := by decide

private theorem packedFirst04Second17 : packedCompletes 34 6 18 [17, 4] 8192 = false := by decide

private theorem packedFirst04Second18 : packedCompletes 34 6 19 [18, 4] 16384 = false := by decide

private theorem packedFirst04Second19 : packedCompletes 34 6 20 [19, 4] 32768 = false := by decide

private theorem packedFirst04Second20 : packedCompletes 34 6 21 [20, 4] 65536 = false := by decide

private theorem packedFirst04Second21 : packedCompletes 34 6 22 [21, 4] 131072 = false := by decide

private theorem packedFirst04Second22 : packedCompletes 34 6 23 [22, 4] 262144 = false := by decide

private theorem packedFirst04Second23 : packedCompletes 34 6 24 [23, 4] 524288 = false := by decide

private theorem packedFirst04Second24 : packedCompletes 34 6 25 [24, 4] 1048576 = false := by decide

private theorem packedFirst04Second25 : packedCompletes 34 6 26 [25, 4] 2097152 = false := by decide

private theorem packedFirst04Second26 : packedCompletes 34 6 27 [26, 4] 4194304 = false := by decide

private theorem packedFirst04Second27 : packedCompletes 34 6 28 [27, 4] 8388608 = false := by decide

private theorem packedFirst04Second28 : packedCompletes 34 6 29 [28, 4] 16777216 = false := by decide

private theorem packedFirst04 : packedCompletes 34 7 5 [4] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 5 (34 + 1 - (5 + 6)) = [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst04Second05, packedFirst04Second06, packedFirst04Second07, packedFirst04Second08, packedFirst04Second09, packedFirst04Second10, packedFirst04Second11, packedFirst04Second12, packedFirst04Second13, packedFirst04Second14, packedFirst04Second15, packedFirst04Second16, packedFirst04Second17, packedFirst04Second18, packedFirst04Second19, packedFirst04Second20, packedFirst04Second21, packedFirst04Second22, packedFirst04Second23, packedFirst04Second24, packedFirst04Second25, packedFirst04Second26, packedFirst04Second27, packedFirst04Second28]

private theorem packedFirst05Second06 : packedCompletes 34 6 7 [6, 5] 2 = false := by decide

private theorem packedFirst05Second07 : packedCompletes 34 6 8 [7, 5] 4 = false := by decide

private theorem packedFirst05Second08 : packedCompletes 34 6 9 [8, 5] 8 = false := by decide

private theorem packedFirst05Second09 : packedCompletes 34 6 10 [9, 5] 16 = false := by decide

private theorem packedFirst05Second10 : packedCompletes 34 6 11 [10, 5] 32 = false := by decide

private theorem packedFirst05Second11 : packedCompletes 34 6 12 [11, 5] 64 = false := by decide

private theorem packedFirst05Second12 : packedCompletes 34 6 13 [12, 5] 128 = false := by decide

private theorem packedFirst05Second13 : packedCompletes 34 6 14 [13, 5] 256 = false := by decide

private theorem packedFirst05Second14 : packedCompletes 34 6 15 [14, 5] 512 = false := by decide

private theorem packedFirst05Second15 : packedCompletes 34 6 16 [15, 5] 1024 = false := by decide

private theorem packedFirst05Second16 : packedCompletes 34 6 17 [16, 5] 2048 = false := by decide

private theorem packedFirst05Second17 : packedCompletes 34 6 18 [17, 5] 4096 = false := by decide

private theorem packedFirst05Second18 : packedCompletes 34 6 19 [18, 5] 8192 = false := by decide

private theorem packedFirst05Second19 : packedCompletes 34 6 20 [19, 5] 16384 = false := by decide

private theorem packedFirst05Second20 : packedCompletes 34 6 21 [20, 5] 32768 = false := by decide

private theorem packedFirst05Second21 : packedCompletes 34 6 22 [21, 5] 65536 = false := by decide

private theorem packedFirst05Second22 : packedCompletes 34 6 23 [22, 5] 131072 = false := by decide

private theorem packedFirst05Second23 : packedCompletes 34 6 24 [23, 5] 262144 = false := by decide

private theorem packedFirst05Second24 : packedCompletes 34 6 25 [24, 5] 524288 = false := by decide

private theorem packedFirst05Second25 : packedCompletes 34 6 26 [25, 5] 1048576 = false := by decide

private theorem packedFirst05Second26 : packedCompletes 34 6 27 [26, 5] 2097152 = false := by decide

private theorem packedFirst05Second27 : packedCompletes 34 6 28 [27, 5] 4194304 = false := by decide

private theorem packedFirst05Second28 : packedCompletes 34 6 29 [28, 5] 8388608 = false := by decide

private theorem packedFirst05 : packedCompletes 34 7 6 [5] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 6 (34 + 1 - (6 + 6)) = [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst05Second06, packedFirst05Second07, packedFirst05Second08, packedFirst05Second09, packedFirst05Second10, packedFirst05Second11, packedFirst05Second12, packedFirst05Second13, packedFirst05Second14, packedFirst05Second15, packedFirst05Second16, packedFirst05Second17, packedFirst05Second18, packedFirst05Second19, packedFirst05Second20, packedFirst05Second21, packedFirst05Second22, packedFirst05Second23, packedFirst05Second24, packedFirst05Second25, packedFirst05Second26, packedFirst05Second27, packedFirst05Second28]

private theorem packedFirst06Second07 : packedCompletes 34 6 8 [7, 6] 2 = false := by decide

private theorem packedFirst06Second08 : packedCompletes 34 6 9 [8, 6] 4 = false := by decide

private theorem packedFirst06Second09 : packedCompletes 34 6 10 [9, 6] 8 = false := by decide

private theorem packedFirst06Second10 : packedCompletes 34 6 11 [10, 6] 16 = false := by decide

private theorem packedFirst06Second11 : packedCompletes 34 6 12 [11, 6] 32 = false := by decide

private theorem packedFirst06Second12 : packedCompletes 34 6 13 [12, 6] 64 = false := by decide

private theorem packedFirst06Second13 : packedCompletes 34 6 14 [13, 6] 128 = false := by decide

private theorem packedFirst06Second14 : packedCompletes 34 6 15 [14, 6] 256 = false := by decide

private theorem packedFirst06Second15 : packedCompletes 34 6 16 [15, 6] 512 = false := by decide

private theorem packedFirst06Second16 : packedCompletes 34 6 17 [16, 6] 1024 = false := by decide

private theorem packedFirst06Second17 : packedCompletes 34 6 18 [17, 6] 2048 = false := by decide

private theorem packedFirst06Second18 : packedCompletes 34 6 19 [18, 6] 4096 = false := by decide

private theorem packedFirst06Second19 : packedCompletes 34 6 20 [19, 6] 8192 = false := by decide

private theorem packedFirst06Second20 : packedCompletes 34 6 21 [20, 6] 16384 = false := by decide

private theorem packedFirst06Second21 : packedCompletes 34 6 22 [21, 6] 32768 = false := by decide

private theorem packedFirst06Second22 : packedCompletes 34 6 23 [22, 6] 65536 = false := by decide

private theorem packedFirst06Second23 : packedCompletes 34 6 24 [23, 6] 131072 = false := by decide

private theorem packedFirst06Second24 : packedCompletes 34 6 25 [24, 6] 262144 = false := by decide

private theorem packedFirst06Second25 : packedCompletes 34 6 26 [25, 6] 524288 = false := by decide

private theorem packedFirst06Second26 : packedCompletes 34 6 27 [26, 6] 1048576 = false := by decide

private theorem packedFirst06Second27 : packedCompletes 34 6 28 [27, 6] 2097152 = false := by decide

private theorem packedFirst06Second28 : packedCompletes 34 6 29 [28, 6] 4194304 = false := by decide

private theorem packedFirst06 : packedCompletes 34 7 7 [6] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 7 (34 + 1 - (7 + 6)) = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst06Second07, packedFirst06Second08, packedFirst06Second09, packedFirst06Second10, packedFirst06Second11, packedFirst06Second12, packedFirst06Second13, packedFirst06Second14, packedFirst06Second15, packedFirst06Second16, packedFirst06Second17, packedFirst06Second18, packedFirst06Second19, packedFirst06Second20, packedFirst06Second21, packedFirst06Second22, packedFirst06Second23, packedFirst06Second24, packedFirst06Second25, packedFirst06Second26, packedFirst06Second27, packedFirst06Second28]

private theorem packedFirst07Second08 : packedCompletes 34 6 9 [8, 7] 2 = false := by decide

private theorem packedFirst07Second09 : packedCompletes 34 6 10 [9, 7] 4 = false := by decide

private theorem packedFirst07Second10 : packedCompletes 34 6 11 [10, 7] 8 = false := by decide

private theorem packedFirst07Second11 : packedCompletes 34 6 12 [11, 7] 16 = false := by decide

private theorem packedFirst07Second12 : packedCompletes 34 6 13 [12, 7] 32 = false := by decide

private theorem packedFirst07Second13 : packedCompletes 34 6 14 [13, 7] 64 = false := by decide

private theorem packedFirst07Second14 : packedCompletes 34 6 15 [14, 7] 128 = false := by decide

private theorem packedFirst07Second15 : packedCompletes 34 6 16 [15, 7] 256 = false := by decide

private theorem packedFirst07Second16 : packedCompletes 34 6 17 [16, 7] 512 = false := by decide

private theorem packedFirst07Second17 : packedCompletes 34 6 18 [17, 7] 1024 = false := by decide

private theorem packedFirst07Second18 : packedCompletes 34 6 19 [18, 7] 2048 = false := by decide

private theorem packedFirst07Second19 : packedCompletes 34 6 20 [19, 7] 4096 = false := by decide

private theorem packedFirst07Second20 : packedCompletes 34 6 21 [20, 7] 8192 = false := by decide

private theorem packedFirst07Second21 : packedCompletes 34 6 22 [21, 7] 16384 = false := by decide

private theorem packedFirst07Second22 : packedCompletes 34 6 23 [22, 7] 32768 = false := by decide

private theorem packedFirst07Second23 : packedCompletes 34 6 24 [23, 7] 65536 = false := by decide

private theorem packedFirst07Second24 : packedCompletes 34 6 25 [24, 7] 131072 = false := by decide

private theorem packedFirst07Second25 : packedCompletes 34 6 26 [25, 7] 262144 = false := by decide

private theorem packedFirst07Second26 : packedCompletes 34 6 27 [26, 7] 524288 = false := by decide

private theorem packedFirst07Second27 : packedCompletes 34 6 28 [27, 7] 1048576 = false := by decide

private theorem packedFirst07Second28 : packedCompletes 34 6 29 [28, 7] 2097152 = false := by decide

private theorem packedFirst07 : packedCompletes 34 7 8 [7] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 8 (34 + 1 - (8 + 6)) = [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst07Second08, packedFirst07Second09, packedFirst07Second10, packedFirst07Second11, packedFirst07Second12, packedFirst07Second13, packedFirst07Second14, packedFirst07Second15, packedFirst07Second16, packedFirst07Second17, packedFirst07Second18, packedFirst07Second19, packedFirst07Second20, packedFirst07Second21, packedFirst07Second22, packedFirst07Second23, packedFirst07Second24, packedFirst07Second25, packedFirst07Second26, packedFirst07Second27, packedFirst07Second28]

private theorem packedFirst08Second09 : packedCompletes 34 6 10 [9, 8] 2 = false := by decide

private theorem packedFirst08Second10 : packedCompletes 34 6 11 [10, 8] 4 = false := by decide

private theorem packedFirst08Second11 : packedCompletes 34 6 12 [11, 8] 8 = false := by decide

private theorem packedFirst08Second12 : packedCompletes 34 6 13 [12, 8] 16 = false := by decide

private theorem packedFirst08Second13 : packedCompletes 34 6 14 [13, 8] 32 = false := by decide

private theorem packedFirst08Second14 : packedCompletes 34 6 15 [14, 8] 64 = false := by decide

private theorem packedFirst08Second15 : packedCompletes 34 6 16 [15, 8] 128 = false := by decide

private theorem packedFirst08Second16 : packedCompletes 34 6 17 [16, 8] 256 = false := by decide

private theorem packedFirst08Second17 : packedCompletes 34 6 18 [17, 8] 512 = false := by decide

private theorem packedFirst08Second18 : packedCompletes 34 6 19 [18, 8] 1024 = false := by decide

private theorem packedFirst08Second19 : packedCompletes 34 6 20 [19, 8] 2048 = false := by decide

private theorem packedFirst08Second20 : packedCompletes 34 6 21 [20, 8] 4096 = false := by decide

private theorem packedFirst08Second21 : packedCompletes 34 6 22 [21, 8] 8192 = false := by decide

private theorem packedFirst08Second22 : packedCompletes 34 6 23 [22, 8] 16384 = false := by decide

private theorem packedFirst08Second23 : packedCompletes 34 6 24 [23, 8] 32768 = false := by decide

private theorem packedFirst08Second24 : packedCompletes 34 6 25 [24, 8] 65536 = false := by decide

private theorem packedFirst08Second25 : packedCompletes 34 6 26 [25, 8] 131072 = false := by decide

private theorem packedFirst08Second26 : packedCompletes 34 6 27 [26, 8] 262144 = false := by decide

private theorem packedFirst08Second27 : packedCompletes 34 6 28 [27, 8] 524288 = false := by decide

private theorem packedFirst08Second28 : packedCompletes 34 6 29 [28, 8] 1048576 = false := by decide

private theorem packedFirst08 : packedCompletes 34 7 9 [8] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 9 (34 + 1 - (9 + 6)) = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst08Second09, packedFirst08Second10, packedFirst08Second11, packedFirst08Second12, packedFirst08Second13, packedFirst08Second14, packedFirst08Second15, packedFirst08Second16, packedFirst08Second17, packedFirst08Second18, packedFirst08Second19, packedFirst08Second20, packedFirst08Second21, packedFirst08Second22, packedFirst08Second23, packedFirst08Second24, packedFirst08Second25, packedFirst08Second26, packedFirst08Second27, packedFirst08Second28]

private theorem packedFirst09Second10 : packedCompletes 34 6 11 [10, 9] 2 = false := by decide

private theorem packedFirst09Second11 : packedCompletes 34 6 12 [11, 9] 4 = false := by decide

private theorem packedFirst09Second12 : packedCompletes 34 6 13 [12, 9] 8 = false := by decide

private theorem packedFirst09Second13 : packedCompletes 34 6 14 [13, 9] 16 = false := by decide

private theorem packedFirst09Second14 : packedCompletes 34 6 15 [14, 9] 32 = false := by decide

private theorem packedFirst09Second15 : packedCompletes 34 6 16 [15, 9] 64 = false := by decide

private theorem packedFirst09Second16 : packedCompletes 34 6 17 [16, 9] 128 = false := by decide

private theorem packedFirst09Second17 : packedCompletes 34 6 18 [17, 9] 256 = false := by decide

private theorem packedFirst09Second18 : packedCompletes 34 6 19 [18, 9] 512 = false := by decide

private theorem packedFirst09Second19 : packedCompletes 34 6 20 [19, 9] 1024 = false := by decide

private theorem packedFirst09Second20 : packedCompletes 34 6 21 [20, 9] 2048 = false := by decide

private theorem packedFirst09Second21 : packedCompletes 34 6 22 [21, 9] 4096 = false := by decide

private theorem packedFirst09Second22 : packedCompletes 34 6 23 [22, 9] 8192 = false := by decide

private theorem packedFirst09Second23 : packedCompletes 34 6 24 [23, 9] 16384 = false := by decide

private theorem packedFirst09Second24 : packedCompletes 34 6 25 [24, 9] 32768 = false := by decide

private theorem packedFirst09Second25 : packedCompletes 34 6 26 [25, 9] 65536 = false := by decide

private theorem packedFirst09Second26 : packedCompletes 34 6 27 [26, 9] 131072 = false := by decide

private theorem packedFirst09Second27 : packedCompletes 34 6 28 [27, 9] 262144 = false := by decide

private theorem packedFirst09Second28 : packedCompletes 34 6 29 [28, 9] 524288 = false := by decide

private theorem packedFirst09 : packedCompletes 34 7 10 [9] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 10 (34 + 1 - (10 + 6)) = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst09Second10, packedFirst09Second11, packedFirst09Second12, packedFirst09Second13, packedFirst09Second14, packedFirst09Second15, packedFirst09Second16, packedFirst09Second17, packedFirst09Second18, packedFirst09Second19, packedFirst09Second20, packedFirst09Second21, packedFirst09Second22, packedFirst09Second23, packedFirst09Second24, packedFirst09Second25, packedFirst09Second26, packedFirst09Second27, packedFirst09Second28]

private theorem packedFirst10Second11 : packedCompletes 34 6 12 [11, 10] 2 = false := by decide

private theorem packedFirst10Second12 : packedCompletes 34 6 13 [12, 10] 4 = false := by decide

private theorem packedFirst10Second13 : packedCompletes 34 6 14 [13, 10] 8 = false := by decide

private theorem packedFirst10Second14 : packedCompletes 34 6 15 [14, 10] 16 = false := by decide

private theorem packedFirst10Second15 : packedCompletes 34 6 16 [15, 10] 32 = false := by decide

private theorem packedFirst10Second16 : packedCompletes 34 6 17 [16, 10] 64 = false := by decide

private theorem packedFirst10Second17 : packedCompletes 34 6 18 [17, 10] 128 = false := by decide

private theorem packedFirst10Second18 : packedCompletes 34 6 19 [18, 10] 256 = false := by decide

private theorem packedFirst10Second19 : packedCompletes 34 6 20 [19, 10] 512 = false := by decide

private theorem packedFirst10Second20 : packedCompletes 34 6 21 [20, 10] 1024 = false := by decide

private theorem packedFirst10Second21 : packedCompletes 34 6 22 [21, 10] 2048 = false := by decide

private theorem packedFirst10Second22 : packedCompletes 34 6 23 [22, 10] 4096 = false := by decide

private theorem packedFirst10Second23 : packedCompletes 34 6 24 [23, 10] 8192 = false := by decide

private theorem packedFirst10Second24 : packedCompletes 34 6 25 [24, 10] 16384 = false := by decide

private theorem packedFirst10Second25 : packedCompletes 34 6 26 [25, 10] 32768 = false := by decide

private theorem packedFirst10Second26 : packedCompletes 34 6 27 [26, 10] 65536 = false := by decide

private theorem packedFirst10Second27 : packedCompletes 34 6 28 [27, 10] 131072 = false := by decide

private theorem packedFirst10Second28 : packedCompletes 34 6 29 [28, 10] 262144 = false := by decide

private theorem packedFirst10 : packedCompletes 34 7 11 [10] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 11 (34 + 1 - (11 + 6)) = [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst10Second11, packedFirst10Second12, packedFirst10Second13, packedFirst10Second14, packedFirst10Second15, packedFirst10Second16, packedFirst10Second17, packedFirst10Second18, packedFirst10Second19, packedFirst10Second20, packedFirst10Second21, packedFirst10Second22, packedFirst10Second23, packedFirst10Second24, packedFirst10Second25, packedFirst10Second26, packedFirst10Second27, packedFirst10Second28]

private theorem packedFirst11Second12 : packedCompletes 34 6 13 [12, 11] 2 = false := by decide

private theorem packedFirst11Second13 : packedCompletes 34 6 14 [13, 11] 4 = false := by decide

private theorem packedFirst11Second14 : packedCompletes 34 6 15 [14, 11] 8 = false := by decide

private theorem packedFirst11Second15 : packedCompletes 34 6 16 [15, 11] 16 = false := by decide

private theorem packedFirst11Second16 : packedCompletes 34 6 17 [16, 11] 32 = false := by decide

private theorem packedFirst11Second17 : packedCompletes 34 6 18 [17, 11] 64 = false := by decide

private theorem packedFirst11Second18 : packedCompletes 34 6 19 [18, 11] 128 = false := by decide

private theorem packedFirst11Second19 : packedCompletes 34 6 20 [19, 11] 256 = false := by decide

private theorem packedFirst11Second20 : packedCompletes 34 6 21 [20, 11] 512 = false := by decide

private theorem packedFirst11Second21 : packedCompletes 34 6 22 [21, 11] 1024 = false := by decide

private theorem packedFirst11Second22 : packedCompletes 34 6 23 [22, 11] 2048 = false := by decide

private theorem packedFirst11Second23 : packedCompletes 34 6 24 [23, 11] 4096 = false := by decide

private theorem packedFirst11Second24 : packedCompletes 34 6 25 [24, 11] 8192 = false := by decide

private theorem packedFirst11Second25 : packedCompletes 34 6 26 [25, 11] 16384 = false := by decide

private theorem packedFirst11Second26 : packedCompletes 34 6 27 [26, 11] 32768 = false := by decide

private theorem packedFirst11Second27 : packedCompletes 34 6 28 [27, 11] 65536 = false := by decide

private theorem packedFirst11Second28 : packedCompletes 34 6 29 [28, 11] 131072 = false := by decide

private theorem packedFirst11 : packedCompletes 34 7 12 [11] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 12 (34 + 1 - (12 + 6)) = [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst11Second12, packedFirst11Second13, packedFirst11Second14, packedFirst11Second15, packedFirst11Second16, packedFirst11Second17, packedFirst11Second18, packedFirst11Second19, packedFirst11Second20, packedFirst11Second21, packedFirst11Second22, packedFirst11Second23, packedFirst11Second24, packedFirst11Second25, packedFirst11Second26, packedFirst11Second27, packedFirst11Second28]

private theorem packedFirst12Second13 : packedCompletes 34 6 14 [13, 12] 2 = false := by decide

private theorem packedFirst12Second14 : packedCompletes 34 6 15 [14, 12] 4 = false := by decide

private theorem packedFirst12Second15 : packedCompletes 34 6 16 [15, 12] 8 = false := by decide

private theorem packedFirst12Second16 : packedCompletes 34 6 17 [16, 12] 16 = false := by decide

private theorem packedFirst12Second17 : packedCompletes 34 6 18 [17, 12] 32 = false := by decide

private theorem packedFirst12Second18 : packedCompletes 34 6 19 [18, 12] 64 = false := by decide

private theorem packedFirst12Second19 : packedCompletes 34 6 20 [19, 12] 128 = false := by decide

private theorem packedFirst12Second20 : packedCompletes 34 6 21 [20, 12] 256 = false := by decide

private theorem packedFirst12Second21 : packedCompletes 34 6 22 [21, 12] 512 = false := by decide

private theorem packedFirst12Second22 : packedCompletes 34 6 23 [22, 12] 1024 = false := by decide

private theorem packedFirst12Second23 : packedCompletes 34 6 24 [23, 12] 2048 = false := by decide

private theorem packedFirst12Second24 : packedCompletes 34 6 25 [24, 12] 4096 = false := by decide

private theorem packedFirst12Second25 : packedCompletes 34 6 26 [25, 12] 8192 = false := by decide

private theorem packedFirst12Second26 : packedCompletes 34 6 27 [26, 12] 16384 = false := by decide

private theorem packedFirst12Second27 : packedCompletes 34 6 28 [27, 12] 32768 = false := by decide

private theorem packedFirst12Second28 : packedCompletes 34 6 29 [28, 12] 65536 = false := by decide

private theorem packedFirst12 : packedCompletes 34 7 13 [12] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 13 (34 + 1 - (13 + 6)) = [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst12Second13, packedFirst12Second14, packedFirst12Second15, packedFirst12Second16, packedFirst12Second17, packedFirst12Second18, packedFirst12Second19, packedFirst12Second20, packedFirst12Second21, packedFirst12Second22, packedFirst12Second23, packedFirst12Second24, packedFirst12Second25, packedFirst12Second26, packedFirst12Second27, packedFirst12Second28]

private theorem packedFirst13Second14 : packedCompletes 34 6 15 [14, 13] 2 = false := by decide

private theorem packedFirst13Second15 : packedCompletes 34 6 16 [15, 13] 4 = false := by decide

private theorem packedFirst13Second16 : packedCompletes 34 6 17 [16, 13] 8 = false := by decide

private theorem packedFirst13Second17 : packedCompletes 34 6 18 [17, 13] 16 = false := by decide

private theorem packedFirst13Second18 : packedCompletes 34 6 19 [18, 13] 32 = false := by decide

private theorem packedFirst13Second19 : packedCompletes 34 6 20 [19, 13] 64 = false := by decide

private theorem packedFirst13Second20 : packedCompletes 34 6 21 [20, 13] 128 = false := by decide

private theorem packedFirst13Second21 : packedCompletes 34 6 22 [21, 13] 256 = false := by decide

private theorem packedFirst13Second22 : packedCompletes 34 6 23 [22, 13] 512 = false := by decide

private theorem packedFirst13Second23 : packedCompletes 34 6 24 [23, 13] 1024 = false := by decide

private theorem packedFirst13Second24 : packedCompletes 34 6 25 [24, 13] 2048 = false := by decide

private theorem packedFirst13Second25 : packedCompletes 34 6 26 [25, 13] 4096 = false := by decide

private theorem packedFirst13Second26 : packedCompletes 34 6 27 [26, 13] 8192 = false := by decide

private theorem packedFirst13Second27 : packedCompletes 34 6 28 [27, 13] 16384 = false := by decide

private theorem packedFirst13Second28 : packedCompletes 34 6 29 [28, 13] 32768 = false := by decide

private theorem packedFirst13 : packedCompletes 34 7 14 [13] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 14 (34 + 1 - (14 + 6)) = [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst13Second14, packedFirst13Second15, packedFirst13Second16, packedFirst13Second17, packedFirst13Second18, packedFirst13Second19, packedFirst13Second20, packedFirst13Second21, packedFirst13Second22, packedFirst13Second23, packedFirst13Second24, packedFirst13Second25, packedFirst13Second26, packedFirst13Second27, packedFirst13Second28]

private theorem packedFirst14Second15 : packedCompletes 34 6 16 [15, 14] 2 = false := by decide

private theorem packedFirst14Second16 : packedCompletes 34 6 17 [16, 14] 4 = false := by decide

private theorem packedFirst14Second17 : packedCompletes 34 6 18 [17, 14] 8 = false := by decide

private theorem packedFirst14Second18 : packedCompletes 34 6 19 [18, 14] 16 = false := by decide

private theorem packedFirst14Second19 : packedCompletes 34 6 20 [19, 14] 32 = false := by decide

private theorem packedFirst14Second20 : packedCompletes 34 6 21 [20, 14] 64 = false := by decide

private theorem packedFirst14Second21 : packedCompletes 34 6 22 [21, 14] 128 = false := by decide

private theorem packedFirst14Second22 : packedCompletes 34 6 23 [22, 14] 256 = false := by decide

private theorem packedFirst14Second23 : packedCompletes 34 6 24 [23, 14] 512 = false := by decide

private theorem packedFirst14Second24 : packedCompletes 34 6 25 [24, 14] 1024 = false := by decide

private theorem packedFirst14Second25 : packedCompletes 34 6 26 [25, 14] 2048 = false := by decide

private theorem packedFirst14Second26 : packedCompletes 34 6 27 [26, 14] 4096 = false := by decide

private theorem packedFirst14Second27 : packedCompletes 34 6 28 [27, 14] 8192 = false := by decide

private theorem packedFirst14Second28 : packedCompletes 34 6 29 [28, 14] 16384 = false := by decide

private theorem packedFirst14 : packedCompletes 34 7 15 [14] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 15 (34 + 1 - (15 + 6)) = [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst14Second15, packedFirst14Second16, packedFirst14Second17, packedFirst14Second18, packedFirst14Second19, packedFirst14Second20, packedFirst14Second21, packedFirst14Second22, packedFirst14Second23, packedFirst14Second24, packedFirst14Second25, packedFirst14Second26, packedFirst14Second27, packedFirst14Second28]

private theorem packedFirst15Second16 : packedCompletes 34 6 17 [16, 15] 2 = false := by decide

private theorem packedFirst15Second17 : packedCompletes 34 6 18 [17, 15] 4 = false := by decide

private theorem packedFirst15Second18 : packedCompletes 34 6 19 [18, 15] 8 = false := by decide

private theorem packedFirst15Second19 : packedCompletes 34 6 20 [19, 15] 16 = false := by decide

private theorem packedFirst15Second20 : packedCompletes 34 6 21 [20, 15] 32 = false := by decide

private theorem packedFirst15Second21 : packedCompletes 34 6 22 [21, 15] 64 = false := by decide

private theorem packedFirst15Second22 : packedCompletes 34 6 23 [22, 15] 128 = false := by decide

private theorem packedFirst15Second23 : packedCompletes 34 6 24 [23, 15] 256 = false := by decide

private theorem packedFirst15Second24 : packedCompletes 34 6 25 [24, 15] 512 = false := by decide

private theorem packedFirst15Second25 : packedCompletes 34 6 26 [25, 15] 1024 = false := by decide

private theorem packedFirst15Second26 : packedCompletes 34 6 27 [26, 15] 2048 = false := by decide

private theorem packedFirst15Second27 : packedCompletes 34 6 28 [27, 15] 4096 = false := by decide

private theorem packedFirst15Second28 : packedCompletes 34 6 29 [28, 15] 8192 = false := by decide

private theorem packedFirst15 : packedCompletes 34 7 16 [15] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 16 (34 + 1 - (16 + 6)) = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst15Second16, packedFirst15Second17, packedFirst15Second18, packedFirst15Second19, packedFirst15Second20, packedFirst15Second21, packedFirst15Second22, packedFirst15Second23, packedFirst15Second24, packedFirst15Second25, packedFirst15Second26, packedFirst15Second27, packedFirst15Second28]

private theorem packedFirst16Second17 : packedCompletes 34 6 18 [17, 16] 2 = false := by decide

private theorem packedFirst16Second18 : packedCompletes 34 6 19 [18, 16] 4 = false := by decide

private theorem packedFirst16Second19 : packedCompletes 34 6 20 [19, 16] 8 = false := by decide

private theorem packedFirst16Second20 : packedCompletes 34 6 21 [20, 16] 16 = false := by decide

private theorem packedFirst16Second21 : packedCompletes 34 6 22 [21, 16] 32 = false := by decide

private theorem packedFirst16Second22 : packedCompletes 34 6 23 [22, 16] 64 = false := by decide

private theorem packedFirst16Second23 : packedCompletes 34 6 24 [23, 16] 128 = false := by decide

private theorem packedFirst16Second24 : packedCompletes 34 6 25 [24, 16] 256 = false := by decide

private theorem packedFirst16Second25 : packedCompletes 34 6 26 [25, 16] 512 = false := by decide

private theorem packedFirst16Second26 : packedCompletes 34 6 27 [26, 16] 1024 = false := by decide

private theorem packedFirst16Second27 : packedCompletes 34 6 28 [27, 16] 2048 = false := by decide

private theorem packedFirst16Second28 : packedCompletes 34 6 29 [28, 16] 4096 = false := by decide

private theorem packedFirst16 : packedCompletes 34 7 17 [16] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 17 (34 + 1 - (17 + 6)) = [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst16Second17, packedFirst16Second18, packedFirst16Second19, packedFirst16Second20, packedFirst16Second21, packedFirst16Second22, packedFirst16Second23, packedFirst16Second24, packedFirst16Second25, packedFirst16Second26, packedFirst16Second27, packedFirst16Second28]

private theorem packedFirst17Second18 : packedCompletes 34 6 19 [18, 17] 2 = false := by decide

private theorem packedFirst17Second19 : packedCompletes 34 6 20 [19, 17] 4 = false := by decide

private theorem packedFirst17Second20 : packedCompletes 34 6 21 [20, 17] 8 = false := by decide

private theorem packedFirst17Second21 : packedCompletes 34 6 22 [21, 17] 16 = false := by decide

private theorem packedFirst17Second22 : packedCompletes 34 6 23 [22, 17] 32 = false := by decide

private theorem packedFirst17Second23 : packedCompletes 34 6 24 [23, 17] 64 = false := by decide

private theorem packedFirst17Second24 : packedCompletes 34 6 25 [24, 17] 128 = false := by decide

private theorem packedFirst17Second25 : packedCompletes 34 6 26 [25, 17] 256 = false := by decide

private theorem packedFirst17Second26 : packedCompletes 34 6 27 [26, 17] 512 = false := by decide

private theorem packedFirst17Second27 : packedCompletes 34 6 28 [27, 17] 1024 = false := by decide

private theorem packedFirst17Second28 : packedCompletes 34 6 29 [28, 17] 2048 = false := by decide

private theorem packedFirst17 : packedCompletes 34 7 18 [17] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 18 (34 + 1 - (18 + 6)) = [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst17Second18, packedFirst17Second19, packedFirst17Second20, packedFirst17Second21, packedFirst17Second22, packedFirst17Second23, packedFirst17Second24, packedFirst17Second25, packedFirst17Second26, packedFirst17Second27, packedFirst17Second28]

private theorem packedFirst18Second19 : packedCompletes 34 6 20 [19, 18] 2 = false := by decide

private theorem packedFirst18Second20 : packedCompletes 34 6 21 [20, 18] 4 = false := by decide

private theorem packedFirst18Second21 : packedCompletes 34 6 22 [21, 18] 8 = false := by decide

private theorem packedFirst18Second22 : packedCompletes 34 6 23 [22, 18] 16 = false := by decide

private theorem packedFirst18Second23 : packedCompletes 34 6 24 [23, 18] 32 = false := by decide

private theorem packedFirst18Second24 : packedCompletes 34 6 25 [24, 18] 64 = false := by decide

private theorem packedFirst18Second25 : packedCompletes 34 6 26 [25, 18] 128 = false := by decide

private theorem packedFirst18Second26 : packedCompletes 34 6 27 [26, 18] 256 = false := by decide

private theorem packedFirst18Second27 : packedCompletes 34 6 28 [27, 18] 512 = false := by decide

private theorem packedFirst18Second28 : packedCompletes 34 6 29 [28, 18] 1024 = false := by decide

private theorem packedFirst18 : packedCompletes 34 7 19 [18] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 19 (34 + 1 - (19 + 6)) = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst18Second19, packedFirst18Second20, packedFirst18Second21, packedFirst18Second22, packedFirst18Second23, packedFirst18Second24, packedFirst18Second25, packedFirst18Second26, packedFirst18Second27, packedFirst18Second28]

private theorem packedFirst19Second20 : packedCompletes 34 6 21 [20, 19] 2 = false := by decide

private theorem packedFirst19Second21 : packedCompletes 34 6 22 [21, 19] 4 = false := by decide

private theorem packedFirst19Second22 : packedCompletes 34 6 23 [22, 19] 8 = false := by decide

private theorem packedFirst19Second23 : packedCompletes 34 6 24 [23, 19] 16 = false := by decide

private theorem packedFirst19Second24 : packedCompletes 34 6 25 [24, 19] 32 = false := by decide

private theorem packedFirst19Second25 : packedCompletes 34 6 26 [25, 19] 64 = false := by decide

private theorem packedFirst19Second26 : packedCompletes 34 6 27 [26, 19] 128 = false := by decide

private theorem packedFirst19Second27 : packedCompletes 34 6 28 [27, 19] 256 = false := by decide

private theorem packedFirst19Second28 : packedCompletes 34 6 29 [28, 19] 512 = false := by decide

private theorem packedFirst19 : packedCompletes 34 7 20 [19] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 20 (34 + 1 - (20 + 6)) = [20, 21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst19Second20, packedFirst19Second21, packedFirst19Second22, packedFirst19Second23, packedFirst19Second24, packedFirst19Second25, packedFirst19Second26, packedFirst19Second27, packedFirst19Second28]

private theorem packedFirst20Second21 : packedCompletes 34 6 22 [21, 20] 2 = false := by decide

private theorem packedFirst20Second22 : packedCompletes 34 6 23 [22, 20] 4 = false := by decide

private theorem packedFirst20Second23 : packedCompletes 34 6 24 [23, 20] 8 = false := by decide

private theorem packedFirst20Second24 : packedCompletes 34 6 25 [24, 20] 16 = false := by decide

private theorem packedFirst20Second25 : packedCompletes 34 6 26 [25, 20] 32 = false := by decide

private theorem packedFirst20Second26 : packedCompletes 34 6 27 [26, 20] 64 = false := by decide

private theorem packedFirst20Second27 : packedCompletes 34 6 28 [27, 20] 128 = false := by decide

private theorem packedFirst20Second28 : packedCompletes 34 6 29 [28, 20] 256 = false := by decide

private theorem packedFirst20 : packedCompletes 34 7 21 [20] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 21 (34 + 1 - (21 + 6)) = [21, 22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst20Second21, packedFirst20Second22, packedFirst20Second23, packedFirst20Second24, packedFirst20Second25, packedFirst20Second26, packedFirst20Second27, packedFirst20Second28]

private theorem packedFirst21Second22 : packedCompletes 34 6 23 [22, 21] 2 = false := by decide

private theorem packedFirst21Second23 : packedCompletes 34 6 24 [23, 21] 4 = false := by decide

private theorem packedFirst21Second24 : packedCompletes 34 6 25 [24, 21] 8 = false := by decide

private theorem packedFirst21Second25 : packedCompletes 34 6 26 [25, 21] 16 = false := by decide

private theorem packedFirst21Second26 : packedCompletes 34 6 27 [26, 21] 32 = false := by decide

private theorem packedFirst21Second27 : packedCompletes 34 6 28 [27, 21] 64 = false := by decide

private theorem packedFirst21Second28 : packedCompletes 34 6 29 [28, 21] 128 = false := by decide

private theorem packedFirst21 : packedCompletes 34 7 22 [21] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 22 (34 + 1 - (22 + 6)) = [22, 23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst21Second22, packedFirst21Second23, packedFirst21Second24, packedFirst21Second25, packedFirst21Second26, packedFirst21Second27, packedFirst21Second28]

private theorem packedFirst22Second23 : packedCompletes 34 6 24 [23, 22] 2 = false := by decide

private theorem packedFirst22Second24 : packedCompletes 34 6 25 [24, 22] 4 = false := by decide

private theorem packedFirst22Second25 : packedCompletes 34 6 26 [25, 22] 8 = false := by decide

private theorem packedFirst22Second26 : packedCompletes 34 6 27 [26, 22] 16 = false := by decide

private theorem packedFirst22Second27 : packedCompletes 34 6 28 [27, 22] 32 = false := by decide

private theorem packedFirst22Second28 : packedCompletes 34 6 29 [28, 22] 64 = false := by decide

private theorem packedFirst22 : packedCompletes 34 7 23 [22] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 23 (34 + 1 - (23 + 6)) = [23, 24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst22Second23, packedFirst22Second24, packedFirst22Second25, packedFirst22Second26, packedFirst22Second27, packedFirst22Second28]

private theorem packedFirst23Second24 : packedCompletes 34 6 25 [24, 23] 2 = false := by decide

private theorem packedFirst23Second25 : packedCompletes 34 6 26 [25, 23] 4 = false := by decide

private theorem packedFirst23Second26 : packedCompletes 34 6 27 [26, 23] 8 = false := by decide

private theorem packedFirst23Second27 : packedCompletes 34 6 28 [27, 23] 16 = false := by decide

private theorem packedFirst23Second28 : packedCompletes 34 6 29 [28, 23] 32 = false := by decide

private theorem packedFirst23 : packedCompletes 34 7 24 [23] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 24 (34 + 1 - (24 + 6)) = [24, 25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst23Second24, packedFirst23Second25, packedFirst23Second26, packedFirst23Second27, packedFirst23Second28]

private theorem packedFirst24Second25 : packedCompletes 34 6 26 [25, 24] 2 = false := by decide

private theorem packedFirst24Second26 : packedCompletes 34 6 27 [26, 24] 4 = false := by decide

private theorem packedFirst24Second27 : packedCompletes 34 6 28 [27, 24] 8 = false := by decide

private theorem packedFirst24Second28 : packedCompletes 34 6 29 [28, 24] 16 = false := by decide

private theorem packedFirst24 : packedCompletes 34 7 25 [24] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 25 (34 + 1 - (25 + 6)) = [25, 26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst24Second25, packedFirst24Second26, packedFirst24Second27, packedFirst24Second28]

private theorem packedFirst25Second26 : packedCompletes 34 6 27 [26, 25] 2 = false := by decide

private theorem packedFirst25Second27 : packedCompletes 34 6 28 [27, 25] 4 = false := by decide

private theorem packedFirst25Second28 : packedCompletes 34 6 29 [28, 25] 8 = false := by decide

private theorem packedFirst25 : packedCompletes 34 7 26 [25] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 26 (34 + 1 - (26 + 6)) = [26, 27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst25Second26, packedFirst25Second27, packedFirst25Second28]

private theorem packedFirst26Second27 : packedCompletes 34 6 28 [27, 26] 2 = false := by decide

private theorem packedFirst26Second28 : packedCompletes 34 6 29 [28, 26] 4 = false := by decide

private theorem packedFirst26 : packedCompletes 34 7 27 [26] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 27 (34 + 1 - (27 + 6)) = [27, 28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst26Second27, packedFirst26Second28]

private theorem packedFirst27Second28 : packedCompletes 34 6 29 [28, 27] 2 = false := by decide

private theorem packedFirst27 : packedCompletes 34 7 28 [27] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 28 (34 + 1 - (28 + 6)) = [28] := by decide
  rw [hr]
  simp [differenceMask, packedFirst27Second28]

private theorem packed_no_completion_34 : packedCompletes 34 8 1 [] 0 = false := by
  rw [packedCompletes]
  have hr : List.range' 1 (34 + 1 - (1 + 7)) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide
  rw [hr]
  simp [differenceMask, packedFirst01, packedFirst02, packedFirst03, packedFirst04, packedFirst05, packedFirst06, packedFirst07, packedFirst08, packedFirst09, packedFirst10, packedFirst11, packedFirst12, packedFirst13, packedFirst14, packedFirst15, packedFirst16, packedFirst17, packedFirst18, packedFirst19, packedFirst20, packedFirst21, packedFirst22, packedFirst23, packedFirst24, packedFirst25, packedFirst26, packedFirst27]

end NumericCertificate

theorem no_completion_34 : completes 34 8 1 [] [] = false := by
  rw [← packed_agrees]
  exact packed_no_completion_34

#print axioms packed_agrees
#print axioms no_completion_34

end W65.OptimalEight

namespace W65.OptimalEight

/-- Every Sidon completion survives the search. The remaining marks are taken in
increasing order. Each recorded difference comes from two previously chosen marks. -/
theorem completes_of_sidon (S : Finset Nat) (hS : IsSidon (S : Set Nat))
    (bound fuel first : Nat) (marks used : List Nat) (avail : Finset Nat)
    (hm : ∀ a ∈ marks, a ∈ S ∧ a < first)
    (hu : ∀ d ∈ used, ∃ a ∈ marks, ∃ b ∈ marks, b < a ∧ d = a - b)
    (ha : ∀ a ∈ avail, a ∈ S ∧ first ≤ a ∧ a ≤ bound)
    (hc : fuel ≤ avail.card) : completes bound fuel first marks used = true := by
  change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b) at hS
  induction fuel generalizing first marks used avail with
  | zero => rfl
  | succ n ih =>
    have hne : avail.Nonempty := Finset.card_pos.mp (by omega)
    let x := avail.min' hne
    have hx : x ∈ avail := Finset.min'_mem _ _
    obtain ⟨hxs, hfirst, hbound⟩ := ha x hx
    have hsmall (y : Nat) (hy : y ∈ avail.erase x) : x < y := by
      obtain ⟨hne', hy'⟩ := Finset.mem_erase.mp hy
      have := Finset.min'_le avail y hy'
      change x ≤ y at this
      omega
    have hrest : n ≤ (avail.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    have hsubset : avail.erase x ⊆ Finset.Icc (x+1) bound := by
      intro y hy
      exact Finset.mem_Icc.mpr ⟨hsmall y hy, (ha y (Finset.mem_erase.mp hy).2).2.2⟩
    have hroom := Finset.card_le_card hsubset
    rw [Nat.card_Icc] at hroom
    rw [completes]
    apply List.any_eq_true.mpr
    refine ⟨x, List.mem_range'.mpr ⟨x-first, by omega, by simp only [Nat.one_mul]; omega⟩, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro a ha'
      obtain ⟨has, hale⟩ := hm a ha'
      have hnot : x-a ∉ used := by
        intro hd
        obtain ⟨p, hp, q, hq, hqp, heq⟩ := hu (x-a) hd
        obtain ⟨hps, hple⟩ := hm p hp
        obtain ⟨hqs, _⟩ := hm q hq
        have heq' : x + q = p + a := by omega
        rcases hS x hxs p hps q hqs a has heq' with h | h <;> omega
      cases h : used.contains (x-a) with
      | false => rfl
      | true => exact False.elim (hnot (List.contains_iff_mem.mp h))
    · apply ih (avail := avail.erase x)
      · intro a h
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨hxs, by omega⟩
        · obtain ⟨hmem, hlt⟩ := hm a h'
          exact ⟨hmem, by omega⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨a, ham, heq⟩ := List.mem_map.mp hd
          refine ⟨x, by simp, a, List.mem_cons_of_mem _ ham, ?_, heq.symm⟩
          have := (hm a ham).2
          omega
        · obtain ⟨a, ham, b, hbm, hlt, e⟩ := hu d hd
          exact ⟨a, List.mem_cons_of_mem _ ham, b, List.mem_cons_of_mem _ hbm, hlt, e⟩
      · intro a h
        obtain ⟨hs, _, htop⟩ := ha a (Finset.mem_erase.mp h).2
        exact ⟨hs, hsmall a h, htop⟩
      · exact hrest

theorem h34_le_seven : Erdos30.h 34 ≤ 7 := by
  classical
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S h
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp h
  have hsub := Finset.mem_powerset.mp hi
  by_contra! hc
  have ht := completes_of_sidon S hs 34 8 1 [] [] S (by simp) (by simp)
    (by intro a ha; exact ⟨ha, Finset.mem_Icc.mp (hsub ha)⟩) (by omega)
  rw [no_completion_34] at ht
  contradiction

def sevenMarks : Finset Nat := {1,2,5,10,16,23,33}
def eightMarks : Finset Nat := {1,2,5,10,16,23,33,35}

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem h34_eq_seven : Erdos30.h 34 = 7 := by
  apply Nat.le_antisymm h34_le_seven
  have hc : sevenMarks.card = 7 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ sevenMarks, ∀ b ∈ sevenMarks, ∀ c ∈ sevenMarks, ∀ d ∈ sevenMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

theorem eight_le_h35 : 8 ≤ Erdos30.h 35 := by
  have hc : eightMarks.card = 8 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ eightMarks, ∀ b ∈ eightMarks, ∀ c ∈ eightMarks, ∀ d ∈ eightMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

#print axioms completes_of_sidon
#print axioms h34_le_seven
#print axioms h34_eq_seven
#print axioms eight_le_h35
end W65.OptimalEight
