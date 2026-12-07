prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Basic

namespace FleetHelpers.MarkedRelabelling

def allOf {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allOf p xs

def pop (n mask : Nat) : Nat :=
  ((List.range n).filter (fun i => ((1 <<< i) &&& mask) != 0)).length

def masks (n size : Nat) : List Nat := (List.range (1 <<< n)).filter (fun t => pop n t == size)

def baseShapes : List (Nat × Nat) := [(76,78078),(1100,81150),(1108,96747)]

def fromShape (g k : Nat) : List Nat :=
  let pairs := masks 6 2
  let triples := masks 6 3
  let old := ((triples.zip (List.range 20)).filter (fun t => ((1 <<< t.2) &&& k) != 0)).map (fun t => t.1 <<< 2)
  let link := ((pairs.zip (List.range 15)).filter (fun p => ((1 <<< p.2) &&& g) == 0)).map (fun p => p.1 <<< 2)
  old ++ link.map (fun p => p ||| 1) ++ link.map (fun p => p ||| 2)

def moved (rho : List Nat) (mask : Nat) : Nat :=
  (rho.zip (List.range rho.length)).foldl (fun image t =>
    if ((1 <<< t.2) &&& mask) == 0 then image else image ||| (1 <<< t.1)) 0

def matchesFamily (n : Nat) (a b rho : List Nat) : Bool :=
  rho.length == n && allOf (fun i => rho.contains i) (List.range n) &&
  a.length == b.length && allOf (fun t => b.contains (moved rho t)) a &&
  allOf (fun t => (a.map (moved rho)).contains t) b

def eightParents : List (List Nat) := [
  [13, 14, 21, 22, 41, 42, 44, 49, 50, 52, 56, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 133, 134, 137, 138, 145, 146, 152, 161, 162, 164, 193, 194, 196],
  [13, 14, 25, 26, 41, 42, 49, 50, 52, 69, 70, 76, 81, 82, 84, 88, 97, 98, 100, 104, 133, 134, 140, 145, 146, 148, 152, 161, 162, 164, 168, 193, 194, 200],
  [25, 26, 28, 41, 42, 44, 49, 50, 52, 69, 70, 73, 74, 76, 81, 82, 84, 97, 98, 100, 133, 134, 137, 138, 140, 145, 146, 148, 161, 162, 164, 200, 208, 224]
]

def nineParents : List (List Nat) := [
  [37, 38, 41, 42, 44, 49, 50, 52, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 133, 134, 137, 138, 140, 145, 146, 148, 152, 168, 176, 193, 194, 196, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 296, 304, 321, 322, 324, 352, 385, 386, 416],
  [13, 14, 21, 22, 25, 26, 37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 81, 82, 97, 98, 140, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 261, 262, 265, 266, 273, 274, 292, 296, 304, 324, 328, 336, 352, 385, 386, 388, 392, 400],
  [37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112, 133, 134, 137, 138, 140, 145, 146, 148, 152, 164, 168, 176, 193, 194, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 292, 296, 304, 321, 322, 352, 385, 386, 416]
]

def sixToEight : List (Nat × Nat × List Nat) := [
  (0, 0, [0, 1, 2, 3, 4, 5, 6, 7]),
  (1, 2, [0, 1, 2, 6, 7, 3, 4, 5]),
  (2, 1, [0, 1, 2, 3, 6, 7, 4, 5])
]

def eightToNine : List (Nat × List Nat × Nat × List Nat) := [
  (0, [5, 6, 12, 20, 33, 34, 40, 48, 65, 66, 72, 80, 132, 136, 144, 160, 192], 0, [0, 1, 5, 3, 4, 7, 8, 6, 2]),
  (1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 72, 129, 130, 136], 1, [0, 1, 8, 7, 5, 6, 2, 3, 4]),
  (1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 72, 144, 160, 192], 0, [0, 1, 5, 2, 7, 8, 6, 3, 4]),
  (1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 80, 96, 129, 130, 136, 192], 0, [0, 1, 5, 2, 7, 8, 3, 6, 4]),
  (2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 136, 144, 160, 192], 1, [0, 1, 7, 2, 3, 4, 5, 8, 6]),
  (2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 72, 80, 96, 129, 130, 192], 1, [0, 1, 7, 2, 3, 4, 8, 5, 6]),
  (2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 72, 80, 96, 136, 144, 160], 2, [0, 1, 5, 6, 7, 8, 2, 3, 4])
]

def first (entry : Nat × Nat × List Nat) : Bool :=
  match baseShapes[entry.1]?, eightParents[entry.2.1]? with
  | some (g,k), some target => matchesFamily 8 (fromShape g k) target entry.2.2
  | _, _ => false

def second (entry : Nat × List Nat × Nat × List Nat) : Bool :=
  match eightParents[entry.1]?, nineParents[entry.2.2.1]? with
  | some old, some target => matchesFamily 9 (old ++ entry.2.1.map (fun p => p ||| 256)) target entry.2.2.2
  | _, _ => false

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem markedEightMaps : allOf first sixToEight = true := by decide +kernel
theorem markedNineMaps : allOf second eightToNine = true := by decide +kernel

#print axioms markedEightMaps
#print axioms markedNineMaps
end FleetHelpers.MarkedRelabelling
