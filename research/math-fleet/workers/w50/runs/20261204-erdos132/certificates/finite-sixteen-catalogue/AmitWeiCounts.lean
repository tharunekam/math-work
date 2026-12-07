import Mathlib

/-! Exact integral triangular-lattice calculation for the finite Erdős 132 range.
The catalogue of shapes is due to Wei and to Amit and Claude, hexagon:2610.00534v3.
This file checks multiplicities for the named shapes, independent of catalogue completeness. -/

namespace Erdos132.AmitWeiCounts

abbrev Site := ℤ × ℤ

def squared (p q : Site) : ℤ :=
  let a := p.1-q.1
  let b := p.2-q.2
  a*a+a*b+b*b

def distances : List Site → List ℤ
  | [] => []
  | p :: rest => rest.map (squared p) ++ distances rest

def histogram (s : List Site) : List ℕ :=
  let ds := distances s
  let labels := ds.eraseDups
  labels.map (fun q => ds.count q)

def insertCount (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | m :: rest => if n ≤ m then n :: m :: rest else m :: insertCount n rest

def ordered (s : List Site) : List ℕ := (histogram s).foldr insertCount []

def rare (s : List Site) : ℕ :=
  ((histogram s).filter (fun m => decide (m ≤ s.length))).length

def hasFrequent (k : ℕ) (s : List Site) : Bool :=
  (histogram s).any (fun m => decide (k < m))

def core11 : List (List Site) := [
  [(-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (-2, 0)],
  [(-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0), (1, -1), (1, 0), (-2, 0), (-2, 2)],
  [(-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 1), (1, -1), (1, 0), (-2, 0), (-2, 2)]]

def core12 : List Site := [(-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (-2, 0), (-2, 2)]
def H : List Site := [(-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1), (2, -1)]
def E1 : List Site := H ++ [(-2,0),(-2,2),(0,-2)]
def E2 : List Site := H ++ [(-2,0),(0,2),(2,-2)]
def F : List Site := (H.erase (-1,-1)).erase (-2,1) ++ [(2,0),(0,2),(-2,2),(2,1)]

def deleteOne (s : List Site) : List (List Site) := s.map (fun p => s.erase p)
def cores15 := F :: (deleteOne E1 ++ deleteOne E2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listed_profiles :
    (core11.map ordered =
      [[2,9,10,13,21],[3,10,10,12,20],[3,10,12,12,18]]) ∧
    ordered core12 = [3,12,12,15,24] ∧
    ordered H = [3,6,12,15,18,24] ∧
    ordered E1 = [4,6,9,20,24,24,33] ∧
    ordered E2 = [6,6,9,18,24,24,33] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_lattice_obstructions :
    (core11.all (fun s => decide (2 ≤ rare s) && hasFrequent 13 s)) = true ∧
    2 ≤ rare core12 ∧ 2 ≤ rare H ∧ hasFrequent 15 H = true ∧
    (cores15.all (fun s => decide (2 ≤ rare s) && hasFrequent 17 s)) = true ∧
    2 ≤ rare E1 ∧ 2 ≤ rare E2 := by decide

#print axioms listed_profiles
#print axioms small_lattice_obstructions

end Erdos132.AmitWeiCounts
