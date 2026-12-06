import W390FlagPenaltyCore

namespace W390SevenStats

open W251Six W390FlagPenalty

/-- A quartet with k original edges contributes its signed histogram weight. -/
def weight : ℕ → ℤ
  | 0 => 4
  | 1 => -1
  | 2 => 10
  | 3 => -3
  | _ => 0

/-- The base uses the accepted six-slot complement mask. -/
def sixWeight (h : ℕ) : ℤ :=
  (quadrupleIndices.map (fun q => weight (4 - quadSize h q))).sum

/-- Link bits refer to edges of the original graph incident with the seventh slot. -/
def pairs : List (ℕ × ℕ) := [
  (0,1), (0,2), (0,3), (0,4), (0,5),
  (1,2), (1,3), (1,4), (1,5), (2,3),
  (2,4), (2,5), (3,4), (3,5), (4,5)]

def pairCode (a b : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b)

def pairIndex (a b : ℕ) : ℕ :=
  (pairs.map (fun (i,j) => pairCode i j)).idxOf (pairCode a b)

/-- The old triple and the three link coordinates contributing to each new quartet. -/
def quartetCoordinates : List (ℕ × ℕ × ℕ × ℕ) := [
  (0,0,1,5), (1,0,2,6), (2,0,3,7),
  (3,0,4,8), (4,1,2,9), (5,1,3,10),
  (6,1,4,11), (7,2,3,12), (8,2,4,13),
  (9,3,4,14), (10,5,6,9), (11,5,7,10),
  (12,5,8,11), (13,6,7,12), (14,6,8,13),
  (15,7,8,14), (16,9,10,12), (17,9,11,13),
  (18,10,11,14), (19,12,13,14)]

theorem coordinates_spec :
    triples.map (fun (a,b,c) =>
      (edgeIndex a b c, pairIndex a b, pairIndex a c, pairIndex b c)) = quartetCoordinates := by
  decide +kernel

def newSize (h l : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  1 - bit h q.1 + bit l q.2.1 + bit l q.2.2.1 + bit l q.2.2.2

def linkEligible (h l : ℕ) : Bool :=
  quartetCoordinates.all (fun q => decide (newSize h l q < 4))

def sevenWeight (h l : ℕ) : ℤ :=
  sixWeight h + (quartetCoordinates.map (fun q => weight (newSize h l q))).sum

/-- Least six-slot complement masks with a negative base weight. -/
def exceptional : List ℕ := [76983, 76985, 77021, 77135, 78593]

end W390SevenStats
