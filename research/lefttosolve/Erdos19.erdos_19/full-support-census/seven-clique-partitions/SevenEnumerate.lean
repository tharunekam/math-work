import ExactPartition
import Init.Data.List.Sort.Lemmas

namespace E19Seven

def linePairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun x => ((List.range 6).filter (x < ·)).map (x,·)

def geometricPairCells (mask : Nat) : List Nat :=
  (List.range 15).filter fun j =>
    let e := linePairs[j]!
    mask.testBit e.1 && mask.testBit e.2

def pairCells : Nat → List Nat
  | 3 => [0]
  | 5 => [1]
  | 6 => [5]
  | 7 => [0,1,5]
  | 9 => [2]
  | 10 => [6]
  | 11 => [0,2,6]
  | 12 => [9]
  | 13 => [1,2,9]
  | 14 => [5,6,9]
  | 15 => [0,1,2,5,6,9]
  | 17 => [3]
  | 18 => [7]
  | 19 => [0,3,7]
  | 20 => [10]
  | 21 => [1,3,10]
  | 22 => [5,7,10]
  | 23 => [0,1,3,5,7,10]
  | 24 => [12]
  | 25 => [2,3,12]
  | 26 => [6,7,12]
  | 27 => [0,2,3,6,7,12]
  | 28 => [9,10,12]
  | 29 => [1,2,3,9,10,12]
  | 30 => [5,6,7,9,10,12]
  | 31 => [0,1,2,3,5,6,7,9,10,12]
  | 33 => [4]
  | 34 => [8]
  | 35 => [0,4,8]
  | 36 => [11]
  | 37 => [1,4,11]
  | 38 => [5,8,11]
  | 39 => [0,1,4,5,8,11]
  | 40 => [13]
  | 41 => [2,4,13]
  | 42 => [6,8,13]
  | 43 => [0,2,4,6,8,13]
  | 44 => [9,11,13]
  | 45 => [1,2,4,9,11,13]
  | 46 => [5,6,8,9,11,13]
  | 47 => [0,1,2,4,5,6,8,9,11,13]
  | 48 => [14]
  | 49 => [3,4,14]
  | 50 => [7,8,14]
  | 51 => [0,3,4,7,8,14]
  | 52 => [10,11,14]
  | 53 => [1,3,4,10,11,14]
  | 54 => [5,7,8,10,11,14]
  | 55 => [0,1,3,4,5,7,8,10,11,14]
  | 56 => [12,13,14]
  | 57 => [2,3,4,12,13,14]
  | 58 => [6,7,8,12,13,14]
  | 59 => [0,2,3,4,6,7,8,12,13,14]
  | 60 => [9,10,11,12,13,14]
  | 61 => [1,2,3,4,9,10,11,12,13,14]
  | 62 => [5,6,7,8,9,10,11,12,13,14]
  | 63 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | _ => []

theorem table_cells_geometric : ∀ m : Fin 64, pairCells m.val = geometricPairCells m.val := by decide +kernel

def highSites := (List.range 64).filter (fun m => !(pairCells m).isEmpty)
def cores := partitions highSites pairCells 13 (List.range 15)

def degreeAt (cores : List Nat) (i : Nat) := cores.countP (fun m => m.testBit i)

def privateChoices : List Nat → List (List Nat)
  | [] => [[]]
  | n::ns =>
    (List.range (6-n)).flatMap fun m =>
      if 3≤n+m then (privateChoices ns).map (m::·) else []

def siteChoices : List Nat → Nat → Nat → List (List Nat)
  | [],_,0 => [[]]
  | [],_,_+1 => []
  | _::_,_,0 => [[]]
  | m::ms,used,n+1 =>
    let take := if (used &&& m)==0 then (siteChoices ms (used ||| m) n).map (m::·) else []
    take ++ siteChoices ms used (n+1)

def cost (size : Nat) := size*(size-1)/2-1

def degrees (core : List Nat) := (List.range 6).map (degreeAt core)
def spentCost (core counts : List Nat) := ((List.zipWith (·+·) (degrees core) counts).map cost).sum
def baseSites (core counts : List Nat) :=
  core++(List.range 6).flatMap (fun i => List.replicate (counts[i]!) (2^i))
def options (core counts : List Nat) :=
  core++(List.range 6).filterMap (fun i => if 0<counts[i]! then some (2^i) else none)
def outside (core counts : List Nat) := 13-(baseSites core counts).length
def promoted (core counts selected : List Nat) :=
  let base := baseSites core counts
  let moved := selected.foldl (fun xs m => (64+m)::xs.erase m) base
  (moved++List.replicate (outside core counts) 64).mergeSort (· ≤ ·)

def classColumns (core counts : List Nat) : List (List Nat) :=
  if (baseSites core counts).length≤13 ∧ spentCost core counts+2≤23 then
    (List.range 6).flatMap fun n =>
      let b := n+outside core counts
      if 3≤b ∧ b≤5 ∧ spentCost core counts+cost b≤23 then
        (siteChoices (options core counts) 0 n).map (promoted core counts)
      else []
  else []

def sevenColumns :=
  cores.flatMap fun core =>
    ((privateChoices ((List.range 6).map (degreeAt core))).flatMap (classColumns core))

end E19Seven
#print axioms E19Seven.table_cells_geometric
