import ExactPartition
import Init.Data.List.Sort.Lemmas

namespace E19Seven

def linePairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun x => ((List.range 6).filter (x < ·)).map (x,·)

def pairCells (mask : Nat) : List Nat :=
  (List.range 15).filter fun j =>
    let e := linePairs[j]!
    mask.testBit e.1 && mask.testBit e.2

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_six_pair_count : cores.length=352 := by decide +kernel
end E19Seven
#print axioms E19Seven.exact_six_pair_count
