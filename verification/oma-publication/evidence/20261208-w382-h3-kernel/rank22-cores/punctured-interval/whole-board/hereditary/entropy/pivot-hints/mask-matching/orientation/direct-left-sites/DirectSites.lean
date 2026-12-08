module
prelude
public import Lean
public section

namespace OMA.Erdos142.Omission

def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

def physicalSites (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: physicalSites (start+1) n

def available (fixedSites : List Nat) : List Nat :=
  (physicalSites 45 45).filter (allowed fixedSites)

def rightRow (fixedSites : List Nat) (key : Nat) : Option (List Nat) :=
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  if decide (a+3*d<90) && left.all fixedSites.contains then
    some (points.filter (fun x => decide (45≤x)))
  else none

def leftSites (w : Nat) : List Nat := (List.range 45).filter (fun j => w.testBit j)

/-- Test occupancy in the 45-site left word by a machine-independent natural bit. -/
def wordSite (word site : Nat) : Bool := decide (site < 45) && word.testBit site

theorem wordSite_eq (word : Nat) : wordSite word = (leftSites word).contains := by
  funext site
  have equivalence : wordSite word site = true ↔ (leftSites word).contains site = true := by
    simp only [wordSite, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      leftSites, List.mem_filter, List.mem_range]
  cases a : wordSite word site <;> cases b : (leftSites word).contains site <;> simp_all

/-- Read a physical progression with direct bit queries for its left sites. -/
def wordRow (word key : Nat) : Option (List Nat) :=
  let a := key % 90
  let d := key / 90 + 1
  let points := [a,a+d,a+2*d,a+3*d]
  let left := points.filter (fun x => decide (x<45))
  if decide (a+3*d<90) && left.all (wordSite word) then
    some (points.filter (fun x => decide (45≤x)))
  else none

theorem wordRow_eq (word : Nat) : wordRow word = rightRow (leftSites word) := by
  funext key
  simp only [wordRow, rightRow, wordSite_eq]

/-- The right positions whose addition completes no progression with the known word. -/
def wordAvailable (word : Nat) : List Nat :=
  (physicalSites 45 45).filter fun i =>
    (List.range (i / 3 + 1)).all fun d =>
      d == 0 || !(wordSite word (i-d) && wordSite word (i-2*d) && wordSite word (i-3*d))

theorem wordAvailable_eq (word : Nat) : wordAvailable word = available (leftSites word) := by
  simp only [wordAvailable, available, allowed, wordSite_eq]

theorem rootSites : wordAvailable 32676235709899 = [65,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] := by decide +kernel
theorem crossingRow : wordRow 32676235709899 1911 = some [65,87] := by decide +kernel

#print axioms wordSite_eq
#print axioms wordRow_eq
#print axioms wordAvailable_eq
#print axioms rootSites
#print axioms crossingRow

end OMA.Erdos142.Omission
