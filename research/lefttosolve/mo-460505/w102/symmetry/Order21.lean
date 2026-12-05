import Std

/-! Finite arithmetic used in the exclusion of a group of order 21. -/
namespace MO460505.Order21

def nonzeroCycle (a x : Nat) : List Nat :=
  [x, (a*x) % 7, (a*a*x) % 7]

def first : List Nat := [0,1,2,4]
def second : List Nat := [0,3,5,6]
def shiftedSecond : List Nat := second.map (fun i => (i+1)%7)

theorem orderThreeMultipliers :
    ((List.range 7).filter (fun a => a != 1 && a*a*a % 7 == 1)) = [2,4] := by decide
theorem cycles :
    [2,4].all (fun a =>
      (nonzeroCycle a 1).mergeSort == [1,2,4] &&
      (nonzeroCycle a 3).mergeSort == [3,5,6]) = true := by decide
theorem capBound :
    ((List.range 8).filter (fun k => k*(k-1) ≤ 12)) = [0,1,2,3,4] := by decide
theorem differentIntersections :
    first.mergeSort ≠ shiftedSecond.mergeSort := by decide
theorem sharedTriangle :
    first.filter (fun i => shiftedSecond.contains i) = [0,1,4] := by decide

#print axioms orderThreeMultipliers
#print axioms cycles
#print axioms capBound
#print axioms differentIntersections
#print axioms sharedTriangle
end MO460505.Order21
