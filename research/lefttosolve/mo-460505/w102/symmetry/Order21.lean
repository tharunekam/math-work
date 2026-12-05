prelude
import Init.Data.Nat.Div.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas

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
      [1,2,4].all (nonzeroCycle a 1).contains &&
      [3,5,6].all (nonzeroCycle a 3).contains) = true := by decide
theorem capBound :
    ((List.range 8).filter (fun k => k*(k-1) ≤ 12)) = [0,1,2,3,4] := by decide
theorem differentIntersections :
    (first.contains 2, shiftedSecond.contains 2) = (true, false) := by decide
theorem sharedTriangle :
    first.filter (fun i => shiftedSecond.contains i) = [0,1,4] := by decide

#print axioms orderThreeMultipliers
#print axioms cycles
#print axioms capBound
#print axioms differentIntersections
#print axioms sharedTriangle
end MO460505.Order21
