prelude
import Parity
set_option Elab.async false
namespace W247.Model119
open W247.Parity
def incidenceIndices : List Nat := [163, 165, 217, 219, 426, 429, 432, 433, 436]
def row0 : List Bool := [false, false, true, true, true, true, true, false, true]
def row1 : List Bool := [true, true, true, true, false, false, false, true, true]
def row2 : List Bool := [true, true, false, false, true, true, true, true, false]
theorem noFlipAssignment (flip : Nat → Bool)
    (h0 : weight (incidenceIndices.map flip) row0 = false)
    (h1 : weight (incidenceIndices.map flip) row1 = false)
    (h2 : weight (incidenceIndices.map flip) row2 = true) : False := by
  have s1 : weight (incidenceIndices.map flip) (add row0 row1) = false := by
    rw [linear _ _ _ (by decide), h0, h1] <;> rfl
  have s2 : weight (incidenceIndices.map flip) (add (add row0 row1) row2) = true := by
    rw [linear _ _ _ (by decide), s1, h2] <;> rfl
  have nil : (add (add row0 row1) row2) = List.replicate 9 false := by decide
  rw [nil, zero] at s2
  contradiction
#print axioms noFlipAssignment
end W247.Model119
