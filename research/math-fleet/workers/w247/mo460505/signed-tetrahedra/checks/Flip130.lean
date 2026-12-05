prelude
import Parity
set_option Elab.async false
namespace W247.Model130
open W247.Parity
def incidenceIndices : List Nat := [12, 14, 48, 49, 66, 67, 69, 456, 459, 462, 463, 465]
def row0 : List Bool := [true, true, true, true, false, false, false, false, false, true, false, true]
def row1 : List Bool := [false, false, false, false, false, true, true, true, true, true, true, false]
def row2 : List Bool := [true, true, false, false, true, true, false, false, false, false, true, true]
def row3 : List Bool := [false, false, true, true, true, false, true, true, true, false, false, false]
theorem noFlipAssignment (flip : Nat → Bool)
    (h0 : weight (incidenceIndices.map flip) row0 = false)
    (h1 : weight (incidenceIndices.map flip) row1 = false)
    (h2 : weight (incidenceIndices.map flip) row2 = false)
    (h3 : weight (incidenceIndices.map flip) row3 = true) : False := by
  have s1 : weight (incidenceIndices.map flip) (add row0 row1) = false := by
    rw [linear _ _ _ (by decide), h0, h1] <;> rfl
  have s2 : weight (incidenceIndices.map flip) (add (add row0 row1) row2) = false := by
    rw [linear _ _ _ (by decide), s1, h2] <;> rfl
  have s3 : weight (incidenceIndices.map flip) (add (add (add row0 row1) row2) row3) = true := by
    rw [linear _ _ _ (by decide), s2, h3] <;> rfl
  have nil : (add (add (add row0 row1) row2) row3) = List.replicate 12 false := by decide
  rw [nil, zero] at s3
  contradiction
#print axioms noFlipAssignment
end W247.Model130
