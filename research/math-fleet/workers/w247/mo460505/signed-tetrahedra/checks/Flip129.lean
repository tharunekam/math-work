prelude
import Parity
set_option Elab.async false
namespace W247.Model129
open W247.Parity
def incidenceIndices : List Nat := [0, 1, 3, 18, 21, 36, 38, 48, 49, 52, 102, 103, 132, 133, 135, 480, 482, 483]
def row0 : List Bool := [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true]
def row1 : List Bool := [false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false]
def row2 : List Bool := [true, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false]
def row3 : List Bool := [false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, false, true]
def row4 : List Bool := [false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, false, false, false]
def row5 : List Bool := [false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, false]
theorem noFlipAssignment (flip : Nat → Bool)
    (h0 : weight (incidenceIndices.map flip) row0 = false)
    (h1 : weight (incidenceIndices.map flip) row1 = false)
    (h2 : weight (incidenceIndices.map flip) row2 = false)
    (h3 : weight (incidenceIndices.map flip) row3 = true)
    (h4 : weight (incidenceIndices.map flip) row4 = true)
    (h5 : weight (incidenceIndices.map flip) row5 = true) : False := by
  have s1 : weight (incidenceIndices.map flip) (add row0 row1) = false := by
    rw [linear _ _ _ (by decide), h0, h1] <;> rfl
  have s2 : weight (incidenceIndices.map flip) (add (add row0 row1) row2) = false := by
    rw [linear _ _ _ (by decide), s1, h2] <;> rfl
  have s3 : weight (incidenceIndices.map flip) (add (add (add row0 row1) row2) row3) = true := by
    rw [linear _ _ _ (by decide), s2, h3] <;> rfl
  have s4 : weight (incidenceIndices.map flip) (add (add (add (add row0 row1) row2) row3) row4) = false := by
    rw [linear _ _ _ (by decide), s3, h4] <;> rfl
  have s5 : weight (incidenceIndices.map flip) (add (add (add (add (add row0 row1) row2) row3) row4) row5) = true := by
    rw [linear _ _ _ (by decide), s4, h5] <;> rfl
  have nil : (add (add (add (add (add row0 row1) row2) row3) row4) row5) = List.replicate 18 false := by decide
  rw [nil, zero] at s5
  contradiction
#print axioms noFlipAssignment
end W247.Model129
