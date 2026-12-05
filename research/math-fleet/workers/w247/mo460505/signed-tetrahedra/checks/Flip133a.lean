prelude
import Parity
set_option Elab.async false
namespace W247.Model133a
open W247.Parity
def incidenceIndices : List Nat := [12, 17, 30, 34, 35, 298, 299, 573, 575]
def row0 : List Bool := [true, true, true, false, true, true, true, false, false]
def row1 : List Bool := [true, true, true, true, false, false, false, true, true]
def row2 : List Bool := [false, false, false, true, true, true, true, true, true]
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
end W247.Model133a
