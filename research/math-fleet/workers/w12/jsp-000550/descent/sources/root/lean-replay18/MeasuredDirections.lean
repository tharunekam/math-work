import Mathlib.Algebra.Group.Subgroup.Ker

/-! Local recovery of the two measured classes of a coefficient-two, root-class-seven
direction. The input bitsets are the degree-one rows at 53 and 59. The higher-degree
rows were calculated on the sixteen masks that pass this first stage. All masks use
the coefficient order in root/root7-direction/input.gp, with coordinate zero the
least significant bit. A set bit at position m in a degree-one row accepts mask m.

The finite-field character evaluations and their necessity for an integral-center
direction are arithmetic inputs. The finite joins and the signed-point implication
below are kernel checked. -/
namespace JSP000550.MeasuredDirections

abbrev Mask := Fin 256

/-- Recorded degree-one rows, indexed over the full eight-coordinate space. -/
def degreeOne53 : Nat := 0x82418241824182418241824182418241
def degreeOne59 : Nat := 0x9966669966999966669999669966669999666699669999666699996699666699

def firstStage (m : Mask) : Bool :=
  degreeOne53.testBit m.val && degreeOne59.testBit m.val

def higherDomain : List Nat := [0, 9, 22, 31, 38, 47, 48, 57, 70, 79, 80, 89, 96, 105, 118, 127]
def higher17 : List Nat := [0, 38, 80, 118]
def higher53 : List Nat := [0, 9, 22, 31, 70, 79, 80, 89]

/-- A partial higher-degree table leaves untested inputs unrestricted. -/
def higherGate (row : List Nat) (m : Mask) : Bool :=
  !higherDomain.contains m.val || row.contains m.val

def passes (m : Mask) : Bool :=
  firstStage m && higherGate higher17 m && higherGate higher53 m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem firstStage_exact : ∀ m : Mask,
    firstStage m = true ↔ higherDomain.contains m.val = true := by decide

theorem untested_unrestricted (m : Mask) (row : List Nat)
    (h : higherDomain.contains m.val = false) : higherGate row m = true := by
  rw [higherGate, h]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem three_prime_exact : ∀ m : Mask, passes m = true ↔ m = 0 ∨ m = 80 := by decide

/-- Decode the matching component in the seven matching basis vectors. The eighth
coordinate encodes the mixed nonmatching class and is absent for both survivors. -/
def matchingCoordinates (m : Mask) : Nat :=
  [16613444, 5144968, 5570896, 1147360, 12026368, 12197888, 8404992].zipIdx.foldl
    (fun acc (v, i) => if m.val.testBit i then acc ^^^ v else acc) 0

theorem surviving_coordinates : (0 : Mask).val.testBit 7 = false ∧
    (80 : Mask).val.testBit 7 = false ∧ matchingCoordinates 0 = 0 ∧
    matchingCoordinates 80 = 3654144 := by decide

/-- Let κ record the measured coordinates, and let D contain its kernel. The second
quartic sign of P is B−P, where the opposite base point B has measured mask 80.
The row tests on a single common class force at least one of the signs into D. -/
theorem signed_point_mem {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    (κ : G →+ C) (code : C ↪ Mask) (D : AddSubgroup G) (P B : G)
    (hker : κ.ker ≤ D) (h0 : code 0 = 0) (hB : code (κ B) = 80)
    (hP : passes (code (κ P)) = true) : P ∈ D ∨ B - P ∈ D := by
  rcases (three_prime_exact _).mp hP with h | h
  · left
    apply hker
    exact code.injective (h.trans h0.symm)
  · right
    apply hker
    have heq : κ P = κ B := code.injective (h.trans hB.symm)
    change κ (B - P) = 0
    rw [map_sub, heq, sub_self]

end JSP000550.MeasuredDirections

#print axioms JSP000550.MeasuredDirections.firstStage_exact
#print axioms JSP000550.MeasuredDirections.untested_unrestricted
#print axioms JSP000550.MeasuredDirections.three_prime_exact
#print axioms JSP000550.MeasuredDirections.surviving_coordinates
#print axioms JSP000550.MeasuredDirections.signed_point_mem
