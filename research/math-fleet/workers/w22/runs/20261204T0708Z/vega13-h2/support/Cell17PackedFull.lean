import Cell17PackTest
import Cell17Capacity
import PackedAffineProgram

namespace W22Vega13.Cell17PackedFull
open scoped BigOperators
open QuadraticCertificate Cell17PackTest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem guard_ok :
    2 * PackedAffineProgram.bound D b A forms pt st 0 0 < FastPacked.guard bits := by
  decide +kernel

theorem sparseHalf (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy graph s ≤ 1 := by
  apply PackedAffineProgram.sound bits graph D b A forms
    Cell17Capacity.lower Cell17Capacity.upper pt st 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · decide +kernel
  · exact Cell17Capacity.checked
  · exact guard_ok
  · exact Cell17PackTest.checked
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]

#print axioms sparseHalf
end W22Vega13.Cell17PackedFull
