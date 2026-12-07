prelude
import FleetHelpers.IntegerBoxCertificate

namespace FleetHelpers.VectorBoxCertificate
open IntegerBoxCertificate

def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | coefficient :: rest, value =>
      coefficient * value 0 + dot rest (fun i => value (i + 1))

def addCoefficients : List Int → List Int → List Int
  | [], right => right
  | left, [] => left
  | a :: left, b :: right => (a + b) :: addCoefficients left right

def scaleCoefficients (multiplier : Int) : List Int → List Int
  | [] => []
  | coefficient :: rest => multiplier * coefficient :: scaleCoefficients multiplier rest

theorem dot_add (left right : List Int) (value : Nat → Int) :
    dot (addCoefficients left right) value = dot left value + dot right value := by
  induction left generalizing right value with
  | nil => simp only [addCoefficients, dot, Int.zero_add]
  | cons a rest ih =>
    cases right with
    | nil => simp only [addCoefficients, dot, Int.add_zero]
    | cons b tail =>
      simp only [addCoefficients, dot, Int.add_mul, ih]
      omega

theorem dot_scale (multiplier : Int) (coefficients : List Int) (value : Nat → Int) :
    dot (scaleCoefficients multiplier coefficients) value = multiplier * dot coefficients value := by
  induction coefficients generalizing value with
  | nil => simp only [scaleCoefficients, dot, Int.mul_zero]
  | cons coefficient rest ih =>
    simp only [scaleCoefficients, dot, ih, Int.mul_add, Int.mul_assoc]

def negativeTotal : List Int → Int
  | [] => 0
  | coefficient :: rest => negativePart coefficient + negativeTotal rest

theorem dot_lower (coefficients : List Int) (value : Nat → Int) (denominator : Int)
    (box : ∀ i, 0 ≤ value i ∧ value i ≤ denominator) :
    negativeTotal coefficients * denominator ≤ dot coefficients value := by
  induction coefficients generalizing value with
  | nil => simp only [negativeTotal, dot, Int.zero_mul, Int.le_refl]
  | cons coefficient rest ih =>
    have first := box_lower coefficient (value 0) denominator (box 0).1 (box 0).2
    have tail := ih (fun i => value (i + 1)) (fun i => box (i + 1))
    simp only [negativeTotal, dot, Int.add_mul]
    omega

structure Row where
  coefficients : List Int
  multiplier : Nat
  bound : Int

def combine : List Row → List Int
  | [] => []
  | row :: rest => addCoefficients
      (scaleCoefficients (row.multiplier : Int) row.coefficients) (combine rest)

def boundTotal : List Row → Int
  | [] => 0
  | row :: rest => (row.multiplier : Int) * row.bound + boundTotal rest

theorem combined_upper (rows : List Row) (value : Nat → Int) (denominator : Int)
    (inequalities : ∀ row, row ∈ rows → dot row.coefficients value ≤ denominator * row.bound) :
    dot (combine rows) value ≤ denominator * boundTotal rows := by
  induction rows with
  | nil => simp only [combine, dot, boundTotal, Int.mul_zero, Int.le_refl]
  | cons row rest ih =>
    have first := inequalities row (List.Mem.head rest)
    have tail := ih (fun next member => inequalities next (List.Mem.tail row member))
    have scaled := Int.mul_nonneg (Int.natCast_nonneg row.multiplier)
      (show 0 ≤ denominator * row.bound - dot row.coefficients value by omega)
    simp only [Int.mul_sub] at scaled
    rw [Int.mul_left_comm (row.multiplier : Int) denominator row.bound] at scaled
    simp only [combine, dot_add, dot_scale, boundTotal, Int.mul_add]
    omega

/-- A row-vector certificate computes its combined coefficients by linear
traversals of the rows and supports every positive common denominator. -/
theorem excludes (rows : List Row)
    (certificate : boundTotal rows < negativeTotal (combine rows))
    (denominator : Int) (positive : 0 < denominator) (value : Nat → Int)
    (box : ∀ i, 0 ≤ value i ∧ value i ≤ denominator)
    (inequalities : ∀ row, row ∈ rows → dot row.coefficients value ≤ denominator * row.bound) : False := by
  have upper := combined_upper rows value denominator inequalities
  rw [Int.mul_comm denominator (boundTotal rows)] at upper
  have lower := dot_lower (combine rows) value denominator box
  have strict := Int.mul_pos
    (show 0 < negativeTotal (combine rows) - boundTotal rows by omega) positive
  rw [Int.sub_mul] at strict
  omega

#print axioms dot_add
#print axioms dot_scale
#print axioms dot_lower
#print axioms combined_upper
#print axioms excludes
end FleetHelpers.VectorBoxCertificate
