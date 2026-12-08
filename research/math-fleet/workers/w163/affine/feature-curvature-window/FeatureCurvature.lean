import Mathlib

namespace W163.FeatureCurvature

theorem gaugeXor (p q r : Bool) :
    (p ^^ ((p ^^ q) ^^ r)) = (q ^^ r) := by
  revert p q r
  decide

theorem fourBlock (p q : Bool) : (p ^^ q) = false ↔ p = q := by
  revert p q
  decide

theorem firstRowZero {α : Type} (z a c : α) :
    (a, z, c) = (z, z, z) ↔ a = z ∧ c = z := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun t : α × α × α => t.2.2) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem secondRowZero {α : Type} (z b c : α) :
    (z, b, c) = (z, z, z) ↔ b = z ∧ c = z := by
  constructor
  · intro h
    exact ⟨congrArg (fun t : α × α × α => t.2.1) h,
      congrArg (fun t : α × α × α => t.2.2) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rowsEqual {α : Type} (z a b c : α) :
    (a, z, c) = (z, b, c) ↔ a = z ∧ b = z := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      (congrArg (fun t : α × α × α => t.2.1) h).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- Over F2, a pair of vectors is dependent exactly when one is zero
-- or they are equal. This lemma identifies that row-collision condition
-- without any dimension or coordinate assumptions on the coefficients.
theorem rowCollision {α : Type} (z a b c : α) :
    ((a, z, c) = (z, z, z) ∨ (z, b, c) = (z, z, z) ∨
      (a, z, c) = (z, b, c)) ↔
    ((a = z ∧ c = z) ∨ (b = z ∧ c = z) ∨ (a = z ∧ b = z)) := by
  rw [firstRowZero, secondRowZero, rowsEqual]

#print axioms W163.FeatureCurvature.gaugeXor
#print axioms W163.FeatureCurvature.fourBlock
#print axioms W163.FeatureCurvature.firstRowZero
#print axioms W163.FeatureCurvature.secondRowZero
#print axioms W163.FeatureCurvature.rowsEqual
#print axioms W163.FeatureCurvature.rowCollision

end W163.FeatureCurvature
