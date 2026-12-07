prelude
import FleetHelpers.WordSampling

namespace FleetHelpers.IntegerBoxCertificate
open WordSampling

def negativePart (coefficient : Int) : Int :=
  if coefficient < 0 then coefficient else 0

theorem total_mono {A : Type} (xs : List A) (f g : A → Int)
    (bound : ∀ a, a ∈ xs → f a ≤ g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    have first := bound a (List.Mem.head rest)
    have tail := ih (fun b hb => bound b (List.Mem.tail a hb))
    simp only [total]
    omega

theorem total_comm {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun a => total ys (f a)) =
      total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => simp only [total, total_const, Int.mul_zero]
  | cons a rest ih => simp only [total, ih, total_add]

theorem total_mul_right {A : Type} (xs : List A) (f : A → Int) (z : Int) :
    total xs (fun a => f a * z) = total xs f * z := by
  simpa only [Int.mul_comm] using total_scale xs z f

theorem box_lower (coefficient value denominator : Int)
    (lower : 0 ≤ value) (upper : value ≤ denominator) :
    negativePart coefficient * denominator ≤ coefficient * value := by
  unfold negativePart
  split
  · rename_i negative
    have product := Int.mul_nonneg (show 0 ≤ -coefficient by omega)
      (show 0 ≤ denominator - value by omega)
    simp only [Int.neg_mul, Int.mul_sub] at product
    omega
  · have product := Int.mul_nonneg (show 0 ≤ coefficient by omega) lower
    simpa only [Int.zero_mul] using product

/-- Exact transposition of a weighted family of integer linear inequalities. -/
theorem weighted_sum {R C : Type} (rows : List R) (columns : List C)
    (matrix : R → C → Int) (weight : R → Int) (value : C → Int) :
    total rows (fun r => weight r * total columns (fun c => matrix r c * value c)) =
      total columns (fun c => total rows (fun r => weight r * matrix r c) * value c) := by
  calc
    _ = total rows (fun r => total columns (fun c => weight r * (matrix r c * value c))) := by
      apply total_ext
      intro r
      exact (total_scale columns (weight r) (fun c => matrix r c * value c)).symm
    _ = total columns (fun c => total rows (fun r => weight r * (matrix r c * value c))) :=
      total_comm rows columns _
    _ = _ := by
      apply total_ext
      intro c
      simp only [← Int.mul_assoc, total_mul_right]

/-- A negative exact box certificate excludes integer counts with any positive
common denominator, including counts of events in a finite orbit average. -/
theorem excludes {R C : Type} (rows : List R) (columns : List C)
    (matrix : R → C → Int) (weight bound : R → Int)
    (certificate : total rows (fun r => weight r * bound r) <
      total columns (fun c => negativePart (total rows (fun r => weight r * matrix r c))))
    (nonnegative : ∀ r, r ∈ rows → 0 ≤ weight r)
    (denominator : Int) (positive : 0 < denominator) (value : C → Int)
    (box : ∀ c, c ∈ columns → 0 ≤ value c ∧ value c ≤ denominator)
    (inequalities : ∀ r, r ∈ rows →
      total columns (fun c => matrix r c * value c) ≤ denominator * bound r) : False := by
  have upper := total_mono rows
    (fun r => weight r * total columns (fun c => matrix r c * value c))
    (fun r => weight r * (denominator * bound r)) (by
      intro r member
      have product := Int.mul_nonneg (nonnegative r member)
        (show 0 ≤ denominator * bound r - total columns (fun c => matrix r c * value c) by
          have row := inequalities r member
          omega)
      simp only [Int.mul_sub] at product
      omega)
  rw [weighted_sum] at upper
  have scaledUpper : total rows (fun r => weight r * (denominator * bound r)) =
      total rows (fun r => weight r * bound r) * denominator := by
    simp only [Int.mul_left_comm, Int.mul_comm, total_scale]
  rw [scaledUpper] at upper
  have lower := total_mono columns
    (fun c => negativePart (total rows (fun r => weight r * matrix r c)) * denominator)
    (fun c => total rows (fun r => weight r * matrix r c) * value c) (by
      intro c member
      exact box_lower _ _ _ (box c member).1 (box c member).2)
  rw [total_mul_right] at lower
  have strict := Int.mul_pos
    (show 0 < total columns (fun c => negativePart (total rows (fun r => weight r * matrix r c)))
      - total rows (fun r => weight r * bound r) by omega) positive
  rw [Int.sub_mul] at strict
  omega

#print axioms weighted_sum
#print axioms excludes
end FleetHelpers.IntegerBoxCertificate
