module
public import Init

public section
namespace W101.OrientationPruning

/-- Orientation selects the sign of a column in a contact equation. -/
structure Column where
  value : Int
  positive : Bool

def total (f : Column → Int) : List Column → Int
  | [] => 0
  | x :: xs => f x + total f xs

def signed (x : Column) : Int := if x.positive then x.value else -x.value
def magnitude (x : Column) : Int := if 0 ≤ x.value then x.value else -x.value

/-- Any remaining choice of signs lies within the sum of the absolute values. -/
theorem interval (xs : List Column) :
    -(total magnitude xs) ≤ total signed xs ∧ total signed xs ≤ total magnitude xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have bound : -(magnitude x) ≤ signed x ∧ signed x ≤ magnitude x := by
      by_cases h : 0 ≤ x.value <;> cases b : x.positive <;>
        simp [magnitude, signed, h, b] <;> omega
    simp only [total]
    omega

/-- Changing any subset of negative signs to positive adds multiples of twice
every common divisor of the remaining coefficients. -/
theorem congruence (g : Int) (xs : List Column) (common : ∀ x ∈ xs, g ∣ x.value) :
    2*g ∣ total signed xs + total Column.value xs := by
  induction xs with
  | nil => exact ⟨0, by simp [total]⟩
  | cons x xs ih =>
    obtain ⟨u, hu⟩ := common x (by simp)
    obtain ⟨v, hv⟩ := ih (fun y hy => common y (by simp [hy]))
    cases h : x.positive with
    | false =>
      refine ⟨v, ?_⟩
      simp only [total, signed, h, Bool.false_eq_true, if_false]
      omega
    | true =>
      refine ⟨u+v, ?_⟩
      simp only [total, signed, h, if_true]
      grind

end W101.OrientationPruning
#print axioms W101.OrientationPruning.interval
#print axioms W101.OrientationPruning.congruence
