module

public import OrientationPruning

public section
namespace W101.OrientationPruning

/-- A feasible tile label lies in the remaining interval and residue class. -/
def Admissible (scale partialSum g : Int) (tail : List Column) (label : Int) : Prop :=
  let value := scale * (2 * label + 1)
  partialSum - total magnitude tail ≤ value ∧ value ≤ partialSum + total magnitude tail ∧
    2 * g ∣ value - partialSum + total Column.value tail

theorem realized_label_admissible {scale partialSum g label : Int} {tail : List Column}
    (row : scale * (2 * label + 1) = partialSum + total signed tail)
    (common : ∀ x ∈ tail, g ∣ x.value) : Admissible scale partialSum g tail label := by
  obtain ⟨lo, hi⟩ := interval tail
  unfold Admissible
  dsimp only
  constructor
  · omega
  constructor
  · omega
  · have delta : scale * (2 * label + 1) - partialSum = total signed tail := by omega
    rw [delta]
    exact congruence g tail common

/-- Two distinct tiles cannot both be forced to the same remaining label. -/
theorem forced_collision {ι : Type} (label : ι → Int) (unique : Function.Injective label)
    {i j : ι} (distinct : i ≠ j) (left right : Int → Prop) (forced : Int)
    (left_single : ∀ k, left k → k = forced) (right_single : ∀ k, right k → k = forced)
    (left_feasible : left (label i)) (right_feasible : right (label j)) : False :=
  distinct (unique ((left_single _ left_feasible).trans (right_single _ right_feasible).symm))

end W101.OrientationPruning
#print axioms W101.OrientationPruning.realized_label_admissible
#print axioms W101.OrientationPruning.forced_collision
