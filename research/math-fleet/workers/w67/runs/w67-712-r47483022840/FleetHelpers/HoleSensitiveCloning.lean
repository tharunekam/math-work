prelude
import FleetHelpers.WordCloning

namespace FleetHelpers.WordSampling
variable {C : Type}

theorem subscore_linear (j : Nat) (a b : Int) (f g : List C → Int) (w : List C) :
    subscore j (fun v => a * f v + b * g v) w =
      a * subscore j f w + b * subscore j g w := by
  induction w generalizing j f g with
  | nil => cases j <;> simp only [subscore, Int.mul_zero, Int.add_zero]
  | cons c rest ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [subscore, ih, Int.mul_add]
      omega

theorem subscore_hole_adjusted (j : Nat) (score hole : List C → Int) (w : List C) :
    subscore j (fun v => 5 * score v - hole v) w =
      5 * subscore j score w - subscore j hole w := by
  simpa only [Int.neg_one_mul, Int.sub_eq_add_neg] using
    subscore_linear j 5 (-1) score hole w

/-- Once the score-161 equality case requires five holes, the weighted score
5F-H has the uniform upper bound 800. -/
theorem hole_adjusted_upper (score holes : Int)
    (nonnegative : 0 ≤ holes) (upper : score ≤ 161)
    (atEquality : score = 161 → 5 ≤ holes) : 5 * score - holes ≤ 800 := by
  by_cases equality : score = 161
  · have lower := atEquality equality
    omega
  · omega

theorem hole_adjusted_attainment (score holes : Int)
    (scoreEquality : score = 161) (holeEquality : holes = 5) :
    5 * score - holes = 800 := by omega

/-- Apply clone maximality to the combined triple score with ordinary, fork
and hole values 5, 0 and -6. -/
theorem hole_adjusted_replacement (score hole : List C → Int) (a b : C) (w : List C)
    (s t holeA holeB : Int)
    (scoreSwap : ∀ v, score (a :: b :: v) = score (b :: a :: v))
    (holeSwap : ∀ v, hole (a :: b :: v) = hole (b :: a :: v))
    (degreeA : subscore 2 (fun v => score (a :: v)) (b :: w) = 37 + s)
    (degreeB : subscore 2 (fun v => score (b :: v)) (a :: w) = 37 + t)
    (holeDegreeA : subscore 2 (fun v => hole (a :: v)) (b :: w) = holeA)
    (holeDegreeB : subscore 2 (fun v => hole (b :: v)) (a :: w) = holeB)
    (maximal : subscore 3 (fun v => 5 * score v - hole v) (b :: b :: w) ≤
      subscore 3 (fun v => 5 * score v - hole v) (a :: b :: w)) :
    5 * subscore 1 (fun v => score (b :: b :: v)) w
        - subscore 1 (fun v => hole (b :: b :: v)) w ≤
      5 * subscore 1 (fun v => score (a :: b :: v)) w
        - subscore 1 (fun v => hole (a :: b :: v)) w
        + 5 * (s - t) - holeA + holeB := by
  have bound := clone_maximal (fun v => 5 * score v - hole v) a b w
    (by intro v; rw [scoreSwap, holeSwap]) maximal
  simp only [subscore_hole_adjusted] at bound
  rw [degreeA, degreeB, holeDegreeA, holeDegreeB] at bound
  omega

/-- Directed-degree form of the hole-sensitive replacement inequality. -/
theorem hole_adjusted_orientation_cut
    (n outgoing incoming forks holes arcIJ arcJI slackI slackJ holeI holeJ g gamma q : Int)
    (repeatedDegree : g = 11 * outgoing + 6 * incoming - 6 * (n - 1))
    (removedPair : gamma = 6 * arcIJ + 11 * arcJI - 6)
    (pairDegree : q = 5 * (n - 2) - 5 * forks - 11 * holes)
    (maximal : g - gamma ≤ q + 5 * (slackI - slackJ) - holeI + holeJ) :
    11 * outgoing + 6 * incoming + 5 * forks - 6 * arcIJ - 11 * arcJI ≤
      11 * n - 22 - 11 * holes + 5 * (slackI - slackJ) - holeI + holeJ := by
  omega

#print axioms subscore_linear
#print axioms subscore_hole_adjusted
#print axioms hole_adjusted_upper
#print axioms hole_adjusted_attainment
#print axioms hole_adjusted_replacement
#print axioms hole_adjusted_orientation_cut
end FleetHelpers.WordSampling
