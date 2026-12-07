prelude
import FleetHelpers.WordSampling

namespace FleetHelpers.WordSampling
variable {C : Type}

/-- Replacing the first position by a copy of the second has an exact signed
score change. Repeated letters and negative triple scores are allowed. -/
theorem clone_identity (f : List C → Int) (a b : C) (w : List C)
    (swap : ∀ v, f (a :: b :: v) = f (b :: a :: v)) :
    subscore 3 f (b :: b :: w) = subscore 3 f (a :: b :: w)
      - subscore 2 (fun v => f (a :: v)) (b :: w)
      + subscore 2 (fun v => f (b :: v)) (a :: w)
      - subscore 1 (fun v => f (a :: b :: v)) w
      + subscore 1 (fun v => f (b :: b :: v)) w := by
  have symmetric : (fun v => f (a :: b :: v)) = (fun v => f (b :: a :: v)) :=
    funext swap
  simp only [subscore]
  rw [← symmetric]
  omega

/-- A score-maximal word bounds every repeated-pair score by its pair degree
and the difference between the two vertex degrees. -/
theorem clone_maximal (f : List C → Int) (a b : C) (w : List C)
    (swap : ∀ v, f (a :: b :: v) = f (b :: a :: v))
    (maximal : subscore 3 f (b :: b :: w) ≤ subscore 3 f (a :: b :: w)) :
    subscore 1 (fun v => f (b :: b :: v)) w ≤
      subscore 1 (fun v => f (a :: b :: v)) w
        + subscore 2 (fun v => f (a :: v)) (b :: w)
        - subscore 2 (fun v => f (b :: v)) (a :: w) := by
  have change := clone_identity f a b w swap
  omega

/-- Adding a new copy of a position adds its degree and its repeated-pair score. -/
theorem clone_addition (f : List C → Int) (a : C) (w : List C) :
    subscore 3 f (a :: a :: w) = subscore 3 f (a :: w)
      + subscore 2 (fun v => f (a :: v)) w
      + subscore 1 (fun v => f (a :: a :: v)) w := by
  simp only [subscore, Nat.reduceAdd]
  omega

/-- The order-fourteen bound restricts an added copy of a degree 37+s vertex
in an order-thirteen word with signed score 161. -/
theorem thirteen_extension (f : List C → Int) (a : C) (w : List C) (s : Int)
    (score : subscore 3 f (a :: w) = 161)
    (degree : subscore 2 (fun v => f (a :: v)) w = 37 + s)
    (upper : subscore 3 f (a :: a :: w) ≤ 204) :
    subscore 1 (fun v => f (a :: a :: v)) w ≤ 6 - s := by
  have change := clone_addition f a w
  omega

/-- Clone maximality in the degree-slack coordinates of the score-161 case. -/
theorem thirteen_replacement (f : List C → Int) (a b : C) (w : List C)
    (s t : Int)
    (swap : ∀ v, f (a :: b :: v) = f (b :: a :: v))
    (degreeA : subscore 2 (fun v => f (a :: v)) (b :: w) = 37 + s)
    (degreeB : subscore 2 (fun v => f (b :: v)) (a :: w) = 37 + t)
    (maximal : subscore 3 f (b :: b :: w) ≤ subscore 3 f (a :: b :: w)) :
    subscore 1 (fun v => f (b :: b :: v)) w ≤
      subscore 1 (fun v => f (a :: b :: v)) w + s - t := by
  have bound := clone_maximal f a b w swap maximal
  omega

/-- Rewriting the clone inequality in directed-degree, fork and hole counts. -/
theorem clone_orientation_cut
    (n outgoing incoming forks holes arcIJ arcJI slackI slackJ g gamma q : Int)
    (repeatedDegree : g = 2 * outgoing + incoming - (n - 1))
    (removedPair : gamma = arcIJ + 2 * arcJI - 1)
    (pairDegree : q = n - 2 - forks - 2 * holes)
    (maximal : g - gamma ≤ q + slackI - slackJ) :
    2 * outgoing + incoming + forks - arcIJ - 2 * arcJI ≤
      2 * n - 4 - 2 * holes + slackI - slackJ := by
  omega

#print axioms clone_identity
#print axioms clone_maximal
#print axioms clone_addition
#print axioms thirteen_extension
#print axioms thirteen_replacement
#print axioms clone_orientation_cut
end FleetHelpers.WordSampling
