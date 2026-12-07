prelude
import FleetHelpers.HoleSensitiveCloning

namespace FleetHelpers.LexicographicCloning
open WordSampling

/-- A nonempty family with a bounded natural-valued rank has a maximum-rank
representative. The family itself may be infinite. -/
theorem bounded_maximum {T : Type} (good : T → Prop) (rank : T → Nat) :
    ∀ bound : Nat, (∃ x, good x) → (∀ x, good x → rank x ≤ bound) →
      ∃ x, good x ∧ ∀ y, good y → rank y ≤ rank x := by
  intro bound
  induction bound with
  | zero =>
    intro inhabited upper
    rcases inhabited with ⟨x, hx⟩
    refine ⟨x, hx, ?_⟩
    intro y hy
    have boundY := upper y hy
    omega
  | succ bound ih =>
    intro inhabited upper
    rcases Classical.em (∃ x, good x ∧ rank x = bound + 1) with attained | unattained
    · rcases attained with ⟨x, hx, value⟩
      refine ⟨x, hx, ?_⟩
      intro y hy
      have boundY := upper y hy
      omega
    · apply ih inhabited
      intro x hx
      have boundX := upper x hx
      have strict : rank x ≠ bound + 1 := by
        intro equality
        exact unattained ⟨x, hx, equality⟩
      omega

/-- Exact pair-score change when the first position is replaced by a copy
of the second, for a symmetric loop-free pair score. -/
theorem pair_clone_difference {C : Type} (edge : List C → Int) (a b : C) (w : List C)
    (symmetric : edge [a, b] = edge [b, a]) (noLoop : edge [b, b] = 0) :
    subscore 2 edge (b :: b :: w) - subscore 2 edge (a :: b :: w) =
      subscore 1 (fun v => edge (b :: v)) (a :: w)
        - subscore 1 (fun v => edge (a :: v)) (b :: w) - edge [a, b] := by
  simp only [subscore, Nat.reduceAdd, noLoop]
  rw [← symmetric]
  omega

theorem arc_difference_bound (oldDegree newDegree removedPair difference : Int)
    (nonnegative : 0 ≤ oldDegree) (newNeighbours : newDegree - removedPair ≤ 11)
    (identity : difference = newDegree - oldDegree - removedPair) : difference ≤ 11 := by
  omega

/-- Choose a maximum-arc representative from the entire score-161, five-hole
family. Its clones cannot increase 72F-12H+A. -/
theorem maximal_arc_clone (newScore newHoles arcDifference : Int)
    (scoreBound : newScore ≤ 161) (holesNonnegative : 0 ≤ newHoles)
    (equalityHoles : newScore = 161 → 5 ≤ newHoles)
    (arcBound : arcDifference ≤ 11)
    (maximumArcs : newScore = 161 → newHoles = 5 → arcDifference ≤ 0) :
    72 * (newScore - 161) - 12 * (newHoles - 5) + arcDifference ≤ 0 := by
  by_cases scoreEquality : newScore = 161
  · have holeBound := equalityHoles scoreEquality
    by_cases holeEquality : newHoles = 5
    · have arcMaximum := maximumArcs scoreEquality holeEquality
      omega
    · omega
  · omega

/-- Directed row form of the lexicographic clone inequality. Its use assumes
the maximum-arc representative selected in maximal_arc_clone. -/
theorem orientation_cut
    (n outgoingI incomingI outgoingJ incomingJ forks holes arcIJ arcJI
      slackI slackJ holeI holeJ g gamma q arcDifference : Int)
    (repeatedDegree : g = 156 * outgoingJ + 84 * incomingJ - 84 * (n - 1))
    (removedPair : gamma = 84 * arcIJ + 156 * arcJI - 84)
    (pairDegree : q = 72 * (n - 2) - 72 * forks - 156 * holes)
    (arcIdentity : arcDifference = outgoingJ + incomingJ - outgoingI - incomingI - arcIJ - arcJI)
    (maximal : g - gamma - q + 72 * (slackJ - slackI)
      - 12 * (holeJ - holeI) + arcDifference ≤ 0) :
    157 * outgoingJ + 85 * incomingJ + 72 * forks - outgoingI - incomingI
      - 85 * arcIJ - 157 * arcJI ≤
      156 * (n - 2) - 156 * holes + 72 * (slackI - slackJ) - 12 * holeI + 12 * holeJ := by
  omega

#print axioms bounded_maximum
#print axioms pair_clone_difference
#print axioms arc_difference_bound
#print axioms maximal_arc_clone
#print axioms orientation_cut
end FleetHelpers.LexicographicCloning
