import Std

/-!
Finite and arithmetic components of the edit distance from a TD(6,11)
to a Steiner 2-(66,6,1) design on its six groups. The incidence counts
used as inputs are derived separately in the accompanying geometric proof.
-/
namespace MO460505.TransversalDistance

/-- For a nonempty part of a partition of at most six outside points, the
saving against listing singletons is at most the number of pairs it uses. -/
theorem partitionPart : ∀ m : Fin 7, m.val - 1 ≤ m.val * (m.val - 1) / 2 := by
  decide +kernel

/-- With five points of a group on a common row there are 30 cross incidences
and at most 15 available pairs on the six remaining points. The local incidence
sum over rows of size at least two fits in the 22+d residual incidences. -/
theorem fiveCutoff (d crossingRows : Nat)
    (partitionSavings : 30 ≤ crossingRows + 15)
    (localIncidences : 5 + 30 + crossingRows ≤ 22 + d) : 28 ≤ d := by
  omega

/-- With six points of a group on a row the outside has five points and ten pairs. -/
theorem sixCutoff (d crossingRows : Nat)
    (partitionSavings : 30 ≤ crossingRows + 10)
    (localIncidences : 6 + 30 + crossingRows ≤ 22 + d) : 34 ≤ d := by
  omega

/-- For the degree of a point relative to seven chosen four-subsets.
Summing across eleven points gives 4*28 ≤ 66 plus the ordered coincidences. -/
theorem pointDegree : ∀ r : Fin 8, 4 * r.val ≤ r.val * (r.val - 1) + 6 := by
  decide +kernel

theorem sevenFoursImpossible (orderedCoincidences : Nat)
    (pointLower : 4 * 28 ≤ orderedCoincidences + 6 * 11)
    (rowUpper : orderedCoincidences ≤ 7 * 6) : False := by
  omega

/-- All parts of a remaining row have size at most four. The first three
cases are precisely the partitions with at least six internal pairs. -/
theorem rowShape (ones twos threes fours : Nat)
    (size : ones + 2 * twos + 3 * threes + 4 * fours = 6) :
    (ones = 0 ∧ twos = 1 ∧ threes = 0 ∧ fours = 1) ∨
    (ones = 2 ∧ twos = 0 ∧ threes = 0 ∧ fours = 1) ∨
    (ones = 0 ∧ twos = 0 ∧ threes = 2 ∧ fours = 0) ∨
    twos + 3 * threes + 6 * fours ≤ 5 := by
  by_cases hf : fours = 0
  · have ht : threes = 0 ∨ threes = 1 ∨ threes = 2 := by omega
    rcases ht with h | h | h <;> omega
  · have h1 : fours = 1 := by omega
    have ht : threes = 0 := by omega
    have hw : twos = 0 ∨ twos = 1 := by omega
    rcases hw with h | h <;> omega

/-- If at most twenty-seven original transversals are omitted, all of
the global within-group-pair inequalities are equalities. -/
theorem globalEquality (d n42 n411 n33 other otherPairs : Nat)
    (small : d ≤ 27)
    (rowCount : n42 + n411 + n33 + other = 22 + d)
    (withinPairs : 7*n42 + 6*n411 + 6*n33 + otherPairs = 330)
    (fourCount : n42 + n411 ≤ 36) (smallPairs : otherPairs ≤ 5*other) :
    d = 27 ∧ n42 = 36 ∧ n411 = 0 ∧ n33 = 13 ∧ other = 0 := by
  omega

/-- Every group in the equality case would have six 4-parts. Its
remaining 2- and 3-parts cannot simultaneously cover the pairs and the
incidences left in its eleven points. -/
theorem equalityGroupImpossible (twos threes : Nat)
    (pairs : 36 + twos + 3*threes = 55)
    (incidences : 24 + 2*twos + 3*threes = 49) : False := by
  omega

/-- The count hypotheses are only required in the small-edit case:
the five- and six-intersection cutoffs imply that this is where the
four-part row cap applies. The equality-case group counts are the residual
incidences and pair counts of any one of the six groups. -/
theorem atLeastTwentyEight (d : Nat)
    (smallCase : d ≤ 27 → ∃ n42 n411 n33 other otherPairs : Nat,
      n42 + n411 + n33 + other = 22 + d ∧
      7*n42 + 6*n411 + 6*n33 + otherPairs = 330 ∧
      n42 + n411 ≤ 36 ∧ otherPairs ≤ 5*other ∧
      (d = 27 → n42 = 36 → n411 = 0 → n33 = 13 → other = 0 →
       ∃ twos threes : Nat,
          36 + twos + 3*threes = 55 ∧ 24 + 2*twos + 3*threes = 49)) :
    28 ≤ d := by
  by_cases hd : d ≤ 27
  · obtain ⟨a, b, c, o, x, hr, hp, hf, ho, terminal⟩ := smallCase hd
    obtain ⟨eqd, eqa, eqb, eqc, eqo⟩ := globalEquality d a b c o x hd hr hp hf ho
    obtain ⟨u, v, hu, hv⟩ := terminal eqd eqa eqb eqc eqo
    exact False.elim (equalityGroupImpossible u v hu hv)
  · omega

#print axioms partitionPart
#print axioms fiveCutoff
#print axioms sixCutoff
#print axioms pointDegree
#print axioms sevenFoursImpossible
#print axioms rowShape
#print axioms globalEquality
#print axioms equalityGroupImpossible
#print axioms atLeastTwentyEight
end MO460505.TransversalDistance
