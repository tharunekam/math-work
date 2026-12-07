import Std

namespace ShortBlockPacking

theorem seven_weight_bound (w : Nat) (pair_packing : 7 + 3*w ≤ 109 + 21) : w ≤ 41 := by omega

private theorem small_pair_counts :
    ∀ m : Fin 29, m.val*(m.val-1) < 6*m.val+636 := by decide

theorem support_at_least_twenty_nine (m : Nat)
    (pair_packing : 6*m+636 ≤ m*(m-1)) : 29 ≤ m := by
  apply Classical.byContradiction
  intro bad
  have hm : m < 29 := by omega
  have small := small_pair_counts ⟨m, hm⟩
  change m*(m-1) < 6*m+636 at small
  omega

/-- The numbers count intersections of sizes zero through four with a
hypothetical set of 29 positive directions. -/
theorem restricted_blocks_at_twenty_nine (a b c d e : Nat)
    (blocks : a+b+c+d+e = 109)
    (incidences : b+2*c+3*d+4*e = 353)
    (pair_packing : c+3*d+6*e ≤ 406) :
    a = 0 ∧ b = 0 ∧ c ≤ 1 ∧ 405 ≤ c+3*d+6*e := by omega

theorem weights_at_twenty_nine (w : Nat)
    (lower : 27 ≤ 3*(1+3*w))
    (upper : 2*(1+3*w) ≤ 29) : w = 3 ∨ w = 4 := by omega

theorem number_of_fours_at_twenty_nine (a b : Nat)
    (points : a+b=29) (weight : 3*a+4*b=108) : b=21 := by omega

/-- Twenty-one vertices of weight four would have 273 block incidences but
only 210 available unordered pairs. -/
theorem no_twenty_one_fours (a b c d e : Nat)
    (blocks : a+b+c+d+e=109)
    (incidences : b+2*c+3*d+4*e=273)
    (pair_packing : c+3*d+6*e ≤ 210) : False := by omega

/-- The middle-vertex pair count excludes the sole 434 profile that reaches
the final geometric test. -/
theorem forbidden_middle_pairs (middlePairs : Nat)
    (required : 42*3+15*6 ≤ middlePairs) (available : middlePairs ≤ 210) : False := by omega

theorem disjoint_host_pairs (q meet miss : Nat) (square_bound : q ≤ 432)
    (intersections : 2*meet=9*q+324) (allPairs : meet+miss=5886) :
    3780 ≤ miss := by omega

end ShortBlockPacking

#print axioms ShortBlockPacking.seven_weight_bound
#print axioms ShortBlockPacking.support_at_least_twenty_nine
#print axioms ShortBlockPacking.restricted_blocks_at_twenty_nine
#print axioms ShortBlockPacking.weights_at_twenty_nine
#print axioms ShortBlockPacking.number_of_fours_at_twenty_nine
#print axioms ShortBlockPacking.no_twenty_one_fours
#print axioms ShortBlockPacking.forbidden_middle_pairs
#print axioms ShortBlockPacking.disjoint_host_pairs
