import Std

namespace ShortMultiplicityCode

private theorem at_most_twenty :
    ∀ t : Fin 21, t.val * (t.val - 1) + 74 < 432 + 2 * t.val := by decide

/-- A hyperplane of the regular ternary candidate contains at most 17 vector
hosts. The first arithmetic premise counts nonshort directions. The second
uses the uniqueness of the host on a pair of shorts counted within the section. -/
theorem hyperplane_hosts_at_most_seventeen (a t : Nat)
    (nonshort_count : t + 7 * a ≤ 146)
    (short_pair_count : 24 * a + 2 * t ≤ t * (t - 1) + 74) : a ≤ 17 := by
  by_cases bound : a ≤ 17
  · exact bound
  · have ha : 18 ≤ a := by omega
    have ht : t < 21 := by omega
    have small := at_most_twenty ⟨t, ht⟩
    change t * (t - 1) + 74 < 432 + 2 * t at small
    omega

/-- Every nonzero word of the short multiplicity code has at least 33
nonzero coordinates. Its weight and hyperplane host count sum to 84
when the latter is multiplied by three. -/
theorem word_weight_at_least_thirty_three (a t weight : Nat)
    (nonshort_count : t + 7 * a ≤ 146)
    (short_pair_count : 24 * a + 2 * t ≤ t * (t - 1) + 74)
    (weight_count : weight + 3 * a = 84) : 33 ≤ weight := by
  have := hyperplane_hosts_at_most_seventeen a t nonshort_count short_pair_count
  omega

end ShortMultiplicityCode

#print axioms ShortMultiplicityCode.hyperplane_hosts_at_most_seventeen
#print axioms ShortMultiplicityCode.word_weight_at_least_thirty_three
