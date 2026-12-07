import Init.Omega

namespace CyclicHyperplaneMoment

theorem size_identity (n p : Nat) (incidences : 364 + 9*n = 4*109 + 9*p) :
    n = 8+p := by omega

theorem size_limits (n p : Nat) (identity : n = 8+p)
    (block_incidence : 9*n + 2*p ≤ 4*p + 2*72) : 8 ≤ n ∧ n ≤ 18 := by omega

theorem required_moment (first orderedPairs population : Int)
    (marks : first = 32*243) (pairs : orderedPairs = 32*31*81)
    (planes : population = 729) :
    first + orderedPairs - 21*first + 104*population = 648 := by omega

theorem pointwise_upper : ∀ i : Fin 7,
    let n : Int := (i.val : Int) + 8
    (n-8)*(n-13) ≤ if i.val = 6 then 6 else 0 := by decide +kernel

theorem scarce_high_sets (moment n14 : Int) (required : moment = 648)
    (majorized : moment ≤ 6*n14) (four_multiplicity : n14 ≤ 4*16) : False := by omega

end CyclicHyperplaneMoment
