import Fractional83
import Exact83

/-! The checked fractional relaxation covers all 216 sites while every integral
one-residue-per-prime assignment leaves a hole. -/

namespace Fleet687.Fractional83

theorem strict_fractional_integrality_gap :
    (∀ p ∈ primes, selected p ≤ 120) ∧
    (∀ n ∈ List.range 217, 0<n → 120 ≤ covered n) ∧
    ¬ Green46.IsCoveredByResidues 83 216 :=
  ⟨prime_budget, every_site, Fleet687.Exact83.not_cover_upper⟩

#print axioms strict_fractional_integrality_gap

end Fleet687.Fractional83
