import SeedSieveResidueCover53e6
import SeedSuccessorSieve53e6
import Level18ProductLaws

namespace SeedSuccessorSieve53e6

/-- Apply the exclusion to an ordinary prime divisor with the level-18
    component product and the exact 53-adic exponent in its successor. -/
theorem product_cofactor_gt_5000 {n q c s : Nat}
    (components : Level18ProductLaws.Components n) (prime : Ordinary q) (qn : q ∣ n)
    (res : q % 524288 = 1) (divisor : q ∣ 53^786432 + 1)
    (form : q + 1 = 2 * c * 53^s) (exact53 : ¬ 53^(s+1) ∣ q+1) : 5000 < c := by
  have q4 : q % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 524288), res]
  obtain ⟨three, five, odd53, factors, squarefree⟩ :=
    Level18ProductLaws.cofactorFacts components prime qn q4 form exact53
  have pass := passes_of_factors (Level18ProductLaws.laws components)
    three five odd53 factors squarefree
  have big := prime.1
  exact cofactor_gt_5000 (by omega) divisor res form pass

end SeedSuccessorSieve53e6
