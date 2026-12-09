prelude
import Support26407ForestPhysical
import Support26407PackingConclusion

namespace Support26407ForestConclusion
open Support26407ForestPhysical Support26407PackingConclusion Support26407PackingPrices

/-- For actual ordinary vertices, supplier uniqueness supplies all
structural parts of the row account. The two remaining inequalities concern
only the charges of the actual anchor-free and individually labelled chains. -/
theorem accounts_of_costs (out : List Nat) (r : PriceRow) (nd : out.Nodup)
    (odd : ∀ p ∈ out, p%2=1) (large : ∀ p ∈ out, 1<p)
    (unique : ∀ q ∈ out ++ r.anchors, ∀ p ∈ out, ∀ t ∈ out,
      q ∣ p+1 → q ∣ t+1 → p=t)
    (budgets : let D := Support26407PackingCosts.denominator out
      let c := Support26407PackingCosts.cost out
      ∀ free labelled, PhysicalChains out r.anchors free labelled →
        Force8191Euler.mass c free.flatten ≤ r.weight 0*D ∧
        ∀ pair ∈ labelled, Force8191Euler.mass c pair.2 ≤ r.weight pair.1*D) :
    Accounts out r := by
  obtain ⟨free,labelled,phys⟩ := partition_accounts out r.anchors nd odd large unique
  obtain ⟨freeCap,chainCaps⟩ := budgets free labelled phys
  exact ⟨free.flatten,labelled,phys.cover,freeCap,chainCaps,phys.contained,phys.disjoint⟩

#print axioms accounts_of_costs
end Support26407ForestConclusion
