prelude
import Level18W154Transfer

/-! Verify the exact hypotheses needed to instantiate the W154 terminal tests. -/
open Level18RouteCriterion Level18W154Transfer
example {F : PathTest} {E : Nat → Prop} {e : Nat} (eqs : PathEquations F)
    (laws : Implications F E e) (domain : ∀ w ∈ Extended53Routes.rows, ∀ p ∈ localVertices w, E p)
    {d q : Nat} (entry : (d,q) ∈ ExtendedSeed53.seeds) : e % (2*(262144*d)) ≠ 262144*d :=
  Level18W154Transfer.exclusions eqs laws domain entry
#print axioms Level18W154Transfer.exclusions
