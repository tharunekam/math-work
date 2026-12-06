import RamseyModuleDistinguish
import RamseyModuleMixed

namespace Erdos77Modules

/-- Interchanging the two colors preserves the canonical off-diagonal Ramsey number. -/
theorem ramsey_swap (k l : ℕ) : SimpleGraph.classicalRamsey k l=SimpleGraph.classicalRamsey l k:=by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  apply congrArg sInf
  ext n
  constructor <;> intro h C
  · rcases h Cᶜ with a|b
    · exact Or.inr a
    · exact Or.inl (by simpa only [compl_compl] using b)
  · rcases h Cᶜ with a|b
    · exact Or.inr a
    · exact Or.inl (by simpa only [compl_compl] using b)

theorem symmetric_excess {r b : ℕ} (rr : 2≤r) (bb : 2≤b) :
    r*b+max r b≤SimpleGraph.classicalRamsey (r+1) (b+1) :=by
  have a:=linear_excess (Nat.lt_of_lt_of_le (by decide : 0<2) rr) bb
  have z:=linear_excess (Nat.lt_of_lt_of_le (by decide : 0<2) bb) rr
  rw [ramsey_swap (b+1) (r+1),Nat.mul_comm b r] at z
  rcases le_total r b with small|large
  · simpa only [max_eq_right small] using z
  · simpa only [max_eq_left large] using a

/-- Every mixed induced subgraph whose order is bounded by the product of
its two clique numbers has at least max(r,b)−1 distinguishing outsiders. -/
theorem witnesses_for_product_bounded_subset {X : Type*} [Fintype X]
    (A : SimpleGraph X) (M : Finset X) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card X+1)
    (red : A.CliqueFree k) (blue : Aᶜ.CliqueFree l) :
    let H:=A.induce (M : Set X)
    2≤H.cliqueNum → 2≤Hᶜ.cliqueNum → M.card≤H.cliqueNum*Hᶜ.cliqueNum →
      max H.cliqueNum Hᶜ.cliqueNum-1≤(distinguishers A M).card :=by
  let H:=A.induce (M : Set X)
  change 2≤H.cliqueNum → 2≤Hᶜ.cliqueNum → M.card≤H.cliqueNum*Hᶜ.cliqueNum → _
  intro r b product
  have defic:= (every_subset_deficits A M critical red blue).1
  change max H.cliqueNum Hᶜ.cliqueNum-1≤(distinguishers A M).card
  have amp:=symmetric_excess r b
  have both : H.cliqueNum*Hᶜ.cliqueNum+max H.cliqueNum Hᶜ.cliqueNum≤M.card+(distinguishers A M).card+1 :=
    amp.trans defic
  omega

end Erdos77Modules

#print axioms Erdos77Modules.ramsey_swap
#print axioms Erdos77Modules.symmetric_excess
#print axioms Erdos77Modules.witnesses_for_product_bounded_subset
