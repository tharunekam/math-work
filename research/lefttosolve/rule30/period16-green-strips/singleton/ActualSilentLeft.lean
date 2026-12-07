import SeedFluxLeft
import DeepCutResult

namespace Rule30SeedFlux

/-- Exact vanishing on the genuine unbounded single-seed orbit. -/
theorem actual_left (t : Nat) :
    Rule30PairFlux.total (fun j => Rule30Flux16.mask (1+j)
      (Rule30PairFlux.pair (settled (j+1)) (settled (j+2))) t) 53451=false :=
  left Rule30DeepCut.row71609 Rule30DeepCut.true_row Rule30DeepCut.loop Rule30DeepCut.first
    Rule30DeepCut.true_53450 Rule30DeepCut.true_53451 t

end Rule30SeedFlux
#print axioms Rule30SeedFlux.actual_left
