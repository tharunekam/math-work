import SettledPhysical
import ActualSilentLeft
import ActualSilentRight

namespace Rule30SeedFlux

open Rule30LeftSeed
open Rule30DeepCut (row71609 true_row loop)

/-- Every entry used in the settled profile agrees with the actual singleton at every
later physical time, including the white exterior at j=0. -/
theorem settled_physical (j n : Nat) (hj : j≤53562) :
    settled j (71609+n)=physical 1 (71609+n) ((j:Int)-1-((71609+n:Nat):Int)) :=
  settled_physical_of_return row71609 true_row loop j n hj

private theorem singleton : Rule30DyadicAnd.Seed (physical 1) := by
  intro i
  change Rule30Packed.read 1 (i+(0:Int))=decide (i=0)
  simpa only [Int.add_zero] using Rule30Packed.read_singleton i

/-- The two finite Green sums both vanish on the same unbounded singleton orbit. -/
theorem actual_both (t : Nat) :
    Rule30PairFlux.total (fun j => Rule30Flux16.mask (1+j)
      (Rule30PairFlux.pair (settled (j+1)) (settled (j+2))) t) 53451=false ∧
    Rule30PairFlux.total (fun j => Rule30Flux16.mask (2+j)
      (Rule30PairFlux.pair (Rule30NewtonPhysical.diag (physical 1) j)
        (Rule30NewtonPhysical.diag (physical 1) (j+1))) t) 3=false :=
  ⟨actual_left t,Rule30TrueRight.actual_right (physical 1) singleton (physical_rule 1) t⟩

end Rule30SeedFlux
#print axioms Rule30SeedFlux.settled_physical
#print axioms Rule30SeedFlux.actual_both
