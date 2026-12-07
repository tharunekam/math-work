module
prelude
public import UnfoldedGapBanach
public import UniformIntervalDensity

@[expose] public section
namespace Erdos41.UnfoldedGapUniform

/-- Convergence to zero is uniform over every translated interval start. -/
theorem density (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (inf : A.Infinite) :
    TendstoUniformly (fun H K : Nat =>
      ((UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard : ℝ) / ((H+1:Nat):ℝ))
      (fun _ => (0:ℝ)) Filter.atTop :=
  UniformIntervalDensity.convergence _ (UnfoldedGapBanach.zero A B inf)

end Erdos41.UnfoldedGapUniform
#print axioms Erdos41.UnfoldedGapUniform.density
