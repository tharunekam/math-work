module
prelude
public import RamseySpencerFiniteRules

public section

namespace Erdos77RamseyEntropy

theorem spencer_page_13 : ∀ i : Fin 16, spencerFiniteCert (210+i.val)=true := by
  decide +kernel

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_page_13
