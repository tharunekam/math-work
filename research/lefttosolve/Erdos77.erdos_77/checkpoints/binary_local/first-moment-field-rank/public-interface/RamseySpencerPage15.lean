module
prelude
public import RamseySpencerFiniteRules

public section

namespace Erdos77RamseyEntropy

theorem spencer_page_15 : ∀ i : Fin 6, spencerFiniteCert (242+i.val)=true := by
  decide +kernel

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_page_15
