module
prelude
public import RamseySpencerFiniteRules

public section

namespace Erdos77RamseyEntropy

theorem spencer_page_06 : ∀ i : Fin 16, spencerFiniteCert (98+i.val)=true := by
  decide +kernel

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_page_06
