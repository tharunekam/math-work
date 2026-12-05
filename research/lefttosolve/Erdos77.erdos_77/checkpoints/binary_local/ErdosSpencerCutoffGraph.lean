import ErdosSpencerExactGraph
import ErdosSpencerCutoff

namespace Erdos77SpencerExact

theorem cutoff_lt_diagonalRamsey {k : ℕ} (hk : 3≤k) : cutoff k<SimpleGraph.diagonalRamsey k :=by
  obtain ⟨size,proof⟩:=cutoff_feasible hk
  exact canonical_integer (by omega) size proof

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.cutoff_lt_diagonalRamsey
