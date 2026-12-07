import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree124 : Cert := (.cap 0 [])

theorem coveredSuffix124 : CoversAt 33 18 suffixWords 124 [1,0] :=
  covers_checked (by decide) tree124 (by decide +kernel)

#print axioms coveredSuffix124
end Erdos142Interval90.SparseMidpoint
