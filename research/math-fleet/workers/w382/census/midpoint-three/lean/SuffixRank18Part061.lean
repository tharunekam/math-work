import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree061 : Cert := (.cap 0 [])

theorem coveredSuffix061 : CoversAt 33 18 suffixWords 61 [6,1] :=
  covers_checked (by decide) tree061 (by decide +kernel)

#print axioms coveredSuffix061
end Erdos142Interval90.SparseMidpoint
