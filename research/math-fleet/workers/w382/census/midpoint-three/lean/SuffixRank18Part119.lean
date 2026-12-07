import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree119 : Cert := (.cap 0 [])

theorem coveredSuffix119 : CoversAt 33 18 suffixWords 119 [3] :=
  covers_checked (by decide) tree119 (by decide +kernel)

#print axioms coveredSuffix119
end Erdos142Interval90.SparseMidpoint
