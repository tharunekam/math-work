import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree047 : Cert := (.cap 0 [])

theorem coveredSuffix047 : CoversAt 33 18 suffixWords 47 [6,4] :=
  covers_checked (by decide) tree047 (by decide +kernel)

#print axioms coveredSuffix047
end Erdos142Interval90.SparseMidpoint
