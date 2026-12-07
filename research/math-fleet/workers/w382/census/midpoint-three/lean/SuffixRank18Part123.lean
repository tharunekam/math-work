import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree123 : Cert := (.cap 0 [])

theorem coveredSuffix123 : CoversAt 33 18 suffixWords 123 [2] :=
  covers_checked (by decide) tree123 (by decide +kernel)

#print axioms coveredSuffix123
end Erdos142Interval90.SparseMidpoint
