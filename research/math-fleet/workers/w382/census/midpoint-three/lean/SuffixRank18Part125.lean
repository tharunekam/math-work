import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree125 : Cert := (.cap 0 [])

theorem coveredSuffix125 : CoversAt 33 18 suffixWords 125 [1] :=
  covers_checked (by decide) tree125 (by decide +kernel)

#print axioms coveredSuffix125
end Erdos142Interval90.SparseMidpoint
