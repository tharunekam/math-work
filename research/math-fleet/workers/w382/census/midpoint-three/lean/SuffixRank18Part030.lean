import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree030 : Cert := (.cap 0 [])

theorem coveredSuffix030 : CoversAt 33 18 suffixWords 30 [6,5,0] :=
  covers_checked (by decide) tree030 (by decide +kernel)

#print axioms coveredSuffix030
end Erdos142Interval90.SparseMidpoint
