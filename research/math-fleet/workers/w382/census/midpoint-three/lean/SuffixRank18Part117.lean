import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree117 : Cert := (.cap 0 [])

theorem coveredSuffix117 : CoversAt 33 18 suffixWords 117 [3,1] :=
  covers_checked (by decide) tree117 (by decide +kernel)

#print axioms coveredSuffix117
end Erdos142Interval90.SparseMidpoint
