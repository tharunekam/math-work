import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree094 : Cert := (.cap 0 [])

theorem coveredSuffix094 : CoversAt 33 18 suffixWords 94 [5,0] :=
  covers_checked (by decide) tree094 (by decide +kernel)

#print axioms coveredSuffix094
end Erdos142Interval90.SparseMidpoint
