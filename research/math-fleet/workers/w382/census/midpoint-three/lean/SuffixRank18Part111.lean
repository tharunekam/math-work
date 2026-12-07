import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree111 : Cert := (.cap 0 [])

theorem coveredSuffix111 : CoversAt 33 18 suffixWords 111 [4] :=
  covers_checked (by decide) tree111 (by decide +kernel)

#print axioms coveredSuffix111
end Erdos142Interval90.SparseMidpoint
