import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree126 : Cert := (.cap 0 [])

theorem coveredSuffix126 : CoversAt 33 18 suffixWords 126 [0] :=
  covers_checked (by decide) tree126 (by decide +kernel)

#print axioms coveredSuffix126
end Erdos142Interval90.SparseMidpoint
