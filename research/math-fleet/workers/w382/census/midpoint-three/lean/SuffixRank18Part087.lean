import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree087 : Cert := (.cap 0 [])

theorem coveredSuffix087 : CoversAt 33 18 suffixWords 87 [5,3] :=
  covers_checked (by decide) tree087 (by decide +kernel)

#print axioms coveredSuffix087
end Erdos142Interval90.SparseMidpoint
