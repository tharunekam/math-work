import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree062 : Cert := (.cap 0 [])

theorem coveredSuffix062 : CoversAt 33 18 suffixWords 62 [6,0] :=
  covers_checked (by decide) tree062 (by decide +kernel)

#print axioms coveredSuffix062
end Erdos142Interval90.SparseMidpoint
