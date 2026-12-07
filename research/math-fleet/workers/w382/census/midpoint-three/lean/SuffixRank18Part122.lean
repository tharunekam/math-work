import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree122 : Cert := (.cap 0 [])

theorem coveredSuffix122 : CoversAt 33 18 suffixWords 122 [2,0] :=
  covers_checked (by decide) tree122 (by decide +kernel)

#print axioms coveredSuffix122
end Erdos142Interval90.SparseMidpoint
