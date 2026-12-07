import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree085 : Cert := (.cap 0 [])

theorem coveredSuffix085 : CoversAt 33 18 suffixWords 85 [5,3,1] :=
  covers_checked (by decide) tree085 (by decide +kernel)

#print axioms coveredSuffix085
end Erdos142Interval90.SparseMidpoint
