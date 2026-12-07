import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree120 : Cert := (.cap 0 [])

theorem coveredSuffix120 : CoversAt 33 18 suffixWords 120 [2,1,0] :=
  covers_checked (by decide) tree120 (by decide +kernel)

#print axioms coveredSuffix120
end Erdos142Interval90.SparseMidpoint
