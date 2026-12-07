import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree121 : Cert := (.cap 0 [])

theorem coveredSuffix121 : CoversAt 33 18 suffixWords 121 [2,1] :=
  covers_checked (by decide) tree121 (by decide +kernel)

#print axioms coveredSuffix121
end Erdos142Interval90.SparseMidpoint
