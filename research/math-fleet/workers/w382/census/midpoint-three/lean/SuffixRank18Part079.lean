import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree079 : Cert := (.cap 0 [])

theorem coveredSuffix079 : CoversAt 33 18 suffixWords 79 [5,4] :=
  covers_checked (by decide) tree079 (by decide +kernel)

#print axioms coveredSuffix079
end Erdos142Interval90.SparseMidpoint
