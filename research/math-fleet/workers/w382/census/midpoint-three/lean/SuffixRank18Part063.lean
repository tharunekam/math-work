import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree063 : Cert := (.cap 0 [])

theorem coveredSuffix063 : CoversAt 33 18 suffixWords 63 [6] :=
  covers_checked (by decide) tree063 (by decide +kernel)

#print axioms coveredSuffix063
end Erdos142Interval90.SparseMidpoint
