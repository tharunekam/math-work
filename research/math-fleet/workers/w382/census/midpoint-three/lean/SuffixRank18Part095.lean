import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree095 : Cert := (.cap 0 [])

theorem coveredSuffix095 : CoversAt 33 18 suffixWords 95 [5] :=
  covers_checked (by decide) tree095 (by decide +kernel)

#print axioms coveredSuffix095
end Erdos142Interval90.SparseMidpoint
