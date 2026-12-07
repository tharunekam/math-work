import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree031 : Cert := (.cap 0 [])

theorem coveredSuffix031 : CoversAt 33 18 suffixWords 31 [6,5] :=
  covers_checked (by decide) tree031 (by decide +kernel)

#print axioms coveredSuffix031
end Erdos142Interval90.SparseMidpoint
