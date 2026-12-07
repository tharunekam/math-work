import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree015 : Cert := (.cap 0 [])

theorem coveredSuffix015 : CoversAt 33 18 suffixWords 15 [6,5,4] :=
  covers_checked (by decide) tree015 (by decide +kernel)

#print axioms coveredSuffix015
end Erdos142Interval90.SparseMidpoint
