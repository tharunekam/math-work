import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree093 : Cert := (.cap 0 [])

theorem coveredSuffix093 : CoversAt 33 18 suffixWords 93 [5,1] :=
  covers_checked (by decide) tree093 (by decide +kernel)

#print axioms coveredSuffix093
end Erdos142Interval90.SparseMidpoint
