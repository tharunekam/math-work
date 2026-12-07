import SparseEighteenBase

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def tree060 : Cert := (.cap 0 [])

theorem coveredSuffix060 : CoversAt 33 18 suffixWords 60 [6,1,0] :=
  covers_checked (by decide) tree060 (by decide +kernel)

#print axioms coveredSuffix060
end Erdos142Interval90.SparseMidpoint
