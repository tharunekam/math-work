import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed115 : Cert :=
  (.cap 1149720952365373639972557837 [[30,31],[24,28],[21,27],[10,34],[0,29],[17,23,26]])

theorem excludes115 : Refuted 1149720952365373618503286784 [] :=
  reject_checked crossed115 (by decide +kernel)

#print axioms excludes115
end Erdos142Interval90.SparseMidpoint
