import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed107 : Cert :=
  (.cap 1149720952365392602243145119 [[21,27],[31,44],[11,25],[8,24],[10,34],[4,30],[0,28],[1,29],[2,7,12,17]])

theorem excludes107 : Refuted 1149720952365374713718898688 [32] :=
  reject_checked crossed107 (by decide +kernel)

#print axioms excludes107
end Erdos142Interval90.SparseMidpoint
