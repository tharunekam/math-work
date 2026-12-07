import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed009 : Cert :=
  (.cap 1061501865445404933674019935 [[10,34],[4,31],[11,35],[24,41],[2,30],[19,40],[13,29],[1,20],[18,23,28]])

theorem excludes009 : Refuted 1061501865445401579541757952 [42, 36] :=
  reject_checked crossed009 (by decide +kernel)

#print axioms excludes009
end Erdos142Interval90.SparseMidpoint
