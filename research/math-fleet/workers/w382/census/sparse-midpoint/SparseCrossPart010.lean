import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed010 : Cert :=
  (.cap 1061501865445409331714976863 [[10,34],[11,35],[13,29],[15,24],[4,31],[2,30],[16,40],[14,39],[17,41],[18,23,28]])

theorem excludes010 : Refuted 1061501865445405427832455168 [36] :=
  reject_checked crossed010 (by decide +kernel)

#print axioms excludes010
end Erdos142Interval90.SparseMidpoint
