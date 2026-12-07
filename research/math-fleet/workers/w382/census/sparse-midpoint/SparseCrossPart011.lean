import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed011 : Cert :=
  (.fork 40 (.fork 41 (.cap 1061501865445401154102739039 [[34,35],[2,30],[4,31],[1,29],[6,15,24],[14,17,20,23]]) (.cap 1061501865445403353108037727 [[34,35],[15,28],[4,31],[1,29]])) (.cap 1061501865445404452628643935 [[34,35],[17,31],[24,41],[4,22],[1,29]]))

theorem excludes011 : Refuted 1061501865445401098505420800 [42, 39] :=
  reject_checked crossed011 (by decide +kernel)

#print axioms excludes011
end Erdos142Interval90.SparseMidpoint
