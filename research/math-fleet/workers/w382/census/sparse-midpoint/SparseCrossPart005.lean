import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed005 : Cert :=
  (.cap 1061501865445408842076247039 [[15,28],[14,34],[1,29],[12,35],[4,31],[22,42],[2,30],[16,40],[5,23],[0,3,6,9]])

theorem excludes005 : Refuted 1061501865445403288938741760 [39, 33] :=
  reject_checked crossed005 (by decide +kernel)

#print axioms excludes005
end Erdos142Interval90.SparseMidpoint
