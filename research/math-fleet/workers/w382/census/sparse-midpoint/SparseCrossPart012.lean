import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed012 : Cert :=
  (.cap 1061501865445408850678366303 [[34,35],[24,30],[17,31],[23,40],[1,29],[15,28,41]])

theorem excludes012 : Refuted 1061501865445405496551931904 [39] :=
  reject_checked crossed012 (by decide +kernel)

#print axioms excludes012
end Erdos142Interval90.SparseMidpoint
