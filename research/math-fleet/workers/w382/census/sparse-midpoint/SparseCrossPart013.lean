import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed013 : Cert :=
  (.cap 1061501865445405001319481439 [[34,35],[23,40],[24,41],[1,20],[4,31]])

theorem excludes013 : Refuted 1061501865445401648261234688 [] :=
  reject_checked crossed013 (by decide +kernel)

#print axioms excludes013
end Erdos142Interval90.SparseMidpoint
