import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed007 : Cert :=
  (.cap 1061501865445404992191632383 [[9,24],[23,40],[12,35],[5,31],[7,34],[0,2,3],[8,15,22]])

theorem excludes007 : Refuted 1061501865445401639671300098 [33] :=
  reject_checked crossed007 (by decide +kernel)

#print axioms excludes007
end Erdos142Interval90.SparseMidpoint
