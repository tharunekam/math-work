import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed006 : Cert :=
  (.fork 41 (.cap 1061501865445402794780038141 [[2,30],[7,34],[9,24],[8,35],[5,31],[19,40],[15,22,29],[12,20,28]]) (.cap 1061501865445404993785467901 [[15,28],[23,40],[12,35],[5,31],[7,34],[2,30],[9,19,29]]))

theorem excludes006 : Refuted 1061501865445401639671300096 [1, 33] :=
  reject_checked crossed006 (by decide +kernel)

#print axioms excludes006
end Erdos142Interval90.SparseMidpoint
