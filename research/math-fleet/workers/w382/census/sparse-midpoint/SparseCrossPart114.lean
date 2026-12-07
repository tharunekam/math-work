import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed114 : Cert :=
  (.fork 28 (.fork 29 (.fork 3 (.fork 10 (.cap 1149720952365373630577324581 [[2,31],[17,23,26],[12,16,24],[13,27,34]]) (.cap 1149720952365373613397456421 [[0,30],[2,31],[13,16,19],[17,23,26]])) (.cap 1149720952365373629501486637 [[10,34],[2,31],[17,23,26],[12,16,24]])) (.cap 1149720952365373631114196524 [[9,19],[2,31],[10,34],[3,21],[23,26],[12,16,24]])) (.fork 30 (.cap 1149720952365373630292112940 [[3,21],[10,34],[2,31],[25,26,27],[9,19,29]]) (.cap 1149720952365373614118876708 [[27,29],[12,21],[2,31]])))

theorem excludes114 : Refuted 1149720952365373609913352192 [33] :=
  reject_checked crossed114 (by decide +kernel)

#print axioms excludes114
end Erdos142Interval90.SparseMidpoint
