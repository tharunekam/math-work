import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def crossed111 : Cert :=
  (.fork 29 (.fork 16 (.fork 33 (.cap 1149720952365392595222410799 [[26,38],[12,28],[10,27],[23,40],[3,21],[1,5,9,13]]) (.cap 1149720952365392603812336655 [[21,27],[26,38],[12,28],[23,40]])) (.cap 1149720952365391228349134383 [[12,28],[10,27],[3,21],[13,33],[2,9,23]])) (.cap 1149720952365392587169412652 [[23,26],[9,19],[16,30],[12,28],[10,27],[3,21]]))

theorem excludes111 : Refuted 1149720952365391202098348032 [20] :=
  reject_checked crossed111 (by decide +kernel)

#print axioms excludes111
end Erdos142Interval90.SparseMidpoint
