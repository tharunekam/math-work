import PhysicalStates133x144

/-! Canonical Erdős 107 proof component PhysicalStates145x147. -/
namespace W40WaveTape
open W40Joint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b145 := advance b144 144 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b146 := advance b145 145 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b147 := advance b146 146 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
end W40WaveTape
#print axioms W40WaveTape.b147
