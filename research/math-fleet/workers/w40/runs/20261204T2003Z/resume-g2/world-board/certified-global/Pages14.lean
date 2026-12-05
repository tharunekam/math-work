import Pages13
namespace W40CertifiedGlobal
open W40Joint W40CertifiedWaves
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def b14 : Certified members := advance 0 13 b13 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

end W40CertifiedGlobal
#print axioms W40CertifiedGlobal.b14
