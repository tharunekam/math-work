import Begin
namespace W40CertifiedGlobal
open W40Joint W40CertifiedWaves
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def b1 : Certified members := advance 0 0 initial (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b2 : Certified members := advance 0 1 b1 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b3 : Certified members := advance 0 2 b2 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b4 : Certified members := advance 0 3 b3 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b5 : Certified members := advance 0 4 b4 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b6 : Certified members := advance 0 5 b5 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b7 : Certified members := advance 0 6 b6 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b8 : Certified members := advance 0 7 b7 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b9 : Certified members := advance 0 8 b8 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b10 : Certified members := advance 0 9 b9 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b11 : Certified members := advance 0 10 b10 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b12 : Certified members := advance 0 11 b11 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b13 : Certified members := advance 0 12 b12 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b14 : Certified members := advance 0 13 b13 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

def b15 : Certified members := advance 0 14 b14 (by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce)

end W40CertifiedGlobal
#print axioms W40CertifiedGlobal.b15
