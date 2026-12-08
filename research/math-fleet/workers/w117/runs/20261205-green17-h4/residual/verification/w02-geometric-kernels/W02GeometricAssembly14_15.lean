import W02Geometric14
import W02Geometric15

namespace Green17Bridge.Historical.W02GeometricAssembly14_15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric14.guards ++ W02Geometric15.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric14.excludes cube h
  · exact W02Geometric15.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly14_15
#print axioms Green17Bridge.Historical.W02GeometricAssembly14_15.excludes
