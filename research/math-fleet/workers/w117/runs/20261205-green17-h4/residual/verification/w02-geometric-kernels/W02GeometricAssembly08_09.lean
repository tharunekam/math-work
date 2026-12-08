import W02Geometric08
import W02Geometric09

namespace Green17Bridge.Historical.W02GeometricAssembly08_09
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric08.guards ++ W02Geometric09.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric08.excludes cube h
  · exact W02Geometric09.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly08_09
#print axioms Green17Bridge.Historical.W02GeometricAssembly08_09.excludes
