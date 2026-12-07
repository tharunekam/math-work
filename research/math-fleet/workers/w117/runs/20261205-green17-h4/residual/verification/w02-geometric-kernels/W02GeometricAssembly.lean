import W02Geometric00
import W02Geometric01

namespace Green17Bridge.Historical.W02GeometricAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric00.guards ++ W02Geometric01.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric00.excludes cube h
  · exact W02Geometric01.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly
#print axioms Green17Bridge.Historical.W02GeometricAssembly.excludes
