import W02Geometric16
import W02Geometric17

namespace Green17Bridge.Historical.W02GeometricAssembly16_17
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric16.guards ++ W02Geometric17.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric16.excludes cube h
  · exact W02Geometric17.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly16_17
#print axioms Green17Bridge.Historical.W02GeometricAssembly16_17.excludes
