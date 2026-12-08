import W02Geometric10
import W02Geometric11

namespace Green17Bridge.Historical.W02GeometricAssembly10_11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric10.guards ++ W02Geometric11.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric10.excludes cube h
  · exact W02Geometric11.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly10_11
#print axioms Green17Bridge.Historical.W02GeometricAssembly10_11.excludes
