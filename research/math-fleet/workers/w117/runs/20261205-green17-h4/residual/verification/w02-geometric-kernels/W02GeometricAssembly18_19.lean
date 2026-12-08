import W02Geometric18
import W02Geometric19

namespace Green17Bridge.Historical.W02GeometricAssembly18_19
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric18.guards ++ W02Geometric19.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric18.excludes cube h
  · exact W02Geometric19.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly18_19
#print axioms Green17Bridge.Historical.W02GeometricAssembly18_19.excludes
