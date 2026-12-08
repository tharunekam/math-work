import W02Geometric12
import W02Geometric13

namespace Green17Bridge.Historical.W02GeometricAssembly12_13
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric12.guards ++ W02Geometric13.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric12.excludes cube h
  · exact W02Geometric13.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly12_13
#print axioms Green17Bridge.Historical.W02GeometricAssembly12_13.excludes
