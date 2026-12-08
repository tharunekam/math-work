import W02Geometric06
import W02Geometric07

namespace Green17Bridge.Historical.W02GeometricAssembly06_07
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric06.guards ++ W02Geometric07.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric06.excludes cube h
  · exact W02Geometric07.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly06_07
#print axioms Green17Bridge.Historical.W02GeometricAssembly06_07.excludes
