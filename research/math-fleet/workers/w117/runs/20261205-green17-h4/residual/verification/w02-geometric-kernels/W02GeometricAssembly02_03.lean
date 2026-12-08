import W02Geometric02
import W02Geometric03

namespace Green17Bridge.Historical.W02GeometricAssembly02_03
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := W02Geometric02.guards ++ W02Geometric03.guards

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact W02Geometric02.excludes cube h
  · exact W02Geometric03.excludes cube h

end Green17Bridge.Historical.W02GeometricAssembly02_03
#print axioms Green17Bridge.Historical.W02GeometricAssembly02_03.excludes
