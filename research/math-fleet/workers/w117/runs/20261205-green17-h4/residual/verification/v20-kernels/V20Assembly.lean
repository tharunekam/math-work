import V20Terminal1950
import V20Terminal1951
import V20Terminal1952

namespace Green17Bridge.Historical.V20Assembly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) :=
  V20Terminal1950.guards ++ V20Terminal1951.guards ++ V20Terminal1952.guards

theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube := by
  intro cube h
  simp only [guards, List.mem_append] at h
  rcases h with (h | h) | h
  · exact V20Terminal1950.excludes cube h
  · exact V20Terminal1951.excludes cube h
  · exact V20Terminal1952.excludes cube h

end Green17Bridge.Historical.V20Assembly

#print axioms Green17Bridge.Historical.V20Assembly.excludes
