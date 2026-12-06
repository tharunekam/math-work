import V16Unit00
import V16Unit01
import V16Unit02
import V16Unit03
import V16Unit04
import V16Unit05
import V16Terminal1839

namespace Green17Bridge.Historical.V16UnitAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guards : List (List (Literal Nat)) := V16Unit00.guards ++ (V16Unit01.guards ++ (V16Unit02.guards ++ (V16Unit03.guards ++ (V16Unit04.guards ++ (V16Unit05.guards ++ (V16Terminal1839.guards))))))

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ guards) : ExcludesCube counterexampleCNF cube := by
  simp only [guards, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h
  · exact V16Unit00.excludes cube h
  · exact V16Unit01.excludes cube h
  · exact V16Unit02.excludes cube h
  · exact V16Unit03.excludes cube h
  · exact V16Unit04.excludes cube h
  · exact V16Unit05.excludes cube h
  · exact V16Terminal1839.excludes cube h

end Green17Bridge.Historical.V16UnitAssembly
#print axioms Green17Bridge.Historical.V16UnitAssembly.excludes
