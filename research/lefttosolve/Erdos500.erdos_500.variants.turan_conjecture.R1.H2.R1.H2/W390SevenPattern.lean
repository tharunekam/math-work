import Mathlib.Data.Finset.Basic

namespace W390SevenPattern

/-- The clique on vertices 0, 1, 2, 3 and the three independent vertices
with respective clique neighborhoods {0}, {1}, and {2,3}. -/
def patternEdges : Finset (Finset (Fin 7)) :=
  {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 5}, {2, 6}, {3, 6}}

end W390SevenPattern
