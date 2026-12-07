import SparseTerminalGeometry
import SparseAllNineTerminals

namespace Erdos132.SparseNineTerminals.Physical
theorem all_impossible (r : Row) (member : r ∈ All.rows) :
    ¬ Erdos132.PatternRestriction.Realizable (table r.word) :=
  witness_impossible r (All.all_obstructed r member)
end Erdos132.SparseNineTerminals.Physical
#print axioms Erdos132.SparseNineTerminals.Physical.all_impossible
