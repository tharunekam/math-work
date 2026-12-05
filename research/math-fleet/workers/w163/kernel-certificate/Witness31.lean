prelude
import FiniteSix

namespace W163.FiniteSix.N31

-- Input p31k6.json, SHA-256 5173ede7eb2c8b1adc4d592e7760645c96e3a2961e81546539fac737524d86d0.
def rows : Array Nat := #[0, 312846640, 336798848, 1098934448, 1352422400, 553887872, 213966976, 1128354816, 1043094016, 56459264, 1556350976, 886087680, 1144061952, 14827520, 1745420288, 1767047168, 174194688, 1135607808, 565706752, 209715200, 1386217472, 310378496, 1073741824, 16777216, 1811939328, 0, 671088640, 1342177280, 0, 0, 0]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem checked : above 31 0 (checkAt 31 (oddFace rows 0)) = true := by
  decide +kernel

/-- The ten tetrahedra through the smallest vertex of every six-set contain an odd one. -/
theorem six (v a b c d e : Nat) (hva : v < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hen : e < 31) :
    hit (oddFace rows v) a b c d e = true :=
  ordered_of_anchored 31 rows checked v a b c d e hva hab hbc hcd hde hen

end W163.FiniteSix.N31

#print axioms W163.FiniteSix.N31.six
