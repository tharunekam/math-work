prelude
import FiniteSix

namespace W163.FiniteSix.N19

-- Input p19k6.json, SHA-256 c04dcb1984cdac910a603e1d7c9c2cb6382bf1decea734fdf62713b2ea6c3b7c.
def rows : Array Nat := #[0, 164608, 52776, 146176, 12384, 87168, 67072, 416768, 494592, 247808, 79872, 20480, 131072, 131072, 327680, 0, 262144, 0, 0]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem checked : above 19 0 (checkAt 19 (oddFace rows 0)) = true := by
  decide +kernel

/-- The ten tetrahedra through the smallest vertex of every six-set contain an odd one. -/
theorem six (v a b c d e : Nat) (hva : v < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hen : e < 19) :
    hit (oddFace rows v) a b c d e = true :=
  ordered_of_anchored 19 rows checked v a b c d e hva hab hbc hcd hde hen

end W163.FiniteSix.N19

#print axioms W163.FiniteSix.N19.six
