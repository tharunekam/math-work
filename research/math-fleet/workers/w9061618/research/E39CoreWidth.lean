module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega

public section

namespace E39CoreWidth

def width (k : Nat) := (k+1).log2+1

/-- The stage widths used in the one-width Sidon deletion estimate grow by
at most two when the index grows by a factor of at most four. -/
theorem bound {k s : Nat} (le : k ≤ 4*s) : width k ≤ width s + 2 := by
  have small : s+1 < 2^(width s) := Nat.lt_log2_self
  have power : k+1 < 2^(width s+2) := by
    rw [Nat.pow_add]
    change k + 1 < 2 ^ width s * 4
    omega
  change (k + 1).log2 + 1 ≤ width s + 2
  exact (Nat.log2_lt (show k + 1 ≠ 0 by omega)).mpr power

end E39CoreWidth
#print axioms E39CoreWidth.bound
