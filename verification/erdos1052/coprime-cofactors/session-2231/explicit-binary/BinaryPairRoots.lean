module
prelude
public import Init

@[expose] public section

/-! The shifted powers of two supplying the six binary obstructions. -/

namespace BinaryCofactorCertificates
set_option exponentiation.threshold 1000
set_option maxRecDepth 4000

/-- Each of the six seeds divides the specified shifted power of two. -/
theorem binary_roots (d : Nat) (hd : d ∈ ([67, 139, 193, 373, 409, 499] : List Nat)) :
    4 * d + 1 ≠ 2 ∧ 4 * d + 1 ∣ 2 ^ (2 * d) + 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end BinaryCofactorCertificates
