import Init
namespace W99.Mersenne128
/-- Each nonzero table entry is a proper divisor of 2^b-1. -/
def factors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0, 3, 7, 3, 31, 3, 193707721, 3, 7, 3, 228479, 3, 439, 3, 7, 3, 127, 3, 2687, 3, 7, 3, 167, 3, 31, 3, 7, 3, 0, 3, 127, 3, 7, 3, 31, 3, 11447, 3, 7, 3, 7432339208719, 3, 2550183799, 3, 7, 3, 0, 3, 745988807, 3, 7, 3, 3391, 3, 31, 3, 7, 3, 127, 3, 2047, 3, 7, 3, 31, 3, 0]
def surviving : List Nat := [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127]
def checked (b : Nat) : Bool :=
  let d := factors[b]?.getD 0
  let p := 2^b-1
  b < 3 || surviving.contains b || (1 < d && d < p && p % d == 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem exponents : ∀ b : Fin 128, checked b.val = true := by decide +kernel
end W99.Mersenne128
#print axioms W99.Mersenne128.exponents
