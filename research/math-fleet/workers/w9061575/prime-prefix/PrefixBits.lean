import PrimePrefixCore
namespace A257926Finite
/-- A word contains a 16-bit initial rank and 32 four-bit changes from it. -/
def packedRank (words : Array ℕ) (j : ℕ) : ℕ :=
  let word := words[j/32]!
  word%65536 + (word >>> (16+4*(j%32)))%16
end A257926Finite
