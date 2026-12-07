import PrimePrefixCore
namespace A257926Finite
/-- Number of set bits strictly below the given position. -/
def maskCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, bits => maskCount r bits + (if bits.testBit r then 1 else 0)

def wordPrefix (ranks masks : Array ℕ) (j : ℕ) : ℕ :=
  ranks[j/32]! + maskCount (j%32) (masks[j/32]!)
end A257926Finite
