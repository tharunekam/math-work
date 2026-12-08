module
prelude
public import H3ProfileSound
public section
@[expose] section
namespace OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue

/-- Pascal recursion for the subset-rank field used by each packed matching row. -/
def chooseCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCount n k + chooseCount n (k + 1)

def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w % 2 = 1 then 0 else trailingZeros fuel (w >>> 1) + 1

def gamma (s : Nat) : Nat × Nat :=
  let k := trailingZeros 48 s
  let rest := s >>> (k+1)
  (2^k + rest%2^k, rest >>> k)

/-- Project only the physical word of each matching row. The subset rank and program
are skipped using the same encoded widths and gamma suffix as the original decoder. -/
def words (parity : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rows + 1, prior, stream =>
    let left := (23 + parity) / 2
    let right := (22 + parity) / 2
    let (delta, afterDelta) := gamma stream
    let nextWord := prior + delta
    let (extra, afterExtra) := gamma afterDelta
    let missing := extra - 1 + (left - right)
    let choices := chooseCount left missing
    let width := if choices ≤ 1 then 0 else (choices - 1).log2 + 1
    let (_, remaining) := gamma (afterExtra >>> width)
    (nextWord - 1) :: words parity rows nextWord remaining

end OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue
end
