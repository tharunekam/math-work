import Support53791Tree

namespace Erdos1052.Support53791

/-- Catalogue positions are bits, with the first entry in the least significant bit. -/
def smallPrimes : List Nat → Nat → List Nat
  | [], _ => []
  | p :: ps, m => if m % 2 = 1 then p :: smallPrimes ps (m/2) else smallPrimes ps (m/2)

def coreNum (ps : List Nat) (m : Nat) : Nat := ((smallPrimes ps m).map (·+1)).prod
def coreDen (ps : List Nat) (m : Nat) : Nat := (smallPrimes ps m).prod
def cost (p : Nat) : Nat := (10^18+p-2)/(p-1)
def coreMass (ps : List Nat) (m : Nat) : Nat := ((smallPrimes ps m).map cost).sum
def coreCount (ps : List Nat) (m : Nat) : Nat := (smallPrimes ps m).length

/-- A single rational bound on the mass contributed by primes above the catalogue cutoff.
The three summands are 2m/(C-1), 64/C, and 164/(40*41^8), with C=10^12. -/
def tailDenominator : Nat := (10^12-1)*10^12*(40*41^8)
def tailNumerator (m : Nat) : Nat :=
  2*m*10^12*(40*41^8) + 64*(10^12-1)*(40*41^8) + 164*(10^12-1)*10^12
def tailCeil (m : Nat) : Nat :=
  (10^18 * tailNumerator m + tailDenominator - 1)/tailDenominator

def budget (ps : List Nat) (lo hi : Nat) : Nat :=
  coreMass ps hi - coreMass ps lo + tailCeil (coreCount ps hi)

def gatesFor (ps : List Nat) : Gates where
  over lo _ := decide (2*coreDen ps lo ≤ coreNum ps lo)
  short lo hi := decide (coreNum ps lo * (2^64+1)^2 * 10^18 <
    (2*coreDen ps lo*(2^64)^2)*(10^18-budget ps lo hi))

end Erdos1052.Support53791
