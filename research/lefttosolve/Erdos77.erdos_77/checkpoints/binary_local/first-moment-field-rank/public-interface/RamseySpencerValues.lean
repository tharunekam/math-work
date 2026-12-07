module
prelude
public import RamseyAlterationFinite
public import Init.Data.Fin.Iterate

@[expose] public section

namespace Erdos77SpencerValues

open Erdos77RamseyEntropy

def denominator : Nat := 10^50
def numerator : Nat := 271828182845904523536028747135266249775724709369996

def load (k n : Nat) : Nat :=
  2*(binomialViaFalling k 2*binomialViaFalling n (k-2)+1)

def capacity (k : Nat) : Nat := 2^(binomialViaFalling k 2)

def verifiedNeighbors (k n : Nat) : Bool := decide (
  (numerator+1)*load k n≤denominator*capacity k ∧
    denominator*capacity k<(numerator-1)*load k (n+1))

/-- The last entry is used at index 6. -/
def sample : Nat → Nat × Nat
  | 0 => (17,2224)
  | 1 => (244,648629261655883824352811143772510995319)
  | 2 => (246,1308252215842100383737428128571016568319)
  | 3 => (248,2638492992385286796854144638304953809377)
  | 4 => (256,43623337851918395800772369881615814972089)
  | 5 => (286,1602473720321164212309589842801276958623521494)
  | _ => (300,215456613564781838221543060545045498803072173322)

theorem verified_seven_pairs : ∀ i : Fin 7,
    verifiedNeighbors (sample i.val).1 (sample i.val).2=true := by decide +kernel

end Erdos77SpencerValues

#print axioms Erdos77SpencerValues.verified_seven_pairs
