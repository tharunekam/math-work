import SmallPhysicalFrequencyCore
import SmallPhysicalFrequencyN11B0
import SmallPhysicalFrequencyN12B0
import SmallPhysicalFrequencyN12B1
import SmallPhysicalFrequencyN13B0
import SmallPhysicalFrequencyN14B0
import SmallPhysicalFrequencyN14B1
import SmallPhysicalFrequencyN14B2
import SmallPhysicalFrequencyN14B3
import SmallPhysicalFrequencyN14B4
import SmallPhysicalFrequencyN14B5
import SmallPhysicalFrequencyN14B6
import SmallPhysicalFrequencyN15B0
import SmallPhysicalFrequencyN15B1
import SmallPhysicalFrequencyN16B0

namespace Erdos132.SmallPhysicalFrequencies

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def allRows : List Sample := Erdos132.SmallPhysicalFrequencyN11B0.bank ++ Erdos132.SmallPhysicalFrequencyN12B0.bank ++ Erdos132.SmallPhysicalFrequencyN12B1.bank ++ Erdos132.SmallPhysicalFrequencyN13B0.bank ++ Erdos132.SmallPhysicalFrequencyN14B0.bank ++ Erdos132.SmallPhysicalFrequencyN14B1.bank ++ Erdos132.SmallPhysicalFrequencyN14B2.bank ++ Erdos132.SmallPhysicalFrequencyN14B3.bank ++ Erdos132.SmallPhysicalFrequencyN14B4.bank ++ Erdos132.SmallPhysicalFrequencyN14B5.bank ++ Erdos132.SmallPhysicalFrequencyN14B6.bank ++ Erdos132.SmallPhysicalFrequencyN15B0.bank ++ Erdos132.SmallPhysicalFrequencyN15B1.bank ++ Erdos132.SmallPhysicalFrequencyN16B0.bank
theorem exact_size : allRows.length=124 := by decide +kernel

def rowsAt (n k : Nat) : List Sample := allRows.filter (fun s => s.n==n && s.counts.length==k)
def histAt (n k : Nat) : List Nat := (List.range 8).map (fun r => ((rowsAt n k).filter (fun s => s.rareCount==r)).length)
theorem histogram_11_5 : histAt 11 5=[0,0,1,2,0,1,0,0] := by decide +kernel
#print axioms histogram_11_5
theorem histogram_12_5 : histAt 12 5=[0,0,0,1,0,0,0,0] := by decide +kernel
#print axioms histogram_12_5
theorem histogram_12_6 : histAt 12 6=[0,0,0,1,9,1,3,0] := by decide +kernel
#print axioms histogram_12_6
theorem histogram_13_6 : histAt 13 6=[0,0,0,1,0,1,1,0] := by decide +kernel
#print axioms histogram_13_6
theorem histogram_14_7 : histAt 14 7=[0,0,0,49,30,2,0,3] := by decide +kernel
#print axioms histogram_14_7
theorem histogram_15_7 : histAt 15 7=[0,0,0,12,3,0,0,1] := by decide +kernel
#print axioms histogram_15_7
theorem histogram_16_7 : histAt 16 7=[0,0,0,2,0,0,0,0] := by decide +kernel
#print axioms histogram_16_7

end Erdos132.SmallPhysicalFrequencies
