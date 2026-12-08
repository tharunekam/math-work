import FourMPanel00
import FourMPanel01
import FourMPanel02
import FourMPanel03
import FourMPanel04
import FourMPanel05
import FourMPanel06
import FourMPanel07
import FourMPanel08
import FourMPanel09
import FourMPanel10
import FourMPanel11
import FourMPanel12
import FourMPanel13
import FourMPanel14
import FourMPanelSmall
import FourMFactorCheck

set_option maxHeartbeats 0
set_option maxRecDepth 4004100
namespace A154258.Bits.Cert4004000.Basis
open A154258.Bits.CoordinatePanels

def matchingPanels : List Panel :=
  A154258.Bits.PanelData0.panels ++
  A154258.Bits.PanelData1.panels ++
  A154258.Bits.PanelData2.panels ++
  A154258.Bits.PanelData3.panels ++
  A154258.Bits.PanelData4.panels ++
  A154258.Bits.PanelData5.panels ++
  A154258.Bits.PanelData6.panels ++
  A154258.Bits.PanelData7.panels ++
  A154258.Bits.PanelData8.panels ++
  A154258.Bits.PanelData9.panels ++
  A154258.Bits.PanelData10.panels ++
  A154258.Bits.PanelData11.panels ++
  A154258.Bits.PanelData12.panels ++
  A154258.Bits.PanelData13.panels ++
  A154258.Bits.PanelData14.panels ++
  A154258.Bits.PanelDataSmall.panels

theorem matching_panels_valid : matchingPanels.all valid = true := by
  simp only [matchingPanels, List.all_append, A154258.Bits.PanelData0.checked, A154258.Bits.PanelData1.checked, A154258.Bits.PanelData2.checked, A154258.Bits.PanelData3.checked, A154258.Bits.PanelData4.checked, A154258.Bits.PanelData5.checked, A154258.Bits.PanelData6.checked, A154258.Bits.PanelData7.checked, A154258.Bits.PanelData8.checked, A154258.Bits.PanelData9.checked, A154258.Bits.PanelData10.checked, A154258.Bits.PanelData11.checked, A154258.Bits.PanelData12.checked, A154258.Bits.PanelData13.checked, A154258.Bits.PanelData14.checked, A154258.Bits.PanelDataSmall.checked, Bool.true_and]

theorem matching_mask :
    (((unionPanels P matchingPanels ||| 2^136931) ||| (2^172-1)) &&& (2^(4004000+1)-1)) =
      2^(4004000+1)-1 := by decide +kernel

theorem three_independent_originals {n : Nat} (lo : 172 ≤ n) (hi : n ≤ 4004000)
    (ex : n ≠ 136931) : Three n := by
  have h := interval_bits matching_mask lo hi
  have hit : (unionPanels P matchingPanels).testBit n = true := by
    simpa [Nat.testBit_or, Nat.testBit_two_pow, ex, Ne.symm ex] using h
  exact union_sound (P:=P) (B:=4004000) (qs:=2001) (gs:=matchingPanels)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors hi matching_panels_valid hit

#print axioms three_independent_originals
end A154258.Bits.Cert4004000.Basis
