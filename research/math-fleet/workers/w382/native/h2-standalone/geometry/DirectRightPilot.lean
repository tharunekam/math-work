import DirectRight

namespace Erdos142Interval90.DirectRight
open FourTermInterval Erdos142Interval90.PhysicalDecision
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def pilot : Tree :=
  (.split 47 (.split 51 (.split 54 (.split 58 (.pack (some [2,20]) none) (.split 61 (.pack (some [2,20]) none) (.split 64 (.pack (some [2,20]) none) (.split 65 (.pack (some [2,20]) none) (.split 66 (.pack (some [2,20]) none) (.split 70 (.split 73 (.pack (some [2,20]) (some [3,20])) (.split 69 (.pack (some [2,20]) (some [3,20])) (.clash 61 4))) (.split 68 (.pack (some [2,20]) (some [3,20])) (.clash 64 2)))))))) (.split 58 (.pack (some [2,20]) none) (.pack (some [2,20]) (some [19,4])))) (.split 54 (.pack (some [2,20]) none) (.split 58 (.pack (some [2,20]) none) (.pack (some [2,20]) (some [3,20]))))) (.split 66 (.pack (some [2,20]) (some [3,20])) (.pack (some [2,20]) (some [3,20]))))

/-- Original physical left catalogue, zero-based entry 3487. -/
theorem pilot_003487 {s : Nat → Bool} (free : Free s 90)
    (known : Known s 7496235297181) : count s 45 45 ≤ 18 :=
  from_valid free known pilot (by decide +kernel)

#print axioms pilot_003487
end Erdos142Interval90.DirectRight
