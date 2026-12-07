import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers1486 (parent : Alternatives 1358 21 words1358) :
    Alternatives 1486 21 [] := by
  have table : words1358.filter (fun w => compatible w 1486) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1591 (parent : Alternatives 1590 21 words1590) :
    Alternatives 1591 21 [] := by
  have table : words1590.filter (fun w => compatible w 1591) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1595 (parent : Alternatives 571 21 words571) :
    Alternatives 1595 21 [] := by
  have table : words571.filter (fun w => compatible w 1595) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1639 (parent : Alternatives 1635 21 words1635) :
    Alternatives 1639 21 [] := by
  have table : words1635.filter (fun w => compatible w 1639) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1646 (parent : Alternatives 1638 21 words1638) :
    Alternatives 1646 21 [] := by
  have table : words1638.filter (fun w => compatible w 1646) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1651 (parent : Alternatives 1635 21 words1635) :
    Alternatives 1651 21 [] := by
  have table : words1635.filter (fun w => compatible w 1651) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1654 (parent : Alternatives 1638 21 words1638) :
    Alternatives 1654 21 [] := by
  have table : words1638.filter (fun w => compatible w 1654) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1693 (parent : Alternatives 1181 21 words1181) :
    Alternatives 1693 21 [] := by
  have table : words1181.filter (fun w => compatible w 1693) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1703 (parent : Alternatives 679 21 words679) :
    Alternatives 1703 21 [] := by
  have table : words679.filter (fun w => compatible w 1703) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1717 (parent : Alternatives 1205 21 words1205) :
    Alternatives 1717 21 [] := by
  have table : words1205.filter (fun w => compatible w 1717) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1735 (parent : Alternatives 1733 21 words1733) :
    Alternatives 1735 21 [8006252757943] := by
  have table : words1733.filter (fun w => compatible w 1735) = [8006252757943] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1742 (parent : Alternatives 1740 21 words1740) :
    Alternatives 1742 21 [] := by
  have table : words1740.filter (fun w => compatible w 1742) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1756 (parent : Alternatives 1740 21 words1740) :
    Alternatives 1756 21 [7979287063003, 7979421272539, 17907253961179, 22305032036827, 24193244650039, 24193244650043] := by
  have table : words1740.filter (fun w => compatible w 1756) = [7979287063003, 7979421272539, 17907253961179, 22305032036827, 24193244650039, 24193244650043] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1763 (parent : Alternatives 1635 21 words1635) :
    Alternatives 1763 21 [] := by
  have table : words1635.filter (fun w => compatible w 1763) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1765 (parent : Alternatives 1733 21 words1733) :
    Alternatives 1765 21 [] := by
  have table : words1733.filter (fun w => compatible w 1765) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1766 (parent : Alternatives 1638 21 words1638) :
    Alternatives 1766 21 [] := by
  have table : words1638.filter (fun w => compatible w 1766) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
