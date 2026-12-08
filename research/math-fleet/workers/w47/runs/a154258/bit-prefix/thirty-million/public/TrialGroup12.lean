module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial12 : List Nat := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]
theorem trial_eq12 : divisorPage 12 = trial12 := by decide +kernel
def trial13 : List Nat := [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]
theorem trial_eq13 : divisorPage 13 = trial13 := by decide +kernel
def trial14 : List Nat := [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
theorem trial_eq14 : divisorPage 14 = trial14 := by decide +kernel
end A154258.SegmentedPrimeCover
