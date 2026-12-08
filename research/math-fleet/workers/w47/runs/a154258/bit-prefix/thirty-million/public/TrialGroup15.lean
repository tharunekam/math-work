module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial15 : List Nat := [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]
theorem trial_eq15 : divisorPage 15 = trial15 := by decide +kernel
def trial16 : List Nat := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]
theorem trial_eq16 : divisorPage 16 = trial16 := by decide +kernel
def trial17 : List Nat := [2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]
theorem trial_eq17 : divisorPage 17 = trial17 := by decide +kernel
end A154258.SegmentedPrimeCover
