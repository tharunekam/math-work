module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial18 : List Nat := [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]
theorem trial_eq18 : divisorPage 18 = trial18 := by decide +kernel
def trial19 : List Nat := [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
theorem trial_eq19 : divisorPage 19 = trial19 := by decide +kernel
def trial20 : List Nat := [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]
theorem trial_eq20 : divisorPage 20 = trial20 := by decide +kernel
end A154258.SegmentedPrimeCover
