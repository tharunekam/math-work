module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial3 : List Nat := [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
theorem trial_eq3 : divisorPage 3 = trial3 := by decide +kernel
def trial4 : List Nat := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631]
theorem trial_eq4 : divisorPage 4 = trial4 := by decide +kernel
def trial5 : List Nat := [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
theorem trial_eq5 : divisorPage 5 = trial5 := by decide +kernel
end A154258.SegmentedPrimeCover
