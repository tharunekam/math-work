module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial27 : List Nat := [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]
theorem trial_eq27 : divisorPage 27 = trial27 := by decide +kernel
def trial28 : List Nat := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]
theorem trial_eq28 : divisorPage 28 = trial28 := by decide +kernel
def trial29 : List Nat := [3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833]
theorem trial_eq29 : divisorPage 29 = trial29 := by decide +kernel
end A154258.SegmentedPrimeCover
