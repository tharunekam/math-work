import PhysicalCapsCore
import ForwardCap44
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval FourTermInterval.Capped
theorem smallCaps {s : Nat → Bool} (free : Free s 90) : SmallCaps s := by
  constructor
  · intro a fits
    exact bound_sound ForwardCap44.all free a 4 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 5 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 7 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 12 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 14 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 16 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 18 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 20 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 22 fits
  · intro a fits
    exact bound_sound ForwardCap44.all free a 23 fits
end Erdos142Interval90.PhysicalCaps
