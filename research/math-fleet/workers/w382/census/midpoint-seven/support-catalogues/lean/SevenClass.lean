import SharpFibre
import PhysicalChoices

namespace Erdos142Interval90.SevenProjection
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.TruthColumns

def cores : List Nat := [439, 475, 695, 743, 823, 827, 871, 878, 883, 919, 923, 925, 935, 947, 949, 950, 1255, 1261, 1335, 1339, 1383, 1387, 1389, 1390, 1437, 1447, 1453, 1461, 1465, 1479, 1483, 1485, 1486, 1591, 1595, 1639, 1646, 1651, 1654, 1693, 1703, 1717, 1735, 1742, 1756, 1763, 1765, 1766, 1815, 1819, 1821, 1831, 1835, 1837, 1838, 1843, 1845, 1846, 1849, 1850, 1863, 1870, 1891, 1893, 1894, 1898, 1900, 2231, 2267, 2279, 2285, 2363, 2395, 2411, 2419, 2455, 2459, 2461, 2483, 2489, 2503, 2507, 2509, 2510, 2515, 2521, 2522, 2615, 2619, 2663, 2670, 2675, 2678, 2711, 2715, 2717, 2759, 2766, 2771, 2774, 2778, 2780, 2839, 2843, 2845, 2859, 2867, 2873, 2874, 2887, 2894, 2899, 2906, 2915, 2922, 2929, 2930, 2951, 2955, 2957, 2958, 2963, 2965, 2966, 2969, 2970, 2972, 3127, 3131, 3163, 3175, 3179, 3181, 3182, 3187, 3190, 3229, 3239, 3245, 3253, 3257, 3271, 3275, 3277, 3278, 3289, 3292, 3299, 3301, 3302, 3305, 3308, 3351, 3355, 3357, 3371, 3379, 3385, 3386, 3399, 3403, 3405, 3406, 3427, 3433, 3434, 3463, 3467, 3469, 3470, 3477, 3481, 3484, 3491, 3497, 3505, 3512, 3523, 3525, 3526, 3529, 3530, 3532, 3607, 3611, 3613, 3623, 3627, 3629, 3630, 3635, 3637, 3638, 3641, 3642, 3655, 3662, 3667, 3670, 3674, 3676, 3683, 3685, 3686, 3690, 3692, 3697, 3698, 3700, 3719, 3723, 3725, 3726, 3733, 3737, 3740, 3779, 3781, 3782, 3786, 3788, 3793, 3796, 3800]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem table : (List.range 4096).all (fun m =>
    !PackedFree.check 12 m || decide (count m.testBit 0 12 ≠ 7) || decide (m ∈ cores)) = true := by
  decide +kernel

theorem classify {s : Nat → Bool} (free : Free s 90) (seven : count s 45 12 = 7) :
    ∃ c ∈ cores, RightContains s c := by
  let m := mask s 45 12
  have small : m < 2^12 := mask_bounded s 45 12
  have present (j : Nat) (early : j < 12) : m.testBit j = s (45+j) :=
    mask_testBit s 45 12 j early
  have localFree : Free m.testBit 12 := by
    intro a d pos room h0 h1 h2 h3
    have atSite (j : Nat) (inside : j < 12) (on : m.testBit j = true) : s (45+j) = true :=
      (present j inside).symm.trans on
    apply free (45+a) d pos (by omega) (atSite a (by omega) h0)
    · simpa only [Nat.add_assoc] using atSite (a+d) (by omega) h1
    · simpa only [Nat.add_assoc] using atSite (a+2*d) (by omega) h2
    · simpa only [Nat.add_assoc] using atSite (a+3*d) room h3
  have test := List.all_eq_true.mp table m (List.mem_range.mpr small)
  have pass := PackedFree.check_of_free small localFree
  have total : count s 45 12 = count m.testBit 0 12 :=
    SharpFibre.count_of_mask (s := s) (start := 45) (width := 12) (word := m) rfl
  have enough : count m.testBit 0 12 = 7 := total.symm.trans seven
  have mem : m ∈ cores := by simpa [pass, enough] using test
  refine ⟨m, mem, ?_⟩
  intro j _ on
  by_cases early : j < 12
  · exact (present j early).symm.trans on
  · have bound : m < 2^j := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact False.elim (Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans on))

#print axioms classify
end Erdos142Interval90.SevenProjection
