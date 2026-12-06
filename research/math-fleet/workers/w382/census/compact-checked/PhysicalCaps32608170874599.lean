import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical32608170874599 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (32608170874599 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 16 := by
  have left0 := left 0 (by decide) (by decide)
  have left1 := left 1 (by decide) (by decide)
  have left2 := left 2 (by decide) (by decide)
  have left5 := left 5 (by decide) (by decide)
  have left6 := left 6 (by decide) (by decide)
  have left7 := left 7 (by decide) (by decide)
  have left9 := left 9 (by decide) (by decide)
  have left10 := left 10 (by decide) (by decide)
  have left12 := left 12 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
  have left20 := left 20 (by decide) (by decide)
  have left21 := left 21 (by decide) (by decide)
  have left22 := left 22 (by decide) (by decide)
  have left25 := left 25 (by decide) (by decide)
  have left26 := left 26 (by decide) (by decide)
  have left27 := left 27 (by decide) (by decide)
  have left29 := left 29 (by decide) (by decide)
  have left35 := left 35 (by decide) (by decide)
  have left37 := left 37 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left40 := left 40 (by decide) (by decide)
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  have off66 : s 66 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 0 22 (by decide) (by decide) left0 left22 left44 on
  have off64 : s 64 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 1 21 (by decide) (by decide) left1 left22 left43 on
  have off63 : s 63 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 6 19 (by decide) (by decide) left6 left25 left44 on
  have off62 : s 62 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 2 20 (by decide) (by decide) left2 left22 left42 on
  have off61 : s 61 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 10 17 (by decide) (by decide) left10 left27 left44 on
  have off60 : s 60 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 9 17 (by decide) (by decide) left9 left26 left43 on
  have off59 : s 59 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 2 19 (by decide) (by decide) left2 left21 left40 on
  have off58 : s 58 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 10 16 (by decide) (by decide) left10 left26 left42 on
  have off57 : s 57 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 12 15 (by decide) (by decide) left12 left27 left42 on
  have off56 : s 56 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 5 17 (by decide) (by decide) left5 left22 left39 on
  have off55 : s 55 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 16 13 (by decide) (by decide) left16 left29 left42 on
  have off54 : s 54 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 12 14 (by decide) (by decide) left12 left26 left40 on
  have off53 : s 53 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 26 9 (by decide) (by decide) left26 left35 left44 on
  have off52 : s 52 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 7 15 (by decide) (by decide) left7 left22 left37 on
  have off51 : s 51 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 27 8 (by decide) (by decide) left27 left35 left43 on
  have off50 : s 50 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 5 15 (by decide) (by decide) left5 left20 left35 on
  have off49 : s 49 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 7 14 (by decide) (by decide) left7 left21 left35 on
  have off48 : s 48 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 9 13 (by decide) (by decide) left9 left22 left35 on
  have off47 : s 47 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 35 4 (by decide) (by decide) left35 left39 left43 on
  have off46 : s 46 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 40 2 (by decide) (by decide) left40 left42 left44 on
  have off45 : s 45 = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact free 42 1 (by decide) (by decide) left42 left43 left44 on
  exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) off59 (omitSite (a := 60) off60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) off63 (omitSite (a := 64) off64 (allowSite (a := 65) (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 15 ≤ 16)

end Erdos142Interval90.PhysicalCaps
