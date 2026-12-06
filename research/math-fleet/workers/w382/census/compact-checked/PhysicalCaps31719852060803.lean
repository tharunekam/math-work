import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical31719852060803 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (31719852060803 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 19 := by
  have left7 := left 7 (by decide) (by decide)
  have left12 := left 12 (by decide) (by decide)
  have left13 := left 13 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
  have left17 := left 17 (by decide) (by decide)
  have left23 := left 23 (by decide) (by decide)
  have left25 := left 25 (by decide) (by decide)
  have left27 := left 27 (by decide) (by decide)
  have left28 := left 28 (by decide) (by decide)
  have left30 := left 30 (by decide) (by decide)
  have left32 := left 32 (by decide) (by decide)
  have left35 := left 35 (by decide) (by decide)
  have left36 := left 36 (by decide) (by decide)
  have left38 := left 38 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  cases h53 : s 53 with
  | false =>
    cases h59 : s 59 with
    | false =>
      have off61 : s 61 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 7 18 (by decide) (by decide) left7 left25 left43 on
      have off60 : s 60 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 16 (by decide) (by decide) left12 left28 left44 on
      have off58 : s 58 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 14 (by decide) (by decide) left16 left30 left44 on
      have off57 : s 57 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 15 (by decide) (by decide) left12 left27 left42 on
      have off56 : s 56 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 13 (by decide) (by decide) left17 left30 left43 on
      have off55 : s 55 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 7 16 (by decide) (by decide) left7 left23 left39 on
      have off52 : s 52 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 28 8 (by decide) (by decide) left28 left36 left44 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 27 8 (by decide) (by decide) left27 left35 left43 on
      have off50 : s 50 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 6 (by decide) (by decide) left32 left38 left44 on
      have off49 : s 49 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 28 7 (by decide) (by decide) left28 left35 left42 on
      have off48 : s 48 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 30 6 (by decide) (by decide) left30 left36 left42 on
      have off47 : s 47 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 35 4 (by decide) (by decide) left35 left39 left43 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 25 7 (by decide) (by decide) left25 left32 left39 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 42 1 (by decide) (by decide) left42 left43 left44 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 5) (m := 23) (bounds.width5 62 (by decide)) (bounds.width23 67 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      have off82 : s 82 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 13 23 (by decide) (by decide) left13 left36 h59 on
      have off61 : s 61 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 7 18 (by decide) (by decide) left7 left25 left43 on
      have off60 : s 60 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 16 (by decide) (by decide) left12 left28 left44 on
      have off58 : s 58 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 14 (by decide) (by decide) left16 left30 left44 on
      have off57 : s 57 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 15 (by decide) (by decide) left12 left27 left42 on
      have off56 : s 56 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 13 (by decide) (by decide) left17 left30 left43 on
      have off55 : s 55 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 7 16 (by decide) (by decide) left7 left23 left39 on
      have off52 : s 52 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 28 8 (by decide) (by decide) left28 left36 left44 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 27 8 (by decide) (by decide) left27 left35 left43 on
      have off50 : s 50 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 6 (by decide) (by decide) left32 left38 left44 on
      have off49 : s 49 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 28 7 (by decide) (by decide) left28 left35 left42 on
      have off48 : s 48 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 30 6 (by decide) (by decide) left30 left36 left42 on
      have off47 : s 47 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 35 4 (by decide) (by decide) left35 left39 left43 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 25 7 (by decide) (by decide) left25 left32 left39 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 42 1 (by decide) (by decide) left42 left43 left44 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 20) (m := 8) (bounds.width20 62 (by decide)) (joinIntervals (a := 82) (n := 1) (m := 7) (omitSite (a := 82) off82 (show count s 83 0 ≤ 0 from Nat.le_refl 0)) (bounds.width7 83 (by decide)))))) (by decide : 19 ≤ 19)
  | true =>
    have off67 : s 67 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 25 14 (by decide) (by decide) left25 left39 h53 on
    have off62 : s 62 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 35 9 (by decide) (by decide) left35 left44 h53 on
    have off61 : s 61 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 7 18 (by decide) (by decide) left7 left25 left43 on
    have off60 : s 60 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 12 16 (by decide) (by decide) left12 left28 left44 on
    have off58 : s 58 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 16 14 (by decide) (by decide) left16 left30 left44 on
    have off57 : s 57 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 12 15 (by decide) (by decide) left12 left27 left42 on
    have off56 : s 56 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 17 13 (by decide) (by decide) left17 left30 left43 on
    have off55 : s 55 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 7 16 (by decide) (by decide) left7 left23 left39 on
    have off52 : s 52 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 28 8 (by decide) (by decide) left28 left36 left44 on
    have off51 : s 51 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 27 8 (by decide) (by decide) left27 left35 left43 on
    have off50 : s 50 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 32 6 (by decide) (by decide) left32 left38 left44 on
    have off49 : s 49 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 28 7 (by decide) (by decide) left28 left35 left42 on
    have off48 : s 48 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 30 6 (by decide) (by decide) left30 left36 left42 on
    have off47 : s 47 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 35 4 (by decide) (by decide) left35 left39 left43 on
    have off46 : s 46 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 25 7 (by decide) (by decide) left25 left32 left39 on
    have off45 : s 45 = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      exact free 42 1 (by decide) (by decide) left42 left43 left44 on
    exact Nat.le_trans (joinIntervals (a := 45) (n := 18) (m := 27) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (show count s 63 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 63) (n := 4) (m := 23) (bounds.width4 63 (by decide)) (joinIntervals (a := 67) (n := 1) (m := 22) (omitSite (a := 67) off67 (show count s 68 0 ≤ 0 from Nat.le_refl 0)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)

end Erdos142Interval90.PhysicalCaps
