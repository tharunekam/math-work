import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical16293641531523 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (16293641531523 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 19 := by
  have left0 := left 0 (by decide) (by decide)
  have left1 := left 1 (by decide) (by decide)
  have left12 := left 12 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
  have left17 := left 17 (by decide) (by decide)
  have left18 := left 18 (by decide) (by decide)
  have left20 := left 20 (by decide) (by decide)
  have left21 := left 21 (by decide) (by decide)
  have left23 := left 23 (by decide) (by decide)
  have left27 := left 27 (by decide) (by decide)
  have left29 := left 29 (by decide) (by decide)
  have left31 := left 31 (by decide) (by decide)
  have left32 := left 32 (by decide) (by decide)
  have left36 := left 36 (by decide) (by decide)
  have left38 := left 38 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left41 := left 41 (by decide) (by decide)
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  cases h59 : s 59 with
  | false =>
    cases h52 : s 52 with
    | false =>
      have off63 : s 63 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 0 21 (by decide) (by decide) left0 left21 left42 on
      have off61 : s 61 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 20 (by decide) (by decide) left1 left21 left41 on
      have off58 : s 58 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 19 (by decide) (by decide) left1 left20 left39 on
      have off57 : s 57 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 15 (by decide) (by decide) left12 left27 left42 on
      have off55 : s 55 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 13 (by decide) (by decide) left16 left29 left42 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 20 11 (by decide) (by decide) left20 left31 left42 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
      have off50 : s 50 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 29 7 (by decide) (by decide) left29 left36 left43 on
      have off49 : s 49 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 11 (by decide) (by decide) left16 left27 left38 on
      have off48 : s 48 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 0 16 (by decide) (by decide) left0 left16 left32 on
      have off47 : s 47 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 23 8 (by decide) (by decide) left23 left31 left39 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (allowSite (a := 62) (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      have off63 : s 63 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 0 21 (by decide) (by decide) left0 left21 left42 on
      have off62 : s 62 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 10 (by decide) (by decide) left32 left42 h52 on
      have off61 : s 61 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 20 (by decide) (by decide) left1 left21 left41 on
      have off58 : s 58 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 19 (by decide) (by decide) left1 left20 left39 on
      have off57 : s 57 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 12 15 (by decide) (by decide) left12 left27 left42 on
      have off55 : s 55 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 13 (by decide) (by decide) left16 left29 left42 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 20 11 (by decide) (by decide) left20 left31 left42 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
      have off50 : s 50 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 29 7 (by decide) (by decide) left29 left36 left43 on
      have off49 : s 49 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 16 11 (by decide) (by decide) left16 left27 left38 on
      have off48 : s 48 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 0 16 (by decide) (by decide) left0 left16 left32 on
      have off47 : s 47 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 23 8 (by decide) (by decide) left23 left31 left39 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
  | true =>
    cases h52 : s 52 with
    | false =>
      cases h56 : s 56 with
      | false =>
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off61 : s 61 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 20 (by decide) (by decide) left1 left21 left41 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 12 15 (by decide) (by decide) left12 left27 left42 on
        have off55 : s 55 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 13 (by decide) (by decide) left16 left29 left42 on
        have off54 : s 54 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 11 (by decide) (by decide) left21 left32 left43 on
        have off53 : s 53 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 11 (by decide) (by decide) left20 left31 left42 on
        have off51 : s 51 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 10 (by decide) (by decide) left21 left31 left41 on
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 29 7 (by decide) (by decide) left29 left36 left43 on
        have off49 : s 49 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 11 (by decide) (by decide) left16 left27 left38 on
        have off48 : s 48 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
        have off47 : s 47 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 23 8 (by decide) (by decide) left23 left31 left39 on
        have off46 : s 46 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 31 5 (by decide) (by decide) left31 left36 left41 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 39 2 (by decide) (by decide) left39 left41 left43 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) h56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (allowSite (a := 62) (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
      | true =>
        have off77 : s 77 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 23 18 (by decide) (by decide) left23 left41 h59 on
        have off76 : s 76 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 20 (by decide) (by decide) left16 left36 h56 on
        have off75 : s 75 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 27 16 (by decide) (by decide) left27 left43 h59 on
        have off74 : s 74 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 18 (by decide) (by decide) left20 left38 h56 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 12 15 (by decide) (by decide) left12 left27 left42 on
        have off55 : s 55 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 13 (by decide) (by decide) left16 left29 left42 on
        have off54 : s 54 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 11 (by decide) (by decide) left21 left32 left43 on
        have off53 : s 53 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 11 (by decide) (by decide) left20 left31 left42 on
        have off51 : s 51 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 10 (by decide) (by decide) left21 left31 left41 on
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 29 7 (by decide) (by decide) left29 left36 left43 on
        have off49 : s 49 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 11 (by decide) (by decide) left16 left27 left38 on
        have off48 : s 48 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
        have off47 : s 47 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 23 8 (by decide) (by decide) left23 left31 left39 on
        have off46 : s 46 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 31 5 (by decide) (by decide) left31 left36 left41 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 39 2 (by decide) (by decide) left39 left41 left43 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 14) (m := 31) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (show count s 59 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 59) (n := 14) (m := 17) (bounds.width14 59 (by decide)) (joinIntervals (a := 73) (n := 5) (m := 12) (allowSite (a := 73) (omitSite (a := 74) off74 (omitSite (a := 75) off75 (omitSite (a := 76) off76 (omitSite (a := 77) off77 (show count s 78 0 ≤ 0 from Nat.le_refl 0)))))) (bounds.width12 78 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      cases h65 : s 65 with
      | false =>
        cases h64 : s 64 with
        | false =>
          have off63 : s 63 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 21 (by decide) (by decide) left0 left21 left42 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 10 (by decide) (by decide) left32 left42 h52 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 20 (by decide) (by decide) left1 left21 left41 on
          have off58 : s 58 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 19 (by decide) (by decide) left1 left20 left39 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 12 15 (by decide) (by decide) left12 left27 left42 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 16 13 (by decide) (by decide) left16 left29 left42 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 21 11 (by decide) (by decide) left21 left32 left43 on
          have off53 : s 53 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 20 11 (by decide) (by decide) left20 left31 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 21 10 (by decide) (by decide) left21 left31 left41 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 29 7 (by decide) (by decide) left29 left36 left43 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 16 11 (by decide) (by decide) left16 left27 left38 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 16 (by decide) (by decide) left0 left16 left32 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 8 (by decide) (by decide) left23 left31 left39 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 31 5 (by decide) (by decide) left31 left36 left41 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 39 2 (by decide) (by decide) left39 left41 left43 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) off63 (omitSite (a := 64) h64 (omitSite (a := 65) h65 (allowSite (a := 66) (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 19 ≤ 19)
        | true =>
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 23 (by decide) (by decide) left18 left41 h64 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 20 22 (by decide) (by decide) left20 left42 h64 on
          have off63 : s 63 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 21 (by decide) (by decide) left0 left21 left42 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 10 (by decide) (by decide) left32 left42 h52 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 20 (by decide) (by decide) left1 left21 left41 on
          have off58 : s 58 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 19 (by decide) (by decide) left1 left20 left39 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 12 15 (by decide) (by decide) left12 left27 left42 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 16 13 (by decide) (by decide) left16 left29 left42 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 21 11 (by decide) (by decide) left21 left32 left43 on
          have off53 : s 53 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 20 11 (by decide) (by decide) left20 left31 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 21 10 (by decide) (by decide) left21 left31 left41 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 29 7 (by decide) (by decide) left29 left36 left43 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 16 11 (by decide) (by decide) left16 left27 left38 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 16 (by decide) (by decide) left0 left16 left32 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 8 (by decide) (by decide) left23 left31 left39 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 31 5 (by decide) (by decide) left31 left36 left41 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 39 2 (by decide) (by decide) left39 left41 left43 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 22) (m := 4) (bounds.width22 64 (by decide)) (omitSite (a := 86) off86 (omitSite (a := 87) off87 (allowSite (a := 88) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0)))))))) (by decide : 19 ≤ 19)
      | true =>
        have off89 : s 89 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 17 24 (by decide) (by decide) left17 left41 h65 on
        have off87 : s 87 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 22 (by decide) (by decide) left21 left43 h65 on
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off62 : s 62 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 10 (by decide) (by decide) left32 left42 h52 on
        have off61 : s 61 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 20 (by decide) (by decide) left1 left21 left41 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 12 15 (by decide) (by decide) left12 left27 left42 on
        have off55 : s 55 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 13 (by decide) (by decide) left16 left29 left42 on
        have off54 : s 54 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 11 (by decide) (by decide) left21 left32 left43 on
        have off53 : s 53 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 11 (by decide) (by decide) left20 left31 left42 on
        have off51 : s 51 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 10 (by decide) (by decide) left21 left31 left41 on
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 29 7 (by decide) (by decide) left29 left36 left43 on
        have off49 : s 49 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 16 11 (by decide) (by decide) left16 left27 left38 on
        have off48 : s 48 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
        have off47 : s 47 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 23 8 (by decide) (by decide) left23 left31 left39 on
        have off46 : s 46 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 31 5 (by decide) (by decide) left31 left36 left41 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 39 2 (by decide) (by decide) left39 left41 left43 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (allowSite (a := 56) (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 22) (m := 4) (bounds.width22 64 (by decide)) (allowSite (a := 86) (omitSite (a := 87) off87 (allowSite (a := 88) (omitSite (a := 89) off89 (show count s 90 0 ≤ 0 from Nat.le_refl 0)))))))) (by decide : 19 ≤ 19)

end Erdos142Interval90.PhysicalCaps
