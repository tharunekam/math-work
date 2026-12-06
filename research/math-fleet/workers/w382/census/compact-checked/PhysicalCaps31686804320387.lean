import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical31686804320387 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (31686804320387 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 19 := by
  have left0 := left 0 (by decide) (by decide)
  have left1 := left 1 (by decide) (by decide)
  have left7 := left 7 (by decide) (by decide)
  have left12 := left 12 (by decide) (by decide)
  have left13 := left 13 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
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
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  cases h52 : s 52 with
  | false =>
    cases h59 : s 59 with
    | false =>
      cases h51 : s 51 with
      | false =>
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 13 (by decide) (by decide) left18 left31 left44 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
          exact free 1 15 (by decide) (by decide) left1 left16 left31 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 14) (m := 30) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) h51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (show count s 60 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 60) (n := 7) (m := 23) (bounds.width7 60 (by decide)) (bounds.width23 67 (by decide))))) (by decide : 19 ≤ 19)
      | true =>
        cases h60 : s 60 with
        | false =>
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 21 15 (by decide) (by decide) left21 left36 h51 on
          have off63 : s 63 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 21 (by decide) (by decide) left0 left21 left42 on
          have off58 : s 58 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 19 (by decide) (by decide) left1 left20 left39 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 13 (by decide) (by decide) left18 left31 left44 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
            exact free 1 15 (by decide) (by decide) left1 left16 left31 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (allowSite (a := 51) (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) h60 (allowSite (a := 61) (allowSite (a := 62) (omitSite (a := 63) off63 (allowSite (a := 64) (allowSite (a := 65) (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 19 ≤ 19)
        | true =>
          have off82 : s 82 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 16 22 (by decide) (by decide) left16 left38 h60 on
          have off58 : s 58 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 19 (by decide) (by decide) left1 left20 left39 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 13 (by decide) (by decide) left18 left31 left44 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
            exact free 1 15 (by decide) (by decide) left1 left16 left31 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 14) (m := 30) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (allowSite (a := 51) (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (show count s 60 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 60) (n := 22) (m := 8) (bounds.width22 60 (by decide)) (joinIntervals (a := 82) (n := 1) (m := 7) (omitSite (a := 82) off82 (show count s 83 0 ≤ 0 from Nat.le_refl 0)) (bounds.width7 83 (by decide)))))) (by decide : 19 ≤ 19)
    | true =>
      cases h51 : s 51 with
      | false =>
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 13 (by decide) (by decide) left18 left31 left44 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
          exact free 1 15 (by decide) (by decide) left1 left16 left31 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 14) (m := 31) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) h51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (show count s 59 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 59) (n := 4) (m := 27) (bounds.width4 59 (by decide)) (joinIntervals (a := 63) (n := 1) (m := 26) (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide)))))) (by decide : 19 ≤ 19)
      | true =>
        have off67 : s 67 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 43 8 (by decide) (by decide) left43 h51 h59 on
        have off66 : s 66 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 15 (by decide) (by decide) left21 left36 h51 on
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 13 (by decide) (by decide) left18 left31 left44 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
          exact free 1 15 (by decide) (by decide) left1 left16 left31 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 14) (m := 31) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (allowSite (a := 51) (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (show count s 59 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 59) (n := 4) (m := 27) (bounds.width4 59 (by decide)) (joinIntervals (a := 63) (n := 5) (m := 22) (omitSite (a := 63) off63 (allowSite (a := 64) (allowSite (a := 65) (omitSite (a := 66) off66 (omitSite (a := 67) off67 (show count s 68 0 ≤ 0 from Nat.le_refl 0)))))) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
  | true =>
    cases h59 : s 59 with
    | false =>
      have off63 : s 63 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 0 21 (by decide) (by decide) left0 left21 left42 on
      have off62 : s 62 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 10 (by decide) (by decide) left32 left42 h52 on
      have off60 : s 60 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 36 8 (by decide) (by decide) left36 left44 h52 on
      have off58 : s 58 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 19 (by decide) (by decide) left1 left20 left39 on
      have off57 : s 57 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 18 13 (by decide) (by decide) left18 left31 left44 on
      have off56 : s 56 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
      have off50 : s 50 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
        exact free 1 15 (by decide) (by decide) left1 left16 left31 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 42 1 (by decide) (by decide) left42 left43 left44 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (allowSite (a := 51) (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) off60 (allowSite (a := 61) (omitSite (a := 62) off62 (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      cases h51 : s 51 with
      | false =>
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off62 : s 62 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 10 (by decide) (by decide) left32 left42 h52 on
        have off60 : s 60 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 36 8 (by decide) (by decide) left36 left44 h52 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 13 (by decide) (by decide) left18 left31 left44 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
          exact free 1 15 (by decide) (by decide) left1 left16 left31 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 18) (m := 26) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) h51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (allowSite (a := 61) (omitSite (a := 62) off62 (omitSite (a := 63) off63 (show count s 64 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 64) (n := 4) (m := 22) (bounds.width4 64 (by decide)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
      | true =>
        have off75 : s 75 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 27 16 (by decide) (by decide) left27 left43 h59 on
        have off74 : s 74 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 29 15 (by decide) (by decide) left29 left44 h59 on
        have off73 : s 73 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 7 22 (by decide) (by decide) left7 left29 h51 on
        have off72 : s 72 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 12 20 (by decide) (by decide) left12 left32 h52 on
        have off70 : s 70 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 13 19 (by decide) (by decide) left13 left32 h51 on
        have off68 : s 68 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 16 (by decide) (by decide) left20 left36 h52 on
        have off67 : s 67 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 43 8 (by decide) (by decide) left43 h51 h59 on
        have off66 : s 66 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 21 15 (by decide) (by decide) left21 left36 h51 on
        have off63 : s 63 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 21 (by decide) (by decide) left0 left21 left42 on
        have off62 : s 62 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 10 (by decide) (by decide) left32 left42 h52 on
        have off60 : s 60 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 36 8 (by decide) (by decide) left36 left44 h52 on
        have off58 : s 58 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 19 (by decide) (by decide) left1 left20 left39 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 13 (by decide) (by decide) left18 left31 left44 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 20 12 (by decide) (by decide) left20 left32 left44 on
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
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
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
          exact free 1 15 (by decide) (by decide) left1 left16 left31 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 7) (m := 37) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (allowSite (a := 51) (allowSite (a := 52) (show count s 53 0 ≤ 0 from Nat.le_refl 0)))))))) (joinIntervals (a := 53) (n := 23) (m := 14) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (allowSite (a := 61) (omitSite (a := 62) off62 (omitSite (a := 63) off63 (allowSite (a := 64) (allowSite (a := 65) (omitSite (a := 66) off66 (omitSite (a := 67) off67 (omitSite (a := 68) off68 (allowSite (a := 69) (omitSite (a := 70) off70 (allowSite (a := 71) (omitSite (a := 72) off72 (omitSite (a := 73) off73 (omitSite (a := 74) off74 (omitSite (a := 75) off75 (show count s 76 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (bounds.width14 76 (by decide))))) (by decide : 17 ≤ 19)

end Erdos142Interval90.PhysicalCaps
