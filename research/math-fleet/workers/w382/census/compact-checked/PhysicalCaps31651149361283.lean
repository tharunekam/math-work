import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical31651149361283 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (31651149361283 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 19 := by
  have left0 := left 0 (by decide) (by decide)
  have left1 := left 1 (by decide) (by decide)
  have left7 := left 7 (by decide) (by decide)
  have left12 := left 12 (by decide) (by decide)
  have left15 := left 15 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
  have left17 := left 17 (by decide) (by decide)
  have left23 := left 23 (by decide) (by decide)
  have left24 := left 24 (by decide) (by decide)
  have left25 := left 25 (by decide) (by decide)
  have left27 := left 27 (by decide) (by decide)
  have left28 := left 28 (by decide) (by decide)
  have left30 := left 30 (by decide) (by decide)
  have left32 := left 32 (by decide) (by decide)
  have left35 := left 35 (by decide) (by decide)
  have left38 := left 38 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  cases h53 : s 53 with
  | false =>
    cases h54 : s 54 with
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
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) h53 (omitSite (a := 54) h54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 5) (m := 23) (bounds.width5 62 (by decide)) (bounds.width23 67 (by decide))))) (by decide : 19 ≤ 19)
      | true =>
        have off88 : s 88 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 1 29 (by decide) (by decide) left1 left30 h59 on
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
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
        exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) h53 (omitSite (a := 54) h54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 4) (m := 24) (bounds.width4 62 (by decide)) (joinIntervals (a := 66) (n := 22) (m := 2) (bounds.width22 66 (by decide)) (joinIntervals (a := 88) (n := 1) (m := 1) (omitSite (a := 88) off88 (show count s 89 0 ≤ 0 from Nat.le_refl 0)) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))) (by decide : 19 ≤ 19)
    | true =>
      cases h59 : s 59 with
      | false =>
        have off66 : s 66 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 30 12 (by decide) (by decide) left30 left42 h54 on
        have off65 : s 65 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 11 (by decide) (by decide) left32 left43 h54 on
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
          exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
        exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) h53 (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) off60 (omitSite (a := 61) off61 (allowSite (a := 62) (allowSite (a := 63) (allowSite (a := 64) (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 19 ≤ 19)
      | true =>
        cases h63 : s 63 with
        | false =>
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 30 12 (by decide) (by decide) left30 left42 h54 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 11 (by decide) (by decide) left32 left43 h54 on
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
            exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) h53 (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (allowSite (a := 62) (omitSite (a := 63) h63 (allowSite (a := 64) (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 19 ≤ 19)
        | true =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 1 29 (by decide) (by decide) left1 left30 h59 on
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 24 (by decide) (by decide) left15 left39 h63 on
          have off83 : s 83 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 20 (by decide) (by decide) left23 left43 h63 on
          have off82 : s 82 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 25 19 (by decide) (by decide) left25 left44 h63 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 27 (by decide) (by decide) left0 left27 h54 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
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
            exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
          exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) h53 (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 18) (m := 10) (bounds.width18 62 (by decide)) (joinIntervals (a := 80) (n := 1) (m := 9) (omitSite (a := 80) off80 (show count s 81 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 81) (n := 1) (m := 8) (omitSite (a := 81) off81 (show count s 82 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 82) (n := 1) (m := 7) (omitSite (a := 82) off82 (show count s 83 0 ≤ 0 from Nat.le_refl 0)) (omitSite (a := 83) off83 (allowSite (a := 84) (allowSite (a := 85) (allowSite (a := 86) (omitSite (a := 87) off87 (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0)))))))))))))) (by decide : 18 ≤ 19)
  | true =>
    cases h54 : s 54 with
    | false =>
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
        exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
      exact Nat.le_trans (joinIntervals (a := 45) (n := 18) (m := 27) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (allowSite (a := 53) (omitSite (a := 54) h54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (show count s 63 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (joinIntervals (a := 63) (n := 4) (m := 23) (bounds.width4 63 (by decide)) (joinIntervals (a := 67) (n := 1) (m := 22) (omitSite (a := 67) off67 (show count s 68 0 ≤ 0 from Nat.le_refl 0)) (bounds.width22 68 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      have off69 : s 69 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 24 15 (by decide) (by decide) left24 left39 h54 on
      have off68 : s 68 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 23 15 (by decide) (by decide) left23 left38 h53 on
      have off67 : s 67 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 25 14 (by decide) (by decide) left25 left39 h53 on
      have off66 : s 66 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 30 12 (by decide) (by decide) left30 left42 h54 on
      have off65 : s 65 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 32 11 (by decide) (by decide) left32 left43 h54 on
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
        exact free 0 16 (by decide) (by decide) left0 left16 left32 on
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
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 1) (m := 43) (omitSite (a := 46) off46 (show count s 47 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 47) (n := 23) (m := 20) (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (allowSite (a := 53) (allowSite (a := 54) (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (allowSite (a := 64) (omitSite (a := 65) off65 (omitSite (a := 66) off66 (omitSite (a := 67) off67 (omitSite (a := 68) off68 (omitSite (a := 69) off69 (show count s 70 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (bounds.width20 70 (by decide))))) (by decide : 18 ≤ 19)

end Erdos142Interval90.PhysicalCaps
