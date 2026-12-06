import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical31804531573431 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (31804531573431 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 16 := by
  have left0 := left 0 (by decide) (by decide)
  have left2 := left 2 (by decide) (by decide)
  have left4 := left 4 (by decide) (by decide)
  have left5 := left 5 (by decide) (by decide)
  have left7 := left 7 (by decide) (by decide)
  have left9 := left 9 (by decide) (by decide)
  have left15 := left 15 (by decide) (by decide)
  have left17 := left 17 (by decide) (by decide)
  have left18 := left 18 (by decide) (by decide)
  have left19 := left 19 (by decide) (by decide)
  have left22 := left 22 (by decide) (by decide)
  have left23 := left 23 (by decide) (by decide)
  have left24 := left 24 (by decide) (by decide)
  have left28 := left 28 (by decide) (by decide)
  have left32 := left 32 (by decide) (by decide)
  have left34 := left 34 (by decide) (by decide)
  have left35 := left 35 (by decide) (by decide)
  have left37 := left 37 (by decide) (by decide)
  have left38 := left 38 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left42 := left 42 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  cases h59 : s 59 with
  | false =>
    cases h60 : s 60 with
    | false =>
      cases h53 : s 53 with
      | false =>
        have off66 : s 66 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 22 (by decide) (by decide) left0 left22 left44 on
        have off65 : s 65 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 2 21 (by decide) (by decide) left2 left23 left44 on
        have off64 : s 64 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 4 20 (by decide) (by decide) left4 left24 left44 on
        have off62 : s 62 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 5 19 (by decide) (by decide) left5 left24 left43 on
        have off61 : s 61 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 4 19 (by decide) (by decide) left4 left23 left42 on
        have off57 : s 57 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 0 19 (by decide) (by decide) left0 left19 left38 on
        have off56 : s 56 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 5 17 (by decide) (by decide) left5 left22 left39 on
        have off55 : s 55 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 7 16 (by decide) (by decide) left7 left23 left39 on
        have off54 : s 54 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 24 10 (by decide) (by decide) left24 left34 left44 on
        have off52 : s 52 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 22 10 (by decide) (by decide) left22 left32 left42 on
        have off51 : s 51 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 9 14 (by decide) (by decide) left9 left23 left37 on
        have off50 : s 50 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 32 6 (by decide) (by decide) left32 left38 left44 on
        have off49 : s 49 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 34 5 (by decide) (by decide) left34 left39 left44 on
        have off48 : s 48 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 18 10 (by decide) (by decide) left18 left28 left38 on
        have off47 : s 47 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 35 4 (by decide) (by decide) left35 left39 left43 on
        have off46 : s 46 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 34 4 (by decide) (by decide) left34 left38 left42 on
        have off45 : s 45 = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          exact free 42 1 (by decide) (by decide) left42 left43 left44 on
        exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
      | true =>
        cases h63 : s 63 with
        | false =>
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
        | true =>
          have off73 : s 73 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 43 10 (by decide) (by decide) left43 h53 h63 on
          have off72 : s 72 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 19 (by decide) (by decide) left15 left34 h53 on
          have off71 : s 71 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 18 (by decide) (by decide) left17 left35 h53 on
          have off68 : s 68 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 15 (by decide) (by decide) left23 left38 h53 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 5) (m := 39) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (show count s 51 0 ≤ 0 from Nat.le_refl 0)))))) (joinIntervals (a := 51) (n := 23) (m := 16) (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (show count s 74 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (bounds.width16 74 (by decide))))) (by decide : 16 ≤ 16)
    | true =>
      cases h53 : s 53 with
      | false =>
        cases h63 : s 63 with
        | false =>
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
        | true =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 28 (by decide) (by decide) left4 left32 h60 on
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 24 (by decide) (by decide) left15 left39 h63 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (joinIntervals (a := 67) (n := 20) (m := 3) (bounds.width20 67 (by decide)) (joinIntervals (a := 87) (n := 1) (m := 2) (omitSite (a := 87) off87 (show count s 88 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 88) (n := 1) (m := 1) (omitSite (a := 88) off88 (show count s 89 0 ≤ 0 from Nat.le_refl 0)) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0)))))) (by decide : 16 ≤ 16)
      | true =>
        cases h63 : s 63 with
        | false =>
          cases h85 : s 85 with
          | false =>
            cases h74 : s 74 with
            | false =>
              cases h73 : s 73 with
              | false =>
                have off88 : s 88 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 28 (by decide) (by decide) left4 left32 h60 on
                have off81 : s 81 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 18 21 (by decide) (by decide) left18 left39 h60 on
                have off78 : s 78 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 24 18 (by decide) (by decide) left24 left42 h60 on
                have off76 : s 76 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 28 16 (by decide) (by decide) left28 left44 h60 on
                have off72 : s 72 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 15 19 (by decide) (by decide) left15 left34 h53 on
                have off71 : s 71 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 17 18 (by decide) (by decide) left17 left35 h53 on
                have off68 : s 68 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 23 15 (by decide) (by decide) left23 left38 h53 on
                have off66 : s 66 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 0 22 (by decide) (by decide) left0 left22 left44 on
                have off65 : s 65 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 2 21 (by decide) (by decide) left2 left23 left44 on
                have off64 : s 64 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 20 (by decide) (by decide) left4 left24 left44 on
                have off62 : s 62 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 5 19 (by decide) (by decide) left5 left24 left43 on
                have off61 : s 61 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 19 (by decide) (by decide) left4 left23 left42 on
                have off57 : s 57 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 0 19 (by decide) (by decide) left0 left19 left38 on
                have off56 : s 56 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 5 17 (by decide) (by decide) left5 left22 left39 on
                have off55 : s 55 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 7 16 (by decide) (by decide) left7 left23 left39 on
                have off54 : s 54 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 24 10 (by decide) (by decide) left24 left34 left44 on
                have off52 : s 52 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 22 10 (by decide) (by decide) left22 left32 left42 on
                have off51 : s 51 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 9 14 (by decide) (by decide) left9 left23 left37 on
                have off50 : s 50 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 32 6 (by decide) (by decide) left32 left38 left44 on
                have off49 : s 49 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 34 5 (by decide) (by decide) left34 left39 left44 on
                have off48 : s 48 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 18 10 (by decide) (by decide) left18 left28 left38 on
                have off47 : s 47 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 35 4 (by decide) (by decide) left35 left39 left43 on
                have off46 : s 46 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 34 4 (by decide) (by decide) left34 left38 left42 on
                have off45 : s 45 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 42 1 (by decide) (by decide) left42 left43 left44 on
                exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) h73 (omitSite (a := 74) h74 (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (allowSite (a := 79) (allowSite (a := 80) (omitSite (a := 81) off81 (allowSite (a := 82) (allowSite (a := 83) (allowSite (a := 84) (omitSite (a := 85) h85 (allowSite (a := 86) (allowSite (a := 87) (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 16 ≤ 16)
              | true =>
                have off88 : s 88 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 28 (by decide) (by decide) left4 left32 h60 on
                have off81 : s 81 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 18 21 (by decide) (by decide) left18 left39 h60 on
                have off78 : s 78 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 24 18 (by decide) (by decide) left24 left42 h60 on
                have off76 : s 76 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 28 16 (by decide) (by decide) left28 left44 h60 on
                have off72 : s 72 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 15 19 (by decide) (by decide) left15 left34 h53 on
                have off71 : s 71 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 17 18 (by decide) (by decide) left17 left35 h53 on
                have off68 : s 68 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 23 15 (by decide) (by decide) left23 left38 h53 on
                have off66 : s 66 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 0 22 (by decide) (by decide) left0 left22 left44 on
                have off65 : s 65 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 2 21 (by decide) (by decide) left2 left23 left44 on
                have off64 : s 64 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 20 (by decide) (by decide) left4 left24 left44 on
                have off62 : s 62 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 5 19 (by decide) (by decide) left5 left24 left43 on
                have off61 : s 61 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 4 19 (by decide) (by decide) left4 left23 left42 on
                have off58 : s 58 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 28 15 (by decide) (by decide) left28 left43 on h73
                have off57 : s 57 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 0 19 (by decide) (by decide) left0 left19 left38 on
                have off56 : s 56 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 5 17 (by decide) (by decide) left5 left22 left39 on
                have off55 : s 55 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 7 16 (by decide) (by decide) left7 left23 left39 on
                have off54 : s 54 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 24 10 (by decide) (by decide) left24 left34 left44 on
                have off52 : s 52 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 22 10 (by decide) (by decide) left22 left32 left42 on
                have off51 : s 51 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 9 14 (by decide) (by decide) left9 left23 left37 on
                have off50 : s 50 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 32 6 (by decide) (by decide) left32 left38 left44 on
                have off49 : s 49 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 34 5 (by decide) (by decide) left34 left39 left44 on
                have off48 : s 48 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 18 10 (by decide) (by decide) left18 left28 left38 on
                have off47 : s 47 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 35 4 (by decide) (by decide) left35 left39 left43 on
                have off46 : s 46 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 34 4 (by decide) (by decide) left34 left38 left42 on
                have off45 : s 45 = false := by
                  apply Bool.eq_false_iff.mpr
                  intro on
                  exact free 42 1 (by decide) (by decide) left42 left43 left44 on
                exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (allowSite (a := 73) (omitSite (a := 74) h74 (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (allowSite (a := 79) (allowSite (a := 80) (omitSite (a := 81) off81 (allowSite (a := 82) (allowSite (a := 83) (allowSite (a := 84) (omitSite (a := 85) h85 (allowSite (a := 86) (allowSite (a := 87) (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 16 ≤ 16)
            | true =>
              have off67 : s 67 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 53 7 (by decide) (by decide) h53 h60 on h74
              have off66 : s 66 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 0 22 (by decide) (by decide) left0 left22 left44 on
              have off65 : s 65 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 2 21 (by decide) (by decide) left2 left23 left44 on
              have off64 : s 64 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 4 20 (by decide) (by decide) left4 left24 left44 on
              have off62 : s 62 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 5 19 (by decide) (by decide) left5 left24 left43 on
              have off61 : s 61 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 4 19 (by decide) (by decide) left4 left23 left42 on
              have off57 : s 57 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 0 19 (by decide) (by decide) left0 left19 left38 on
              have off56 : s 56 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 5 17 (by decide) (by decide) left5 left22 left39 on
              have off55 : s 55 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 7 16 (by decide) (by decide) left7 left23 left39 on
              have off54 : s 54 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 24 10 (by decide) (by decide) left24 left34 left44 on
              have off52 : s 52 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 22 10 (by decide) (by decide) left22 left32 left42 on
              have off51 : s 51 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 9 14 (by decide) (by decide) left9 left23 left37 on
              have off50 : s 50 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 32 6 (by decide) (by decide) left32 left38 left44 on
              have off49 : s 49 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 34 5 (by decide) (by decide) left34 left39 left44 on
              have off48 : s 48 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 18 10 (by decide) (by decide) left18 left28 left38 on
              have off47 : s 47 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 35 4 (by decide) (by decide) left35 left39 left43 on
              have off46 : s 46 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 34 4 (by decide) (by decide) left34 left38 left42 on
              have off45 : s 45 = false := by
                apply Bool.eq_false_iff.mpr
                intro on
                exact free 42 1 (by decide) (by decide) left42 left43 left44 on
              exact Nat.le_trans (joinIntervals (a := 45) (n := 23) (m := 22) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (omitSite (a := 67) off67 (show count s 68 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (bounds.width22 68 (by decide))) (by decide : 16 ≤ 16)
          | true =>
            have off69 : s 69 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 37 16 (by decide) (by decide) left37 h53 on h85
            have off68 : s 68 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 15 (by decide) (by decide) left23 left38 h53 on
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 1) (m := 43) (omitSite (a := 46) off46 (show count s 47 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 47) (n := 23) (m := 20) (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (allowSite (a := 67) (omitSite (a := 68) off68 (omitSite (a := 69) off69 (show count s 70 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (bounds.width20 70 (by decide))))) (by decide : 16 ≤ 16)
        | true =>
          cases h74 : s 74 with
          | false =>
            have off88 : s 88 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 28 (by decide) (by decide) left4 left32 h60 on
            have off87 : s 87 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 24 (by decide) (by decide) left15 left39 h63 on
            have off83 : s 83 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 20 (by decide) (by decide) left23 left43 h63 on
            have off81 : s 81 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 21 (by decide) (by decide) left18 left39 h60 on
            have off78 : s 78 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 18 (by decide) (by decide) left24 left42 h60 on
            have off76 : s 76 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 28 16 (by decide) (by decide) left28 left44 h60 on
            have off73 : s 73 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 43 10 (by decide) (by decide) left43 h53 h63 on
            have off72 : s 72 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 19 (by decide) (by decide) left15 left34 h53 on
            have off71 : s 71 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 17 18 (by decide) (by decide) left17 left35 h53 on
            have off68 : s 68 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 15 (by decide) (by decide) left23 left38 h53 on
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (omitSite (a := 74) h74 (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (allowSite (a := 79) (allowSite (a := 80) (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (allowSite (a := 84) (allowSite (a := 85) (allowSite (a := 86) (omitSite (a := 87) off87 (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 16 ≤ 16)
          | true =>
            have off88 : s 88 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 28 (by decide) (by decide) left4 left32 h60 on
            have off87 : s 87 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 24 (by decide) (by decide) left15 left39 h63 on
            have off83 : s 83 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 20 (by decide) (by decide) left23 left43 h63 on
            have off81 : s 81 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 21 (by decide) (by decide) left18 left39 h60 on
            have off78 : s 78 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 18 (by decide) (by decide) left24 left42 h60 on
            have off76 : s 76 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 28 16 (by decide) (by decide) left28 left44 h60 on
            have off73 : s 73 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 43 10 (by decide) (by decide) left43 h53 h63 on
            have off72 : s 72 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 19 (by decide) (by decide) left15 left34 h53 on
            have off71 : s 71 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 17 18 (by decide) (by decide) left17 left35 h53 on
            have off68 : s 68 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 15 (by decide) (by decide) left23 left38 h53 on
            have off67 : s 67 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 53 7 (by decide) (by decide) h53 h60 on h74
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (omitSite (a := 59) h59 (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (omitSite (a := 67) off67 (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (allowSite (a := 74) (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (allowSite (a := 79) (allowSite (a := 80) (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (allowSite (a := 84) (allowSite (a := 85) (allowSite (a := 86) (omitSite (a := 87) off87 (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 16 ≤ 16)
  | true =>
    cases h53 : s 53 with
    | false =>
      cases h60 : s 60 with
      | false =>
        cases h58 : s 58 with
        | false =>
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) h58 (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
        | true =>
          cases h63 : s 63 with
          | false =>
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
          | true =>
            have off87 : s 87 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 24 (by decide) (by decide) left15 left39 h63 on
            have off86 : s 86 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 27 (by decide) (by decide) left5 left32 h59 on
            have off84 : s 84 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 25 (by decide) (by decide) left9 left34 h59 on
            have off83 : s 83 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 20 (by decide) (by decide) left23 left43 h63 on
            have off81 : s 81 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 22 (by decide) (by decide) left15 left37 h59 on
            have off80 : s 80 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 17 21 (by decide) (by decide) left17 left38 h59 on
            have off79 : s 79 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 19 20 (by decide) (by decide) left19 left39 h59 on
            have off78 : s 78 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 20 (by decide) (by decide) left18 left38 h58 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 20) (m := 24) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (show count s 66 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))) (joinIntervals (a := 66) (n := 12) (m := 12) (bounds.width12 66 (by decide)) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (omitSite (a := 87) off87 (allowSite (a := 88) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0)))))))))))))))) (by decide : 15 ≤ 16)
      | true =>
        cases h63 : s 63 with
        | false =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 28 (by decide) (by decide) left4 left32 h60 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 27 (by decide) (by decide) left5 left32 h59 on
          have off84 : s 84 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 25 (by decide) (by decide) left9 left34 h59 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 22 (by decide) (by decide) left15 left37 h59 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
          have off79 : s 79 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 19 20 (by decide) (by decide) left19 left39 h59 on
          have off78 : s 78 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 18 (by decide) (by decide) left24 left42 h60 on
          have off76 : s 76 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 28 16 (by decide) (by decide) left28 left44 h60 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (joinIntervals (a := 67) (n := 7) (m := 16) (bounds.width7 67 (by decide)) (allowSite (a := 74) (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (allowSite (a := 83) (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (allowSite (a := 87) (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (by decide : 16 ≤ 16)
        | true =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 28 (by decide) (by decide) left4 left32 h60 on
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 24 (by decide) (by decide) left15 left39 h63 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 27 (by decide) (by decide) left5 left32 h59 on
          have off84 : s 84 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 25 (by decide) (by decide) left9 left34 h59 on
          have off83 : s 83 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 20 (by decide) (by decide) left23 left43 h63 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 22 (by decide) (by decide) left15 left37 h59 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
          have off79 : s 79 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 19 20 (by decide) (by decide) left19 left39 h59 on
          have off78 : s 78 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 18 (by decide) (by decide) left24 left42 h60 on
          have off76 : s 76 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 28 16 (by decide) (by decide) left28 left44 h60 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) h53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (joinIntervals (a := 67) (n := 7) (m := 16) (bounds.width7 67 (by decide)) (allowSite (a := 74) (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (omitSite (a := 87) off87 (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))) (by decide : 15 ≤ 16)
    | true =>
      cases h60 : s 60 with
      | false =>
        cases h63 : s 63 with
        | false =>
          cases h58 : s 58 with
          | false =>
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) h58 (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (bounds.width23 67 (by decide))) (by decide : 16 ≤ 16)
          | true =>
            have off86 : s 86 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 27 (by decide) (by decide) left5 left32 h59 on
            have off84 : s 84 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 25 (by decide) (by decide) left9 left34 h59 on
            have off81 : s 81 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 22 (by decide) (by decide) left15 left37 h59 on
            have off80 : s 80 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 17 21 (by decide) (by decide) left17 left38 h59 on
            have off79 : s 79 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 19 20 (by decide) (by decide) left19 left39 h59 on
            have off78 : s 78 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 20 (by decide) (by decide) left18 left38 h58 on
            have off73 : s 73 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 28 15 (by decide) (by decide) left28 left43 h58 on
            have off72 : s 72 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 15 19 (by decide) (by decide) left15 left34 h53 on
            have off71 : s 71 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 17 18 (by decide) (by decide) left17 left35 h53 on
            have off68 : s 68 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 23 15 (by decide) (by decide) left23 left38 h53 on
            have off66 : s 66 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 22 (by decide) (by decide) left0 left22 left44 on
            have off65 : s 65 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 2 21 (by decide) (by decide) left2 left23 left44 on
            have off64 : s 64 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 20 (by decide) (by decide) left4 left24 left44 on
            have off62 : s 62 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 19 (by decide) (by decide) left5 left24 left43 on
            have off61 : s 61 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 4 19 (by decide) (by decide) left4 left23 left42 on
            have off57 : s 57 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 0 19 (by decide) (by decide) left0 left19 left38 on
            have off56 : s 56 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 5 17 (by decide) (by decide) left5 left22 left39 on
            have off55 : s 55 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 7 16 (by decide) (by decide) left7 left23 left39 on
            have off54 : s 54 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 24 10 (by decide) (by decide) left24 left34 left44 on
            have off52 : s 52 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 22 10 (by decide) (by decide) left22 left32 left42 on
            have off51 : s 51 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 9 14 (by decide) (by decide) left9 left23 left37 on
            have off50 : s 50 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 32 6 (by decide) (by decide) left32 left38 left44 on
            have off49 : s 49 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 5 (by decide) (by decide) left34 left39 left44 on
            have off48 : s 48 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 18 10 (by decide) (by decide) left18 left28 left38 on
            have off47 : s 47 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 35 4 (by decide) (by decide) left35 left39 left43 on
            have off46 : s 46 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 34 4 (by decide) (by decide) left34 left38 left42 on
            have off45 : s 45 = false := by
              apply Bool.eq_false_iff.mpr
              intro on
              exact free 42 1 (by decide) (by decide) left42 left43 left44 on
            exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 5) (m := 39) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (show count s 51 0 ≤ 0 from Nat.le_refl 0)))))) (joinIntervals (a := 51) (n := 23) (m := 16) (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (show count s 74 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (joinIntervals (a := 74) (n := 4) (m := 12) (bounds.width4 74 (by decide)) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (allowSite (a := 83) (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (allowSite (a := 87) (allowSite (a := 88) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (by decide : 15 ≤ 16)
        | true =>
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 24 (by decide) (by decide) left15 left39 h63 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 27 (by decide) (by decide) left5 left32 h59 on
          have off84 : s 84 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 25 (by decide) (by decide) left9 left34 h59 on
          have off83 : s 83 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 20 (by decide) (by decide) left23 left43 h63 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 22 (by decide) (by decide) left15 left37 h59 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
          have off79 : s 79 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 19 20 (by decide) (by decide) left19 left39 h59 on
          have off73 : s 73 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 43 10 (by decide) (by decide) left43 h53 h63 on
          have off72 : s 72 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 19 (by decide) (by decide) left15 left34 h53 on
          have off71 : s 71 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 18 (by decide) (by decide) left17 left35 h53 on
          have off68 : s 68 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 15 (by decide) (by decide) left23 left38 h53 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 5) (m := 39) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (show count s 51 0 ≤ 0 from Nat.le_refl 0)))))) (joinIntervals (a := 51) (n := 23) (m := 16) (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (omitSite (a := 60) h60 (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (show count s 74 0 ≤ 0 from Nat.le_refl 0)))))))))))))))))))))))) (joinIntervals (a := 74) (n := 4) (m := 12) (bounds.width4 74 (by decide)) (allowSite (a := 78) (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (omitSite (a := 87) off87 (allowSite (a := 88) (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (by decide : 15 ≤ 16)
      | true =>
        cases h63 : s 63 with
        | false =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 28 (by decide) (by decide) left4 left32 h60 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 27 (by decide) (by decide) left5 left32 h59 on
          have off84 : s 84 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 25 (by decide) (by decide) left9 left34 h59 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 22 (by decide) (by decide) left15 left37 h59 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
          have off79 : s 79 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 19 20 (by decide) (by decide) left19 left39 h59 on
          have off78 : s 78 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 18 (by decide) (by decide) left24 left42 h60 on
          have off76 : s 76 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 28 16 (by decide) (by decide) left28 left44 h60 on
          have off72 : s 72 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 19 (by decide) (by decide) left15 left34 h53 on
          have off71 : s 71 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 18 (by decide) (by decide) left17 left35 h53 on
          have off68 : s 68 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 15 (by decide) (by decide) left23 left38 h53 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (omitSite (a := 63) h63 (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (allowSite (a := 73) (allowSite (a := 74) (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (allowSite (a := 83) (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (allowSite (a := 87) (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 16 ≤ 16)
        | true =>
          have off88 : s 88 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 28 (by decide) (by decide) left4 left32 h60 on
          have off87 : s 87 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 24 (by decide) (by decide) left15 left39 h63 on
          have off86 : s 86 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 27 (by decide) (by decide) left5 left32 h59 on
          have off84 : s 84 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 25 (by decide) (by decide) left9 left34 h59 on
          have off83 : s 83 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 20 (by decide) (by decide) left23 left43 h63 on
          have off81 : s 81 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 22 (by decide) (by decide) left15 left37 h59 on
          have off80 : s 80 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 21 (by decide) (by decide) left17 left38 h59 on
          have off79 : s 79 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 19 20 (by decide) (by decide) left19 left39 h59 on
          have off78 : s 78 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 18 (by decide) (by decide) left24 left42 h60 on
          have off76 : s 76 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 28 16 (by decide) (by decide) left28 left44 h60 on
          have off73 : s 73 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 43 10 (by decide) (by decide) left43 h53 h63 on
          have off72 : s 72 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 15 19 (by decide) (by decide) left15 left34 h53 on
          have off71 : s 71 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 17 18 (by decide) (by decide) left17 left35 h53 on
          have off68 : s 68 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 23 15 (by decide) (by decide) left23 left38 h53 on
          have off66 : s 66 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 22 (by decide) (by decide) left0 left22 left44 on
          have off65 : s 65 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 2 21 (by decide) (by decide) left2 left23 left44 on
          have off64 : s 64 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 20 (by decide) (by decide) left4 left24 left44 on
          have off62 : s 62 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 19 (by decide) (by decide) left5 left24 left43 on
          have off61 : s 61 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 4 19 (by decide) (by decide) left4 left23 left42 on
          have off57 : s 57 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 0 19 (by decide) (by decide) left0 left19 left38 on
          have off56 : s 56 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 5 17 (by decide) (by decide) left5 left22 left39 on
          have off55 : s 55 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 7 16 (by decide) (by decide) left7 left23 left39 on
          have off54 : s 54 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 24 10 (by decide) (by decide) left24 left34 left44 on
          have off52 : s 52 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 22 10 (by decide) (by decide) left22 left32 left42 on
          have off51 : s 51 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 9 14 (by decide) (by decide) left9 left23 left37 on
          have off50 : s 50 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 32 6 (by decide) (by decide) left32 left38 left44 on
          have off49 : s 49 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 5 (by decide) (by decide) left34 left39 left44 on
          have off48 : s 48 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 18 10 (by decide) (by decide) left18 left28 left38 on
          have off47 : s 47 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 35 4 (by decide) (by decide) left35 left39 left43 on
          have off46 : s 46 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 34 4 (by decide) (by decide) left34 left38 left42 on
          have off45 : s 45 = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            exact free 42 1 (by decide) (by decide) left42 left43 left44 on
          exact Nat.le_trans (joinIntervals (a := 45) (n := 22) (m := 23) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (allowSite (a := 53) (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (allowSite (a := 58) (allowSite (a := 59) (allowSite (a := 60) (omitSite (a := 61) off61 (omitSite (a := 62) off62 (allowSite (a := 63) (omitSite (a := 64) off64 (omitSite (a := 65) off65 (omitSite (a := 66) off66 (show count s 67 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))) (allowSite (a := 67) (omitSite (a := 68) off68 (allowSite (a := 69) (allowSite (a := 70) (omitSite (a := 71) off71 (omitSite (a := 72) off72 (omitSite (a := 73) off73 (allowSite (a := 74) (allowSite (a := 75) (omitSite (a := 76) off76 (allowSite (a := 77) (omitSite (a := 78) off78 (omitSite (a := 79) off79 (omitSite (a := 80) off80 (omitSite (a := 81) off81 (allowSite (a := 82) (omitSite (a := 83) off83 (omitSite (a := 84) off84 (allowSite (a := 85) (omitSite (a := 86) off86 (omitSite (a := 87) off87 (omitSite (a := 88) off88 (allowSite (a := 89) (show count s 90 0 ≤ 0 from Nat.le_refl 0))))))))))))))))))))))))) (by decide : 14 ≤ 16)

end Erdos142Interval90.PhysicalCaps
