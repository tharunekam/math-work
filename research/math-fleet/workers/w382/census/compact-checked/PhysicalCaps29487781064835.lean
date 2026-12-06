import PhysicalCapsCore
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
theorem physical29487781064835 {s : Nat → Bool} (free : Free s 90) (bounds : SmallCaps s)
    (left : ∀ i, i < 45 → (29487781064835 : Nat).testBit i = true → s i = true) :
    count s 45 45 ≤ 19 := by
  have left0 := left 0 (by decide) (by decide)
  have left1 := left 1 (by decide) (by decide)
  have left13 := left 13 (by decide) (by decide)
  have left16 := left 16 (by decide) (by decide)
  have left17 := left 17 (by decide) (by decide)
  have left18 := left 18 (by decide) (by decide)
  have left20 := left 20 (by decide) (by decide)
  have left21 := left 21 (by decide) (by decide)
  have left27 := left 27 (by decide) (by decide)
  have left29 := left 29 (by decide) (by decide)
  have left31 := left 31 (by decide) (by decide)
  have left32 := left 32 (by decide) (by decide)
  have left36 := left 36 (by decide) (by decide)
  have left38 := left 38 (by decide) (by decide)
  have left39 := left 39 (by decide) (by decide)
  have left41 := left 41 (by decide) (by decide)
  have left43 := left 43 (by decide) (by decide)
  have left44 := left 44 (by decide) (by decide)
  cases h59 : s 59 with
  | false =>
    cases h60 : s 60 with
    | false =>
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
        exact free 18 13 (by decide) (by decide) left18 left31 left44 on
      have off56 : s 56 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 20 12 (by decide) (by decide) left20 left32 left44 on
      have off55 : s 55 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 13 14 (by decide) (by decide) left13 left27 left41 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 12 (by decide) (by decide) left17 left29 left41 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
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
        exact free 38 3 (by decide) (by decide) left38 left41 left44 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (omitSite (a := 60) h60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 5) (m := 23) (bounds.width5 62 (by decide)) (bounds.width23 67 (by decide))))) (by decide : 19 ≤ 19)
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
        exact free 13 14 (by decide) (by decide) left13 left27 left41 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 12 (by decide) (by decide) left17 left29 left41 on
      have off52 : s 52 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 36 8 (by decide) (by decide) left36 left44 on h60
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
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
        exact free 38 3 (by decide) (by decide) left38 left41 left44 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 14) (m := 30) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) off52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (omitSite (a := 59) h59 (show count s 60 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 60) (n := 22) (m := 8) (bounds.width22 60 (by decide)) (joinIntervals (a := 82) (n := 1) (m := 7) (omitSite (a := 82) off82 (show count s 83 0 ≤ 0 from Nat.le_refl 0)) (bounds.width7 83 (by decide)))))) (by decide : 18 ≤ 19)
  | true =>
    cases h52 : s 52 with
    | false =>
      have off75 : s 75 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 27 16 (by decide) (by decide) left27 left43 h59 on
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
        exact free 13 14 (by decide) (by decide) left13 left27 left41 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 12 (by decide) (by decide) left17 left29 left41 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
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
        exact free 38 3 (by decide) (by decide) left38 left41 left44 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 14) (m := 31) (omitSite (a := 45) off45 (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (omitSite (a := 52) h52 (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (show count s 59 0 ≤ 0 from Nat.le_refl 0))))))))))))))) (joinIntervals (a := 59) (n := 16) (m := 15) (bounds.width16 59 (by decide)) (joinIntervals (a := 75) (n := 1) (m := 14) (omitSite (a := 75) off75 (show count s 76 0 ≤ 0 from Nat.le_refl 0)) (bounds.width14 76 (by decide))))) (by decide : 19 ≤ 19)
    | true =>
      have off75 : s 75 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 27 16 (by decide) (by decide) left27 left43 h59 on
      have off74 : s 74 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 29 15 (by decide) (by decide) left29 left44 h59 on
      have off61 : s 61 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 1 20 (by decide) (by decide) left1 left21 left41 on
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
        exact free 13 14 (by decide) (by decide) left13 left27 left41 on
      have off54 : s 54 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 11 (by decide) (by decide) left21 left32 left43 on
      have off53 : s 53 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 17 12 (by decide) (by decide) left17 left29 left41 on
      have off51 : s 51 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 21 10 (by decide) (by decide) left21 left31 left41 on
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
        exact free 38 3 (by decide) (by decide) left38 left41 left44 on
      have off46 : s 46 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 31 5 (by decide) (by decide) left31 left36 left41 on
      have off45 : s 45 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact free 39 2 (by decide) (by decide) left39 left41 left43 on
      exact Nat.le_trans (joinIntervals (a := 45) (n := 1) (m := 44) (omitSite (a := 45) off45 (show count s 46 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 46) (n := 16) (m := 28) (omitSite (a := 46) off46 (omitSite (a := 47) off47 (omitSite (a := 48) off48 (omitSite (a := 49) off49 (omitSite (a := 50) off50 (omitSite (a := 51) off51 (allowSite (a := 52) (omitSite (a := 53) off53 (omitSite (a := 54) off54 (omitSite (a := 55) off55 (omitSite (a := 56) off56 (omitSite (a := 57) off57 (omitSite (a := 58) off58 (allowSite (a := 59) (omitSite (a := 60) off60 (omitSite (a := 61) off61 (show count s 62 0 ≤ 0 from Nat.le_refl 0))))))))))))))))) (joinIntervals (a := 62) (n := 12) (m := 16) (bounds.width12 62 (by decide)) (joinIntervals (a := 74) (n := 1) (m := 15) (omitSite (a := 74) off74 (show count s 75 0 ≤ 0 from Nat.le_refl 0)) (joinIntervals (a := 75) (n := 1) (m := 14) (omitSite (a := 75) off75 (show count s 76 0 ≤ 0 from Nat.le_refl 0)) (bounds.width14 76 (by decide))))))) (by decide : 19 ≤ 19)

end Erdos142Interval90.PhysicalCaps
