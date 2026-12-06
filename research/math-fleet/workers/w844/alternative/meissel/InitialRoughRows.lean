import BoundedMeissel
import Wheel30030

/-!
# The first 24 Legendre rows at the two remaining A247824 endpoints

The period-30030 theorem provides the complete row for the first six primes.
For each further prime, the previous row at the endpoint is reused, and the
Lean kernel evaluates the smaller quotient. The two public statements count
actual integers in the inclusive endpoint intervals.
-/

namespace W844.BoundedMeissel.InitialRows

open Finset
open W844.BoundedMeissel

private def wheelRow (ps : List ℕ) (t : ℕ) : ℕ :=
  ps.foldr advance ShortPeriod30030.wheel t

private theorem step {ps : List ℕ} {x p value cut : ℕ} (hp : p ≤ x)
    (before : wheelRow ps x = value) (right : wheelRow ps (x / p) = cut) :
    wheelRow (p :: ps) x = value - cut := by
  change advance p (wheelRow ps) x = value - cut
  simp only [advance, if_neg (Nat.not_lt.mpr hp), before, right]

private theorem interpret (ps : List ℕ) (y x : ℕ)
    (cover : primeList y = ps ++ primeList 13) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card = wheelRow ps x := by
  have wheel : (primeList 13).foldr advance id = ShortPeriod30030.wheel := by
    funext t
    exact (legendre_range 13 t).trans (ShortPeriod30030.count_rough t)
  rw [← legendre_range]
  change (primeList y).foldr advance id x = wheelRow ps x
  simp only [cover, List.foldr_append, wheel, wheelRow]

private def ps6 : List ℕ := []
private def ps7 : List ℕ := 17 :: ps6
private def ps8 : List ℕ := 19 :: ps7
private def ps9 : List ℕ := 23 :: ps8
private def ps10 : List ℕ := 29 :: ps9
private def ps11 : List ℕ := 31 :: ps10
private def ps12 : List ℕ := 37 :: ps11
private def ps13 : List ℕ := 41 :: ps12
private def ps14 : List ℕ := 43 :: ps13
private def ps15 : List ℕ := 47 :: ps14
private def ps16 : List ℕ := 53 :: ps15
private def ps17 : List ℕ := 59 :: ps16
private def ps18 : List ℕ := 61 :: ps17
private def ps19 : List ℕ := 67 :: ps18
private def ps20 : List ℕ := 71 :: ps19
private def ps21 : List ℕ := 73 :: ps20
private def ps22 : List ℕ := 79 :: ps21
private def ps23 : List ℕ := 83 :: ps22
private def ps24 : List ℕ := 89 :: ps23

private theorem covers89 : primeList 89 = ps24 ++ primeList 13 := by decide +kernel

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Endpoint1

private abbrev x : ℕ := 11092009835083

private theorem row6 : wheelRow ps6 x = 2127538349986 := by decide +kernel

private theorem row7 : wheelRow ps7 x = 2002389035283 :=
  step (p := 17) (by decide) row6
    (by decide +kernel : wheelRow ps6 (x / 17) = 125149314703)

private theorem row8 : wheelRow ps8 x = 1897000138689 :=
  step (p := 19) (by decide) row7
    (by decide +kernel : wheelRow ps7 (x / 19) = 105388896594)

private theorem row9 : wheelRow ps9 x = 1814521871790 :=
  step (p := 23) (by decide) row8
    (by decide +kernel : wheelRow ps8 (x / 23) = 82478266899)

private theorem row10 : wheelRow ps10 x = 1751952152072 :=
  step (p := 29) (by decide) row9
    (by decide +kernel : wheelRow ps9 (x / 29) = 62569719718)

private theorem row11 : wheelRow ps11 x = 1695437566519 :=
  step (p := 31) (by decide) row10
    (by decide +kernel : wheelRow ps10 (x / 31) = 56514585553)

private theorem row12 : wheelRow ps12 x = 1649614929583 :=
  step (p := 37) (by decide) row11
    (by decide +kernel : wheelRow ps11 (x / 37) = 45822636936)

private theorem row13 : wheelRow ps13 x = 1609380419103 :=
  step (p := 41) (by decide) row12
    (by decide +kernel : wheelRow ps12 (x / 41) = 40234510480)

private theorem row14 : wheelRow ps14 x = 1571952967511 :=
  step (p := 43) (by decide) row13
    (by decide +kernel : wheelRow ps13 (x / 43) = 37427451592)

private theorem row15 : wheelRow ps15 x = 1538507159698 :=
  step (p := 47) (by decide) row14
    (by decide +kernel : wheelRow ps14 (x / 47) = 33445807813)

private theorem row16 : wheelRow ps16 x = 1509478722704 :=
  step (p := 53) (by decide) row15
    (by decide +kernel : wheelRow ps15 (x / 53) = 29028436994)

private theorem row17 : wheelRow ps17 x = 1483894337386 :=
  step (p := 59) (by decide) row16
    (by decide +kernel : wheelRow ps16 (x / 59) = 25584385318)

private theorem row18 : wheelRow ps18 x = 1459568200342 :=
  step (p := 61) (by decide) row17
    (by decide +kernel : wheelRow ps17 (x / 61) = 24326137044)

private theorem row19 : wheelRow ps19 x = 1437783599777 :=
  step (p := 67) (by decide) row18
    (by decide +kernel : wheelRow ps18 (x / 67) = 21784600565)

private theorem row20 : wheelRow ps20 x = 1417533126055 :=
  step (p := 71) (by decide) row19
    (by decide +kernel : wheelRow ps19 (x / 71) = 20250473722)

private theorem row21 : wheelRow ps21 x = 1398114864065 :=
  step (p := 73) (by decide) row20
    (by decide +kernel : wheelRow ps20 (x / 73) = 19418261990)

private theorem row22 : wheelRow ps22 x = 1380417208607 :=
  step (p := 79) (by decide) row21
    (by decide +kernel : wheelRow ps21 (x / 79) = 17697655458)

private theorem row23 : wheelRow ps23 x = 1363785678908 :=
  step (p := 83) (by decide) row22
    (by decide +kernel : wheelRow ps22 (x / 83) = 16631529699)

private theorem row24 : wheelRow ps24 x = 1348462249694 :=
  step (p := 89) (by decide) row23
    (by decide +kernel : wheelRow ps23 (x / 89) = 15323429214)

theorem rough89 :
    ((Icc 1 11092009835083).filter (fun n => ∀ p ∈ Nat.primesLE 89, ¬ p ∣ n)).card = 1348462249694 :=
  (interpret ps24 89 11092009835083 covers89).trans row24

#print axioms rough89

end Endpoint1

namespace Endpoint2

private abbrev x : ℕ := 30110134441897

private theorem row6 : wheelRow ps6 x = 5775370442402 := by decide +kernel

private theorem row7 : wheelRow ps7 x = 5435642769319 :=
  step (p := 17) (by decide) row6
    (by decide +kernel : wheelRow ps6 (x / 17) = 339727673083)

private theorem row8 : wheelRow ps8 x = 5149556307775 :=
  step (p := 19) (by decide) row7
    (by decide +kernel : wheelRow ps7 (x / 19) = 286086461544)

private theorem row9 : wheelRow ps9 x = 4925662555265 :=
  step (p := 23) (by decide) row8
    (by decide +kernel : wheelRow ps8 (x / 23) = 223893752510)

private theorem row10 : wheelRow ps10 x = 4755812122328 :=
  step (p := 29) (by decide) row9
    (by decide +kernel : wheelRow ps9 (x / 29) = 169850432937)

private theorem row11 : wheelRow ps11 x = 4602398828058 :=
  step (p := 31) (by decide) row10
    (by decide +kernel : wheelRow ps10 (x / 31) = 153413294270)

private theorem row12 : wheelRow ps12 x = 4478009670549 :=
  step (p := 37) (by decide) row11
    (by decide +kernel : wheelRow ps11 (x / 37) = 124389157509)

private theorem row13 : wheelRow ps13 x = 4368789922484 :=
  step (p := 41) (by decide) row12
    (by decide +kernel : wheelRow ps12 (x / 41) = 109219748065)

private theorem row14 : wheelRow ps14 x = 4267190156824 :=
  step (p := 43) (by decide) row13
    (by decide +kernel : wheelRow ps13 (x / 43) = 101599765660)

private theorem row15 : wheelRow ps15 x = 4176398876901 :=
  step (p := 47) (by decide) row14
    (by decide +kernel : wheelRow ps14 (x / 47) = 90791279923)

private theorem row16 : wheelRow ps16 x = 4097598898117 :=
  step (p := 53) (by decide) row15
    (by decide +kernel : wheelRow ps15 (x / 53) = 78799978784)

private theorem row17 : wheelRow ps17 x = 4028148069278 :=
  step (p := 59) (by decide) row16
    (by decide +kernel : wheelRow ps16 (x / 59) = 69450828839)

private theorem row18 : wheelRow ps18 x = 3962112854795 :=
  step (p := 61) (by decide) row17
    (by decide +kernel : wheelRow ps17 (x / 61) = 66035214483)

private theorem row19 : wheelRow ps19 x = 3902976841329 :=
  step (p := 67) (by decide) row18
    (by decide +kernel : wheelRow ps18 (x / 67) = 59136013466)

private theorem row20 : wheelRow ps20 x = 3848005335302 :=
  step (p := 71) (by decide) row19
    (by decide +kernel : wheelRow ps19 (x / 71) = 54971506027)

private theorem row21 : wheelRow ps21 x = 3795292931721 :=
  step (p := 73) (by decide) row20
    (by decide +kernel : wheelRow ps20 (x / 73) = 52712403581)

private theorem row22 : wheelRow ps22 x = 3747251247321 :=
  step (p := 79) (by decide) row21
    (by decide +kernel : wheelRow ps21 (x / 79) = 48041684400)

private theorem row23 : wheelRow ps23 x = 3702103640972 :=
  step (p := 83) (by decide) row22
    (by decide +kernel : wheelRow ps22 (x / 83) = 45147606349)

private theorem cut89_20_338316117324 : wheelRow ps20 338316117324 = 43236016441 := by decide +kernel

private theorem cut89_20_4634467360 : wheelRow ps20 4634467360 = 592274234 := by decide +kernel

private theorem cut89_21_338316117324 : wheelRow ps21 338316117324 = 42643742207 :=
  step (p := 73) (by decide) cut89_20_338316117324 cut89_20_4634467360

private theorem cut89_20_4282482497 : wheelRow ps20 4282482497 = 547291525 := by decide +kernel

private theorem cut89_20_58664143 : wheelRow ps20 58664143 = 7496561 := by decide +kernel

private theorem cut89_21_4282482497 : wheelRow ps21 4282482497 = 539794964 :=
  step (p := 73) (by decide) cut89_20_4282482497 cut89_20_58664143

private theorem cut89_22_338316117324 : wheelRow ps22 338316117324 = 42103947243 :=
  step (p := 79) (by decide) cut89_21_338316117324 cut89_21_4282482497

private theorem cut89_20_4076097799 : wheelRow ps20 4076097799 = 520916107 := by decide +kernel

private theorem cut89_20_55836956 : wheelRow ps20 55836956 = 7135214 := by decide +kernel

private theorem cut89_21_4076097799 : wheelRow ps21 4076097799 = 513780893 :=
  step (p := 73) (by decide) cut89_20_4076097799 cut89_20_55836956

private theorem cut89_20_51596174 : wheelRow ps20 51596174 = 6593266 := by decide +kernel

private theorem cut89_20_706796 : wheelRow ps20 706796 = 90574 := by decide +kernel

private theorem cut89_21_51596174 : wheelRow ps21 51596174 = 6502692 :=
  step (p := 73) (by decide) cut89_20_51596174 cut89_20_706796

private theorem cut89_22_4076097799 : wheelRow ps22 4076097799 = 507278201 :=
  step (p := 79) (by decide) cut89_21_4076097799 cut89_21_51596174

private theorem cut89_23_338316117324 : wheelRow ps23 338316117324 = 41596669042 :=
  step (p := 83) (by decide) cut89_22_338316117324 cut89_22_4076097799

private theorem row24 : wheelRow ps24 x = 3660506971930 :=
  step (p := 89) (by decide) row23
    cut89_23_338316117324

theorem rough89 :
    ((Icc 1 30110134441897).filter (fun n => ∀ p ∈ Nat.primesLE 89, ¬ p ∣ n)).card = 3660506971930 :=
  (interpret ps24 89 30110134441897 covers89).trans row24

#print axioms rough89

end Endpoint2

end W844.BoundedMeissel.InitialRows
