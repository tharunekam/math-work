import FiniteSidonSources
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.RowSidonCertificate W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

def sizeBound (m : ℕ) : Prop :=
  m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard

def crop (source : List ℕ) (start count offset : ℕ) : List ℕ :=
  ((source.drop start).take count).map (· - offset)

private def marks6 : List ℕ := crop sourceM6 0 6 0

theorem size6 : sizeBound 6 :=
  interval_of_sidon marks6 20 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks6) 0 sourceM6_sidon (by decide +kernel))

private def marks7 : List ℕ := crop sourceQ7 0 7 0

theorem size7 : sizeBound 7 :=
  interval_of_sidon marks7 31 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks7) 0 sourceQ7_sidon (by decide +kernel))

private def marks8 : List ℕ := crop sourceQ8 0 8 0

theorem size8 : sizeBound 8 :=
  interval_of_sidon marks8 44 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks8) 0 sourceQ8_sidon (by decide +kernel))

private def marks9 : List ℕ := crop sourceQ9 0 9 0

theorem size9 : sizeBound 9 :=
  interval_of_sidon marks9 59 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks9) 0 sourceQ9_sidon (by decide +kernel))

private def marks10 : List ℕ := crop sourceQ11 0 10 0

theorem size10 : sizeBound 10 :=
  interval_of_sidon marks10 76 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks10) 0 sourceQ11_sidon (by decide +kernel))

private def marks11 : List ℕ := crop sourceQ11 0 11 0

theorem size11 : sizeBound 11 :=
  interval_of_sidon marks11 95 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks11) 0 sourceQ11_sidon (by decide +kernel))

private def marks12 : List ℕ := crop sourceQ13 0 12 0

theorem size12 : sizeBound 12 :=
  interval_of_sidon marks12 116 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks12) 0 sourceQ13_sidon (by decide +kernel))

private def marks13 : List ℕ := crop sourceQ13 0 13 0

theorem size13 : sizeBound 13 :=
  interval_of_sidon marks13 139 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks13) 0 sourceQ13_sidon (by decide +kernel))

private def marks14 : List ℕ := crop sourceQ17 1 14 10

theorem size14 : sizeBound 14 :=
  interval_of_sidon marks14 164 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks14) 10 sourceQ17_sidon (by decide +kernel))

private def marks15 : List ℕ := crop sourceQ17 0 15 0

theorem size15 : sizeBound 15 :=
  interval_of_sidon marks15 191 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks15) 0 sourceQ17_sidon (by decide +kernel))

private def marks16 : List ℕ := crop sourceQ17 0 16 0

theorem size16 : sizeBound 16 :=
  interval_of_sidon marks16 220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks16) 0 sourceQ17_sidon (by decide +kernel))

private def marks17 : List ℕ := crop sourceQ17 0 17 0

theorem size17 : sizeBound 17 :=
  interval_of_sidon marks17 251 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks17) 0 sourceQ17_sidon (by decide +kernel))

private def marks18 : List ℕ := crop sourceM20 2 18 49

theorem size18 : sizeBound 18 :=
  interval_of_sidon marks18 284 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks18) 49 sourceM20_sidon (by decide +kernel))

private def marks19 : List ℕ := crop sourceM20 1 19 14

theorem size19 : sizeBound 19 :=
  interval_of_sidon marks19 319 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks19) 14 sourceM20_sidon (by decide +kernel))

private def marks20 : List ℕ := crop sourceM20 0 20 0

theorem size20 : sizeBound 20 :=
  interval_of_sidon marks20 356 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks20) 0 sourceM20_sidon (by decide +kernel))

private def marks21 : List ℕ := crop sourceM21 0 21 0

theorem size21 : sizeBound 21 :=
  interval_of_sidon marks21 395 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks21) 0 sourceM21_sidon (by decide +kernel))

private def marks22 : List ℕ := crop sourceQ23 0 22 0

theorem size22 : sizeBound 22 :=
  interval_of_sidon marks22 436 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks22) 0 sourceQ23_sidon (by decide +kernel))

private def marks23 : List ℕ := crop sourceQ23 0 23 0

theorem size23 : sizeBound 23 :=
  interval_of_sidon marks23 479 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks23) 0 sourceQ23_sidon (by decide +kernel))

private def marks24 : List ℕ := crop sourceQ27 2 24 79

theorem size24 : sizeBound 24 :=
  interval_of_sidon marks24 524 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks24) 79 sourceQ27_sidon (by decide +kernel))

private def marks25 : List ℕ := crop sourceQ27 2 25 79

theorem size25 : sizeBound 25 :=
  interval_of_sidon marks25 571 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks25) 79 sourceQ27_sidon (by decide +kernel))

private def marks26 : List ℕ := crop sourceQ27 0 26 0

theorem size26 : sizeBound 26 :=
  interval_of_sidon marks26 620 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks26) 0 sourceQ27_sidon (by decide +kernel))

private def marks27 : List ℕ := crop sourceQ27 0 27 0

theorem size27 : sizeBound 27 :=
  interval_of_sidon marks27 671 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks27) 0 sourceQ27_sidon (by decide +kernel))

private def marks28 : List ℕ := crop sourceQ31 3 28 104

theorem size28 : sizeBound 28 :=
  interval_of_sidon marks28 724 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks28) 104 sourceQ31_sidon (by decide +kernel))

private def marks29 : List ℕ := crop sourceQ31 1 29 39

theorem size29 : sizeBound 29 :=
  interval_of_sidon marks29 779 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks29) 39 sourceQ31_sidon (by decide +kernel))

private def marks30 : List ℕ := crop sourceQ31 1 30 39

theorem size30 : sizeBound 30 :=
  interval_of_sidon marks30 836 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks30) 39 sourceQ31_sidon (by decide +kernel))

private def marks31 : List ℕ := crop sourceQ31 0 31 0

theorem size31 : sizeBound 31 :=
  interval_of_sidon marks31 895 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks31) 0 sourceQ31_sidon (by decide +kernel))

private def marks32 : List ℕ := crop sourceQ37 0 32 0

theorem size32 : sizeBound 32 :=
  interval_of_sidon marks32 956 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks32) 0 sourceQ37_sidon (by decide +kernel))

private def marks33 : List ℕ := crop sourceQ41 6 33 344

theorem size33 : sizeBound 33 :=
  interval_of_sidon marks33 1019 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks33) 344 sourceQ41_sidon (by decide +kernel))

private def marks34 : List ℕ := crop sourceQ37 1 34 4

theorem size34 : sizeBound 34 :=
  interval_of_sidon marks34 1084 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks34) 4 sourceQ37_sidon (by decide +kernel))

private def marks35 : List ℕ := crop sourceQ37 0 35 0

theorem size35 : sizeBound 35 :=
  interval_of_sidon marks35 1151 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks35) 0 sourceQ37_sidon (by decide +kernel))

private def marks36 : List ℕ := crop sourceQ37 0 36 0

theorem size36 : sizeBound 36 :=
  interval_of_sidon marks36 1220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks36) 0 sourceQ37_sidon (by decide +kernel))

private def marks37 : List ℕ := crop sourceQ37 0 37 0

theorem size37 : sizeBound 37 :=
  interval_of_sidon marks37 1291 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks37) 0 sourceQ37_sidon (by decide +kernel))

private def marks38 : List ℕ := crop sourceQ41 1 38 36

theorem size38 : sizeBound 38 :=
  interval_of_sidon marks38 1364 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks38) 36 sourceQ41_sidon (by decide +kernel))

private def marks39 : List ℕ := crop sourceQ41 0 39 0

theorem size39 : sizeBound 39 :=
  interval_of_sidon marks39 1439 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks39) 0 sourceQ41_sidon (by decide +kernel))

private def marks40 : List ℕ := crop sourceQ41 0 40 0

theorem size40 : sizeBound 40 :=
  interval_of_sidon marks40 1516 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks40) 0 sourceQ41_sidon (by decide +kernel))

private def marks41 : List ℕ := crop sourceQ41 0 41 0

theorem size41 : sizeBound 41 :=
  interval_of_sidon marks41 1595 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks41) 0 sourceQ41_sidon (by decide +kernel))

private def marks42 : List ℕ := crop sourceQ49 1 42 27

theorem size42 : sizeBound 42 :=
  interval_of_sidon marks42 1676 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks42) 27 sourceQ49_sidon (by decide +kernel))

private def marks43 : List ℕ := crop sourceQ49 0 43 0

theorem size43 : sizeBound 43 :=
  interval_of_sidon marks43 1759 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks43) 0 sourceQ49_sidon (by decide +kernel))

private def marks44 : List ℕ := crop sourceQ49 0 44 0

theorem size44 : sizeBound 44 :=
  interval_of_sidon marks44 1844 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks44) 0 sourceQ49_sidon (by decide +kernel))

private def marks45 : List ℕ := crop sourceQ49 0 45 0

theorem size45 : sizeBound 45 :=
  interval_of_sidon marks45 1931 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks45) 0 sourceQ49_sidon (by decide +kernel))

private def marks46 : List ℕ := crop sourceQ49 0 46 0

theorem size46 : sizeBound 46 :=
  interval_of_sidon marks46 2020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks46) 0 sourceQ49_sidon (by decide +kernel))

private def marks47 : List ℕ := crop sourceQ49 0 47 0

theorem size47 : sizeBound 47 :=
  interval_of_sidon marks47 2111 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks47) 0 sourceQ49_sidon (by decide +kernel))

private def marks48 : List ℕ := crop sourceQ49 0 48 0

theorem size48 : sizeBound 48 :=
  interval_of_sidon marks48 2204 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks48) 0 sourceQ49_sidon (by decide +kernel))

private def marks49 : List ℕ := crop sourceQ49 0 49 0

theorem size49 : sizeBound 49 :=
  interval_of_sidon marks49 2299 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks49) 0 sourceQ49_sidon (by decide +kernel))

private def marks50 : List ℕ := crop sourceQ53 0 50 0

theorem size50 : sizeBound 50 :=
  interval_of_sidon marks50 2396 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks50) 0 sourceQ53_sidon (by decide +kernel))

private def marks51 : List ℕ := crop sourceQ53 0 51 0

theorem size51 : sizeBound 51 :=
  interval_of_sidon marks51 2495 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks51) 0 sourceQ53_sidon (by decide +kernel))

private def marks52 : List ℕ := crop sourceQ53 1 52 8

theorem size52 : sizeBound 52 :=
  interval_of_sidon marks52 2596 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks52) 8 sourceQ53_sidon (by decide +kernel))

private def marks53 : List ℕ := crop sourceQ53 0 53 0

theorem size53 : sizeBound 53 :=
  interval_of_sidon marks53 2699 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks53) 0 sourceQ53_sidon (by decide +kernel))

private def marks54 : List ℕ := crop sourceQ59 5 54 304

theorem size54 : sizeBound 54 :=
  interval_of_sidon marks54 2804 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks54) 304 sourceQ59_sidon (by decide +kernel))

private def marks55 : List ℕ := crop sourceQ59 0 55 0

theorem size55 : sizeBound 55 :=
  interval_of_sidon marks55 2911 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks55) 0 sourceQ59_sidon (by decide +kernel))

private def marks56 : List ℕ := crop sourceQ59 3 56 186

theorem size56 : sizeBound 56 :=
  interval_of_sidon marks56 3020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks56) 186 sourceQ59_sidon (by decide +kernel))

private def marks57 : List ℕ := crop sourceQ59 2 57 140

theorem size57 : sizeBound 57 :=
  interval_of_sidon marks57 3131 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks57) 140 sourceQ59_sidon (by decide +kernel))

private def marks58 : List ℕ := crop sourceQ59 1 58 32

theorem size58 : sizeBound 58 :=
  interval_of_sidon marks58 3244 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks58) 32 sourceQ59_sidon (by decide +kernel))

private def marks59 : List ℕ := crop sourceQ59 0 59 0

theorem size59 : sizeBound 59 :=
  interval_of_sidon marks59 3359 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks59) 0 sourceQ59_sidon (by decide +kernel))

private def marks60 : List ℕ := crop sourceQ67 0 60 0

theorem size60 : sizeBound 60 :=
  interval_of_sidon marks60 3476 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks60) 0 sourceQ67_sidon (by decide +kernel))

private def marks61 : List ℕ := crop sourceQ67 0 61 0

theorem size61 : sizeBound 61 :=
  interval_of_sidon marks61 3595 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks61) 0 sourceQ67_sidon (by decide +kernel))

private def marks62 : List ℕ := crop sourceQ67 0 62 0

theorem size62 : sizeBound 62 :=
  interval_of_sidon marks62 3716 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks62) 0 sourceQ67_sidon (by decide +kernel))

private def marks63 : List ℕ := crop sourceQ67 0 63 0

theorem size63 : sizeBound 63 :=
  interval_of_sidon marks63 3839 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks63) 0 sourceQ67_sidon (by decide +kernel))

private def marks64 : List ℕ := crop sourceQ67 0 64 0

theorem size64 : sizeBound 64 :=
  interval_of_sidon marks64 3964 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks64) 0 sourceQ67_sidon (by decide +kernel))

private def marks65 : List ℕ := crop sourceQ67 0 65 0

theorem size65 : sizeBound 65 :=
  interval_of_sidon marks65 4091 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks65) 0 sourceQ67_sidon (by decide +kernel))

private def marks66 : List ℕ := crop sourceQ67 0 66 0

theorem size66 : sizeBound 66 :=
  interval_of_sidon marks66 4220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks66) 0 sourceQ67_sidon (by decide +kernel))

private def marks67 : List ℕ := crop sourceQ67 0 67 0

theorem size67 : sizeBound 67 :=
  interval_of_sidon marks67 4351 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks67) 0 sourceQ67_sidon (by decide +kernel))

private def marks68 : List ℕ := crop sourceQ73 0 68 0

theorem size68 : sizeBound 68 :=
  interval_of_sidon marks68 4484 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks68) 0 sourceQ73_sidon (by decide +kernel))

private def marks69 : List ℕ := crop sourceQ73 0 69 0

theorem size69 : sizeBound 69 :=
  interval_of_sidon marks69 4619 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks69) 0 sourceQ73_sidon (by decide +kernel))

private def marks70 : List ℕ := crop sourceQ73 2 70 116

theorem size70 : sizeBound 70 :=
  interval_of_sidon marks70 4756 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks70) 116 sourceQ73_sidon (by decide +kernel))

private def marks71 : List ℕ := crop sourceQ73 0 71 0

theorem size71 : sizeBound 71 :=
  interval_of_sidon marks71 4895 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks71) 0 sourceQ73_sidon (by decide +kernel))

private def marks72 : List ℕ := crop sourceQ73 0 72 0

theorem size72 : sizeBound 72 :=
  interval_of_sidon marks72 5036 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks72) 0 sourceQ73_sidon (by decide +kernel))

private def marks73 : List ℕ := crop sourceQ73 0 73 0

theorem size73 : sizeBound 73 :=
  interval_of_sidon marks73 5179 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks73) 0 sourceQ73_sidon (by decide +kernel))

private def marks74 : List ℕ := crop sourceQ83 9 74 1009

theorem size74 : sizeBound 74 :=
  interval_of_sidon marks74 5324 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks74) 1009 sourceQ83_sidon (by decide +kernel))

private def marks75 : List ℕ := crop sourceQ83 8 75 926

theorem size75 : sizeBound 75 :=
  interval_of_sidon marks75 5471 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks75) 926 sourceQ83_sidon (by decide +kernel))

private def marks76 : List ℕ := crop sourceQ83 7 76 696

theorem size76 : sizeBound 76 :=
  interval_of_sidon marks76 5620 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks76) 696 sourceQ83_sidon (by decide +kernel))

private def marks77 : List ℕ := crop sourceQ83 6 77 669

theorem size77 : sizeBound 77 :=
  interval_of_sidon marks77 5771 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks77) 669 sourceQ83_sidon (by decide +kernel))

private def marks78 : List ℕ := crop sourceQ83 5 78 653

theorem size78 : sizeBound 78 :=
  interval_of_sidon marks78 5924 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks78) 653 sourceQ83_sidon (by decide +kernel))

private def marks79 : List ℕ := crop sourceQ83 4 79 601

theorem size79 : sizeBound 79 :=
  interval_of_sidon marks79 6079 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks79) 601 sourceQ83_sidon (by decide +kernel))

private def marks80 : List ℕ := crop sourceQ83 3 80 364

theorem size80 : sizeBound 80 :=
  interval_of_sidon marks80 6236 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks80) 364 sourceQ83_sidon (by decide +kernel))

private def marks81 : List ℕ := crop sourceQ83 2 81 184

theorem size81 : sizeBound 81 :=
  interval_of_sidon marks81 6395 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks81) 184 sourceQ83_sidon (by decide +kernel))

private def marks82 : List ℕ := crop sourceQ83 1 82 64

theorem size82 : sizeBound 82 :=
  interval_of_sidon marks82 6556 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks82) 64 sourceQ83_sidon (by decide +kernel))

private def marks83 : List ℕ := crop sourceQ83 0 83 0

theorem size83 : sizeBound 83 :=
  interval_of_sidon marks83 6719 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks83) 0 sourceQ83_sidon (by decide +kernel))

private def marks84 : List ℕ := crop sourceM84 0 84 0

theorem size84 : sizeBound 84 :=
  interval_of_sidon marks84 6884 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks84) 0 sourceM84_sidon (by decide +kernel))

private def marks85 : List ℕ := crop sourceM85 0 85 0

theorem size85 : sizeBound 85 :=
  interval_of_sidon marks85 7051 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks85) 0 sourceM85_sidon (by decide +kernel))

private def marks86 : List ℕ := crop sourceQ89 0 86 0

theorem size86 : sizeBound 86 :=
  interval_of_sidon marks86 7220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks86) 0 sourceQ89_sidon (by decide +kernel))

private def marks87 : List ℕ := crop sourceQ89 0 87 0

theorem size87 : sizeBound 87 :=
  interval_of_sidon marks87 7391 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks87) 0 sourceQ89_sidon (by decide +kernel))

private def marks88 : List ℕ := crop sourceQ89 1 88 26

theorem size88 : sizeBound 88 :=
  interval_of_sidon marks88 7564 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks88) 26 sourceQ89_sidon (by decide +kernel))

private def marks89 : List ℕ := crop sourceQ89 0 89 0

theorem size89 : sizeBound 89 :=
  interval_of_sidon marks89 7739 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks89) 0 sourceQ89_sidon (by decide +kernel))

private def marks90 : List ℕ := crop sourceQ97 5 90 659

theorem size90 : sizeBound 90 :=
  interval_of_sidon marks90 7916 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks90) 659 sourceQ97_sidon (by decide +kernel))

private def marks91 : List ℕ := crop sourceQ97 5 91 659

theorem size91 : sizeBound 91 :=
  interval_of_sidon marks91 8095 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks91) 659 sourceQ97_sidon (by decide +kernel))

private def marks92 : List ℕ := crop sourceQ97 5 92 659

theorem size92 : sizeBound 92 :=
  interval_of_sidon marks92 8276 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks92) 659 sourceQ97_sidon (by decide +kernel))

private def marks93 : List ℕ := crop sourceQ97 3 93 307

theorem size93 : sizeBound 93 :=
  interval_of_sidon marks93 8459 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks93) 307 sourceQ97_sidon (by decide +kernel))

private def marks94 : List ℕ := crop sourceQ97 0 94 0

theorem size94 : sizeBound 94 :=
  interval_of_sidon marks94 8644 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks94) 0 sourceQ97_sidon (by decide +kernel))

private def marks95 : List ℕ := crop sourceQ97 0 95 0

theorem size95 : sizeBound 95 :=
  interval_of_sidon marks95 8831 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks95) 0 sourceQ97_sidon (by decide +kernel))

private def marks96 : List ℕ := crop sourceQ97 0 96 0

theorem size96 : sizeBound 96 :=
  interval_of_sidon marks96 9020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks96) 0 sourceQ97_sidon (by decide +kernel))

private def marks97 : List ℕ := crop sourceQ97 0 97 0

theorem size97 : sizeBound 97 :=
  interval_of_sidon marks97 9211 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks97) 0 sourceQ97_sidon (by decide +kernel))

private def marks98 : List ℕ := crop sourceQ103 4 98 657

theorem size98 : sizeBound 98 :=
  interval_of_sidon marks98 9404 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks98) 657 sourceQ103_sidon (by decide +kernel))

private def marks99 : List ℕ := crop sourceQ103 4 99 657

theorem size99 : sizeBound 99 :=
  interval_of_sidon marks99 9599 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks99) 657 sourceQ103_sidon (by decide +kernel))

private def marks100 : List ℕ := crop sourceQ103 3 100 381

theorem size100 : sizeBound 100 :=
  interval_of_sidon marks100 9796 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks100) 381 sourceQ103_sidon (by decide +kernel))

private def marks101 : List ℕ := crop sourceQ103 2 101 308

theorem size101 : sizeBound 101 :=
  interval_of_sidon marks101 9995 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks101) 308 sourceQ103_sidon (by decide +kernel))

private def marks102 : List ℕ := crop sourceQ103 1 102 71

theorem size102 : sizeBound 102 :=
  interval_of_sidon marks102 10196 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks102) 71 sourceQ103_sidon (by decide +kernel))

private def marks103 : List ℕ := crop sourceQ103 0 103 0

theorem size103 : sizeBound 103 :=
  interval_of_sidon marks103 10399 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks103) 0 sourceQ103_sidon (by decide +kernel))

private def marks104 : List ℕ := crop sourceQ113 1 104 121

theorem size104 : sizeBound 104 :=
  interval_of_sidon marks104 10604 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks104) 121 sourceQ113_sidon (by decide +kernel))

private def marks105 : List ℕ := crop sourceQ113 1 105 121

theorem size105 : sizeBound 105 :=
  interval_of_sidon marks105 10811 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks105) 121 sourceQ113_sidon (by decide +kernel))

private def marks106 : List ℕ := crop sourceQ113 0 106 0

theorem size106 : sizeBound 106 :=
  interval_of_sidon marks106 11020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks106) 0 sourceQ113_sidon (by decide +kernel))

private def marks107 : List ℕ := crop sourceQ113 1 107 121

theorem size107 : sizeBound 107 :=
  interval_of_sidon marks107 11231 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks107) 121 sourceQ113_sidon (by decide +kernel))

private def marks108 : List ℕ := crop sourceQ113 1 108 121

theorem size108 : sizeBound 108 :=
  interval_of_sidon marks108 11444 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks108) 121 sourceQ113_sidon (by decide +kernel))

private def marks109 : List ℕ := crop sourceQ113 0 109 0

theorem size109 : sizeBound 109 :=
  interval_of_sidon marks109 11659 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks109) 0 sourceQ113_sidon (by decide +kernel))

private def marks110 : List ℕ := crop sourceQ113 0 110 0

theorem size110 : sizeBound 110 :=
  interval_of_sidon marks110 11876 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks110) 0 sourceQ113_sidon (by decide +kernel))

private def marks111 : List ℕ := crop sourceQ113 1 111 121

theorem size111 : sizeBound 111 :=
  interval_of_sidon marks111 12095 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks111) 121 sourceQ113_sidon (by decide +kernel))

private def marks112 : List ℕ := crop sourceQ113 1 112 121

theorem size112 : sizeBound 112 :=
  interval_of_sidon marks112 12316 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks112) 121 sourceQ113_sidon (by decide +kernel))

private def marks113 : List ℕ := crop sourceQ113 0 113 0

theorem size113 : sizeBound 113 :=
  interval_of_sidon marks113 12539 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks113) 0 sourceQ113_sidon (by decide +kernel))

private def marks114 : List ℕ := crop sourceM115 0 114 0

theorem size114 : sizeBound 114 :=
  interval_of_sidon marks114 12764 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks114) 0 sourceM115_sidon (by decide +kernel))

private def marks115 : List ℕ := crop sourceM115 0 115 0

theorem size115 : sizeBound 115 :=
  interval_of_sidon marks115 12991 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks115) 0 sourceM115_sidon (by decide +kernel))

private def marks116 : List ℕ := crop sourceQ121 0 116 0

theorem size116 : sizeBound 116 :=
  interval_of_sidon marks116 13220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks116) 0 sourceQ121_sidon (by decide +kernel))

private def marks117 : List ℕ := crop sourceQ128 4 117 457

theorem size117 : sizeBound 117 :=
  interval_of_sidon marks117 13451 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks117) 457 sourceQ128_sidon (by decide +kernel))

private def marks118 : List ℕ := crop sourceQ121 0 118 0

theorem size118 : sizeBound 118 :=
  interval_of_sidon marks118 13684 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks118) 0 sourceQ121_sidon (by decide +kernel))

private def marks119 : List ℕ := crop sourceQ121 1 119 11

theorem size119 : sizeBound 119 :=
  interval_of_sidon marks119 13919 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks119) 11 sourceQ121_sidon (by decide +kernel))

private def marks120 : List ℕ := crop sourceQ121 0 120 0

theorem size120 : sizeBound 120 :=
  interval_of_sidon marks120 14156 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks120) 0 sourceQ121_sidon (by decide +kernel))

private def marks121 : List ℕ := crop sourceQ121 0 121 0

theorem size121 : sizeBound 121 :=
  interval_of_sidon marks121 14395 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks121) 0 sourceQ121_sidon (by decide +kernel))

private def marks122 : List ℕ := crop sourceQ128 0 122 0

theorem size122 : sizeBound 122 :=
  interval_of_sidon marks122 14636 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks122) 0 sourceQ128_sidon (by decide +kernel))

private def marks123 : List ℕ := crop sourceQ128 0 123 0

theorem size123 : sizeBound 123 :=
  interval_of_sidon marks123 14879 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks123) 0 sourceQ128_sidon (by decide +kernel))

private def marks124 : List ℕ := crop sourceQ128 3 124 393

theorem size124 : sizeBound 124 :=
  interval_of_sidon marks124 15124 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks124) 393 sourceQ128_sidon (by decide +kernel))

private def marks125 : List ℕ := crop sourceQ128 0 125 0

theorem size125 : sizeBound 125 :=
  interval_of_sidon marks125 15371 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks125) 0 sourceQ128_sidon (by decide +kernel))

private def marks126 : List ℕ := crop sourceQ128 0 126 0

theorem size126 : sizeBound 126 :=
  interval_of_sidon marks126 15620 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks126) 0 sourceQ128_sidon (by decide +kernel))

private def marks127 : List ℕ := crop sourceQ128 0 127 0

theorem size127 : sizeBound 127 :=
  interval_of_sidon marks127 15871 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks127) 0 sourceQ128_sidon (by decide +kernel))

private def marks128 : List ℕ := crop sourceQ128 0 128 0

theorem size128 : sizeBound 128 :=
  interval_of_sidon marks128 16124 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks128) 0 sourceQ128_sidon (by decide +kernel))

private def marks129 : List ℕ := crop sourceQ131 2 129 335

theorem size129 : sizeBound 129 :=
  interval_of_sidon marks129 16379 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks129) 335 sourceQ131_sidon (by decide +kernel))

private def marks130 : List ℕ := crop sourceQ131 0 130 0

theorem size130 : sizeBound 130 :=
  interval_of_sidon marks130 16636 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks130) 0 sourceQ131_sidon (by decide +kernel))

private def marks131 : List ℕ := crop sourceQ131 0 131 0

theorem size131 : sizeBound 131 :=
  interval_of_sidon marks131 16895 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks131) 0 sourceQ131_sidon (by decide +kernel))

private def marks132 : List ℕ := crop sourceQ139 0 132 0

theorem size132 : sizeBound 132 :=
  interval_of_sidon marks132 17156 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks132) 0 sourceQ139_sidon (by decide +kernel))

private def marks133 : List ℕ := crop sourceQ139 0 133 0

theorem size133 : sizeBound 133 :=
  interval_of_sidon marks133 17419 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks133) 0 sourceQ139_sidon (by decide +kernel))

private def marks134 : List ℕ := crop sourceQ139 1 134 85

theorem size134 : sizeBound 134 :=
  interval_of_sidon marks134 17684 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks134) 85 sourceQ139_sidon (by decide +kernel))

private def marks135 : List ℕ := crop sourceQ139 0 135 0

theorem size135 : sizeBound 135 :=
  interval_of_sidon marks135 17951 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks135) 0 sourceQ139_sidon (by decide +kernel))

private def marks136 : List ℕ := crop sourceQ139 0 136 0

theorem size136 : sizeBound 136 :=
  interval_of_sidon marks136 18220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks136) 0 sourceQ139_sidon (by decide +kernel))

private def marks137 : List ℕ := crop sourceQ139 0 137 0

theorem size137 : sizeBound 137 :=
  interval_of_sidon marks137 18491 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks137) 0 sourceQ139_sidon (by decide +kernel))

private def marks138 : List ℕ := crop sourceQ139 1 138 85

theorem size138 : sizeBound 138 :=
  interval_of_sidon marks138 18764 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks138) 85 sourceQ139_sidon (by decide +kernel))

private def marks139 : List ℕ := crop sourceQ139 0 139 0

theorem size139 : sizeBound 139 :=
  interval_of_sidon marks139 19039 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks139) 0 sourceQ139_sidon (by decide +kernel))

private def marks140 : List ℕ := crop sourceM141 1 140 87

theorem size140 : sizeBound 140 :=
  interval_of_sidon marks140 19316 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks140) 87 sourceM141_sidon (by decide +kernel))

private def marks141 : List ℕ := crop sourceM141 0 141 0

theorem size141 : sizeBound 141 :=
  interval_of_sidon marks141 19595 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks141) 0 sourceM141_sidon (by decide +kernel))

private def marks142 : List ℕ := crop sourceQ151 0 142 0

theorem size142 : sizeBound 142 :=
  interval_of_sidon marks142 19876 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks142) 0 sourceQ151_sidon (by decide +kernel))

private def marks143 : List ℕ := crop sourceQ151 0 143 0

theorem size143 : sizeBound 143 :=
  interval_of_sidon marks143 20159 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks143) 0 sourceQ151_sidon (by decide +kernel))

private def marks144 : List ℕ := crop sourceQ151 0 144 0

theorem size144 : sizeBound 144 :=
  interval_of_sidon marks144 20444 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks144) 0 sourceQ151_sidon (by decide +kernel))

private def marks145 : List ℕ := crop sourceQ151 0 145 0

theorem size145 : sizeBound 145 :=
  interval_of_sidon marks145 20731 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks145) 0 sourceQ151_sidon (by decide +kernel))

private def marks146 : List ℕ := crop sourceQ151 0 146 0

theorem size146 : sizeBound 146 :=
  interval_of_sidon marks146 21020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks146) 0 sourceQ151_sidon (by decide +kernel))

private def marks147 : List ℕ := crop sourceQ151 4 147 617

theorem size147 : sizeBound 147 :=
  interval_of_sidon marks147 21311 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks147) 617 sourceQ151_sidon (by decide +kernel))

private def marks148 : List ℕ := crop sourceQ151 0 148 0

theorem size148 : sizeBound 148 :=
  interval_of_sidon marks148 21604 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks148) 0 sourceQ151_sidon (by decide +kernel))

private def marks149 : List ℕ := crop sourceQ151 2 149 231

theorem size149 : sizeBound 149 :=
  interval_of_sidon marks149 21899 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks149) 231 sourceQ151_sidon (by decide +kernel))

private def marks150 : List ℕ := crop sourceQ151 1 150 57

theorem size150 : sizeBound 150 :=
  interval_of_sidon marks150 22196 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks150) 57 sourceQ151_sidon (by decide +kernel))

private def marks151 : List ℕ := crop sourceQ151 0 151 0

theorem size151 : sizeBound 151 :=
  interval_of_sidon marks151 22495 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks151) 0 sourceQ151_sidon (by decide +kernel))

private def marks152 : List ℕ := crop sourceQ157 5 152 1492

theorem size152 : sizeBound 152 :=
  interval_of_sidon marks152 22796 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks152) 1492 sourceQ157_sidon (by decide +kernel))

private def marks153 : List ℕ := crop sourceQ157 4 153 1288

theorem size153 : sizeBound 153 :=
  interval_of_sidon marks153 23099 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks153) 1288 sourceQ157_sidon (by decide +kernel))

private def marks154 : List ℕ := crop sourceQ157 3 154 845

theorem size154 : sizeBound 154 :=
  interval_of_sidon marks154 23404 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks154) 845 sourceQ157_sidon (by decide +kernel))

private def marks155 : List ℕ := crop sourceQ157 2 155 670

theorem size155 : sizeBound 155 :=
  interval_of_sidon marks155 23711 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks155) 670 sourceQ157_sidon (by decide +kernel))

private def marks156 : List ℕ := crop sourceQ157 1 156 380

theorem size156 : sizeBound 156 :=
  interval_of_sidon marks156 24020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks156) 380 sourceQ157_sidon (by decide +kernel))

private def marks157 : List ℕ := crop sourceQ157 0 157 0

theorem size157 : sizeBound 157 :=
  interval_of_sidon marks157 24331 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks157) 0 sourceQ157_sidon (by decide +kernel))

private def marks158 : List ℕ := crop sourceQ169 11 158 2184

theorem size158 : sizeBound 158 :=
  interval_of_sidon marks158 24644 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks158) 2184 sourceQ169_sidon (by decide +kernel))

private def marks159 : List ℕ := crop sourceQ169 10 159 1993

theorem size159 : sizeBound 159 :=
  interval_of_sidon marks159 24959 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks159) 1993 sourceQ169_sidon (by decide +kernel))

private def marks160 : List ℕ := crop sourceQ169 9 160 1855

theorem size160 : sizeBound 160 :=
  interval_of_sidon marks160 25276 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks160) 1855 sourceQ169_sidon (by decide +kernel))

private def marks161 : List ℕ := crop sourceQ169 8 161 1665

theorem size161 : sizeBound 161 :=
  interval_of_sidon marks161 25595 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks161) 1665 sourceQ169_sidon (by decide +kernel))

private def marks162 : List ℕ := crop sourceQ169 7 162 1519

theorem size162 : sizeBound 162 :=
  interval_of_sidon marks162 25916 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks162) 1519 sourceQ169_sidon (by decide +kernel))

private def marks163 : List ℕ := crop sourceQ169 6 163 1379

theorem size163 : sizeBound 163 :=
  interval_of_sidon marks163 26239 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks163) 1379 sourceQ169_sidon (by decide +kernel))

private def marks164 : List ℕ := crop sourceQ169 4 164 767

theorem size164 : sizeBound 164 :=
  interval_of_sidon marks164 26564 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks164) 767 sourceQ169_sidon (by decide +kernel))

private def marks165 : List ℕ := crop sourceQ169 4 165 767

theorem size165 : sizeBound 165 :=
  interval_of_sidon marks165 26891 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks165) 767 sourceQ169_sidon (by decide +kernel))

private def marks166 : List ℕ := crop sourceQ169 3 166 542

theorem size166 : sizeBound 166 :=
  interval_of_sidon marks166 27220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks166) 542 sourceQ169_sidon (by decide +kernel))

private def marks167 : List ℕ := crop sourceQ169 2 167 425

theorem size167 : sizeBound 167 :=
  interval_of_sidon marks167 27551 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks167) 425 sourceQ169_sidon (by decide +kernel))

private def marks168 : List ℕ := crop sourceQ169 0 168 0

theorem size168 : sizeBound 168 :=
  interval_of_sidon marks168 27884 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks168) 0 sourceQ169_sidon (by decide +kernel))

private def marks169 : List ℕ := crop sourceQ169 0 169 0

theorem size169 : sizeBound 169 :=
  interval_of_sidon marks169 28219 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks169) 0 sourceQ169_sidon (by decide +kernel))

private def marks170 : List ℕ := crop sourceQ173 0 170 0

theorem size170 : sizeBound 170 :=
  interval_of_sidon marks170 28556 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks170) 0 sourceQ173_sidon (by decide +kernel))

private def marks171 : List ℕ := crop sourceQ173 0 171 0

theorem size171 : sizeBound 171 :=
  interval_of_sidon marks171 28895 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks171) 0 sourceQ173_sidon (by decide +kernel))

private def marks172 : List ℕ := crop sourceQ173 0 172 0

theorem size172 : sizeBound 172 :=
  interval_of_sidon marks172 29236 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks172) 0 sourceQ173_sidon (by decide +kernel))

private def marks173 : List ℕ := crop sourceQ173 0 173 0

theorem size173 : sizeBound 173 :=
  interval_of_sidon marks173 29579 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks173) 0 sourceQ173_sidon (by decide +kernel))

private def marks174 : List ℕ := crop sourceQ181 6 174 1923

theorem size174 : sizeBound 174 :=
  interval_of_sidon marks174 29924 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks174) 1923 sourceQ181_sidon (by decide +kernel))

private def marks175 : List ℕ := crop sourceQ181 6 175 1923

theorem size175 : sizeBound 175 :=
  interval_of_sidon marks175 30271 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks175) 1923 sourceQ181_sidon (by decide +kernel))

private def marks176 : List ℕ := crop sourceQ181 4 176 1004

theorem size176 : sizeBound 176 :=
  interval_of_sidon marks176 30620 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks176) 1004 sourceQ181_sidon (by decide +kernel))

private def marks177 : List ℕ := crop sourceQ181 4 177 1004

theorem size177 : sizeBound 177 :=
  interval_of_sidon marks177 30971 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks177) 1004 sourceQ181_sidon (by decide +kernel))

private def marks178 : List ℕ := crop sourceQ181 2 178 632

theorem size178 : sizeBound 178 :=
  interval_of_sidon marks178 31324 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks178) 632 sourceQ181_sidon (by decide +kernel))

private def marks179 : List ℕ := crop sourceQ181 2 179 632

theorem size179 : sizeBound 179 :=
  interval_of_sidon marks179 31679 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks179) 632 sourceQ181_sidon (by decide +kernel))

private def marks180 : List ℕ := crop sourceQ181 0 180 0

theorem size180 : sizeBound 180 :=
  interval_of_sidon marks180 32036 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks180) 0 sourceQ181_sidon (by decide +kernel))

private def marks181 : List ℕ := crop sourceQ181 0 181 0

theorem size181 : sizeBound 181 :=
  interval_of_sidon marks181 32395 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks181) 0 sourceQ181_sidon (by decide +kernel))

private def marks182 : List ℕ := crop sourceQ191 4 182 925

theorem size182 : sizeBound 182 :=
  interval_of_sidon marks182 32756 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks182) 925 sourceQ191_sidon (by decide +kernel))

private def marks183 : List ℕ := crop sourceQ191 3 183 854

theorem size183 : sizeBound 183 :=
  interval_of_sidon marks183 33119 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks183) 854 sourceQ191_sidon (by decide +kernel))

private def marks184 : List ℕ := crop sourceQ191 3 184 854

theorem size184 : sizeBound 184 :=
  interval_of_sidon marks184 33484 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks184) 854 sourceQ191_sidon (by decide +kernel))

private def marks185 : List ℕ := crop sourceQ191 1 185 171

theorem size185 : sizeBound 185 :=
  interval_of_sidon marks185 33851 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks185) 171 sourceQ191_sidon (by decide +kernel))

private def marks186 : List ℕ := crop sourceQ191 0 186 0

theorem size186 : sizeBound 186 :=
  interval_of_sidon marks186 34220 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks186) 0 sourceQ191_sidon (by decide +kernel))

private def marks187 : List ℕ := crop sourceQ191 0 187 0

theorem size187 : sizeBound 187 :=
  interval_of_sidon marks187 34591 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks187) 0 sourceQ191_sidon (by decide +kernel))

private def marks188 : List ℕ := crop sourceQ191 0 188 0

theorem size188 : sizeBound 188 :=
  interval_of_sidon marks188 34964 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks188) 0 sourceQ191_sidon (by decide +kernel))

private def marks189 : List ℕ := crop sourceQ191 1 189 171

theorem size189 : sizeBound 189 :=
  interval_of_sidon marks189 35339 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks189) 171 sourceQ191_sidon (by decide +kernel))

private def marks190 : List ℕ := crop sourceQ191 0 190 0

theorem size190 : sizeBound 190 :=
  interval_of_sidon marks190 35716 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks190) 0 sourceQ191_sidon (by decide +kernel))

private def marks191 : List ℕ := crop sourceQ191 0 191 0

theorem size191 : sizeBound 191 :=
  interval_of_sidon marks191 36095 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks191) 0 sourceQ191_sidon (by decide +kernel))

private def marks192 : List ℕ := crop sourceQ199 0 192 0

theorem size192 : sizeBound 192 :=
  interval_of_sidon marks192 36476 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks192) 0 sourceQ199_sidon (by decide +kernel))

private def marks193 : List ℕ := crop sourceQ199 0 193 0

theorem size193 : sizeBound 193 :=
  interval_of_sidon marks193 36859 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks193) 0 sourceQ199_sidon (by decide +kernel))

private def marks194 : List ℕ := crop sourceQ199 0 194 0

theorem size194 : sizeBound 194 :=
  interval_of_sidon marks194 37244 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks194) 0 sourceQ199_sidon (by decide +kernel))

private def marks195 : List ℕ := crop sourceQ199 0 195 0

theorem size195 : sizeBound 195 :=
  interval_of_sidon marks195 37631 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks195) 0 sourceQ199_sidon (by decide +kernel))

private def marks196 : List ℕ := crop sourceQ199 3 196 177

theorem size196 : sizeBound 196 :=
  interval_of_sidon marks196 38020 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks196) 177 sourceQ199_sidon (by decide +kernel))

private def marks197 : List ℕ := crop sourceQ199 2 197 133

theorem size197 : sizeBound 197 :=
  interval_of_sidon marks197 38411 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks197) 133 sourceQ199_sidon (by decide +kernel))

private def marks198 : List ℕ := crop sourceQ199 1 198 39

theorem size198 : sizeBound 198 :=
  interval_of_sidon marks198 38804 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks198) 39 sourceQ199_sidon (by decide +kernel))

private def marks199 : List ℕ := crop sourceQ199 0 199 0

theorem size199 : sizeBound 199 :=
  interval_of_sidon marks199 39199 (by decide +kernel) (by decide +kernel)
    (sidon_of_translated_sublist (xs := marks199) 0 sourceQ199_sidon (by decide +kernel))

private theorem block6_21 (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 21) : sizeBound m := by
  interval_cases m
  · exact size6
  · exact size7
  · exact size8
  · exact size9
  · exact size10
  · exact size11
  · exact size12
  · exact size13
  · exact size14
  · exact size15
  · exact size16
  · exact size17
  · exact size18
  · exact size19
  · exact size20
  · exact size21

private theorem block22_37 (m : ℕ) (hl : 22 ≤ m) (hh : m ≤ 37) : sizeBound m := by
  interval_cases m
  · exact size22
  · exact size23
  · exact size24
  · exact size25
  · exact size26
  · exact size27
  · exact size28
  · exact size29
  · exact size30
  · exact size31
  · exact size32
  · exact size33
  · exact size34
  · exact size35
  · exact size36
  · exact size37

private theorem block38_53 (m : ℕ) (hl : 38 ≤ m) (hh : m ≤ 53) : sizeBound m := by
  interval_cases m
  · exact size38
  · exact size39
  · exact size40
  · exact size41
  · exact size42
  · exact size43
  · exact size44
  · exact size45
  · exact size46
  · exact size47
  · exact size48
  · exact size49
  · exact size50
  · exact size51
  · exact size52
  · exact size53

private theorem block54_69 (m : ℕ) (hl : 54 ≤ m) (hh : m ≤ 69) : sizeBound m := by
  interval_cases m
  · exact size54
  · exact size55
  · exact size56
  · exact size57
  · exact size58
  · exact size59
  · exact size60
  · exact size61
  · exact size62
  · exact size63
  · exact size64
  · exact size65
  · exact size66
  · exact size67
  · exact size68
  · exact size69

private theorem block70_85 (m : ℕ) (hl : 70 ≤ m) (hh : m ≤ 85) : sizeBound m := by
  interval_cases m
  · exact size70
  · exact size71
  · exact size72
  · exact size73
  · exact size74
  · exact size75
  · exact size76
  · exact size77
  · exact size78
  · exact size79
  · exact size80
  · exact size81
  · exact size82
  · exact size83
  · exact size84
  · exact size85

private theorem block86_101 (m : ℕ) (hl : 86 ≤ m) (hh : m ≤ 101) : sizeBound m := by
  interval_cases m
  · exact size86
  · exact size87
  · exact size88
  · exact size89
  · exact size90
  · exact size91
  · exact size92
  · exact size93
  · exact size94
  · exact size95
  · exact size96
  · exact size97
  · exact size98
  · exact size99
  · exact size100
  · exact size101

private theorem block102_117 (m : ℕ) (hl : 102 ≤ m) (hh : m ≤ 117) : sizeBound m := by
  interval_cases m
  · exact size102
  · exact size103
  · exact size104
  · exact size105
  · exact size106
  · exact size107
  · exact size108
  · exact size109
  · exact size110
  · exact size111
  · exact size112
  · exact size113
  · exact size114
  · exact size115
  · exact size116
  · exact size117

private theorem block118_133 (m : ℕ) (hl : 118 ≤ m) (hh : m ≤ 133) : sizeBound m := by
  interval_cases m
  · exact size118
  · exact size119
  · exact size120
  · exact size121
  · exact size122
  · exact size123
  · exact size124
  · exact size125
  · exact size126
  · exact size127
  · exact size128
  · exact size129
  · exact size130
  · exact size131
  · exact size132
  · exact size133

private theorem block134_149 (m : ℕ) (hl : 134 ≤ m) (hh : m ≤ 149) : sizeBound m := by
  interval_cases m
  · exact size134
  · exact size135
  · exact size136
  · exact size137
  · exact size138
  · exact size139
  · exact size140
  · exact size141
  · exact size142
  · exact size143
  · exact size144
  · exact size145
  · exact size146
  · exact size147
  · exact size148
  · exact size149

private theorem block150_165 (m : ℕ) (hl : 150 ≤ m) (hh : m ≤ 165) : sizeBound m := by
  interval_cases m
  · exact size150
  · exact size151
  · exact size152
  · exact size153
  · exact size154
  · exact size155
  · exact size156
  · exact size157
  · exact size158
  · exact size159
  · exact size160
  · exact size161
  · exact size162
  · exact size163
  · exact size164
  · exact size165

private theorem block166_181 (m : ℕ) (hl : 166 ≤ m) (hh : m ≤ 181) : sizeBound m := by
  interval_cases m
  · exact size166
  · exact size167
  · exact size168
  · exact size169
  · exact size170
  · exact size171
  · exact size172
  · exact size173
  · exact size174
  · exact size175
  · exact size176
  · exact size177
  · exact size178
  · exact size179
  · exact size180
  · exact size181

private theorem block182_197 (m : ℕ) (hl : 182 ≤ m) (hh : m ≤ 197) : sizeBound m := by
  interval_cases m
  · exact size182
  · exact size183
  · exact size184
  · exact size185
  · exact size186
  · exact size187
  · exact size188
  · exact size189
  · exact size190
  · exact size191
  · exact size192
  · exact size193
  · exact size194
  · exact size195
  · exact size196
  · exact size197

private theorem block198_199 (m : ℕ) (hl : 198 ≤ m) (hh : m ≤ 199) : sizeBound m := by
  interval_cases m
  · exact size198
  · exact size199

/-- Each of the 194 sizes has a certified integer Sidon ruler at the indicated endpoint. -/
theorem all_sizes (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 199) :
    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  by_cases h21 : m ≤ 21
  · exact block6_21 m (by omega) h21
  by_cases h37 : m ≤ 37
  · exact block22_37 m (by omega) h37
  by_cases h53 : m ≤ 53
  · exact block38_53 m (by omega) h53
  by_cases h69 : m ≤ 69
  · exact block54_69 m (by omega) h69
  by_cases h85 : m ≤ 85
  · exact block70_85 m (by omega) h85
  by_cases h101 : m ≤ 101
  · exact block86_101 m (by omega) h101
  by_cases h117 : m ≤ 117
  · exact block102_117 m (by omega) h117
  by_cases h133 : m ≤ 133
  · exact block118_133 m (by omega) h133
  by_cases h149 : m ≤ 149
  · exact block134_149 m (by omega) h149
  by_cases h165 : m ≤ 165
  · exact block150_165 m (by omega) h165
  by_cases h181 : m ≤ 181
  · exact block166_181 m (by omega) h181
  by_cases h197 : m ≤ 197
  · exact block182_197 m (by omega) h197
  exact block198_199 m (by omega) hh

private theorem maxSidon_Icc_mono {M N : ℕ} (hmn : M ≤ N) :
    (Finset.Icc 1 M : Finset ℕ).maxSidonSubsetCard ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  classical
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S hS
  obtain ⟨hpow,hSsidon⟩ := Finset.mem_filter.mp hS
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hpow).trans ?_), hSsidon⟩
  intro a ha
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨hl, hr.trans hmn⟩

/-- Uniform lower bound for every one of the 39,576 interval lengths in the stated range. -/
theorem all_intervals (N : ℕ) (hl : 20 ≤ N) (hh : N ≤ 39595) :
    (N+5).sqrt + 1 ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  have s0 : 5 ≤ (N+5).sqrt := Nat.le_sqrt'.2 (show 25 ≤ N+5 by omega)
  have s1 : (N+5).sqrt < 199 := Nat.sqrt_lt'.2 (show N+5 < 39601 by omega)
  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hsq := Nat.sqrt_le' (N+5)
    omega
  exact (all_sizes ((N+5).sqrt+1) (by omega) (by omega)).trans (maxSidon_Icc_mono hfit)

end W91.FiniteSidonFamily
