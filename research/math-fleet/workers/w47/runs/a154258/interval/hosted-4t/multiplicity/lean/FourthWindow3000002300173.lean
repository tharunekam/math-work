import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000002300173
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 2 => 101
    | 4 => 3
    | 5 => 16231
    | 7 => 283
    | 8 => 3
    | 10 => 61
    | 11 => 97
    | 14 => 11
    | 16 => 3
    | 17 => 43
    | 19 => 59
    | 20 => 3
    | 22 => 17
    | 26 => 11
    | 28 => 3
    | 29 => 44059
    | _ => 1
  | 4 => fun j => match j with
    | 2 => 3
    | 5 => 3
    | 7 => 3
    | 8 => 34487
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 14821
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 32371
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 5 => fun j => match j with
    | 2 => 59
    | 4 => 22567
    | 5 => 184559
    | 7 => 2879
    | 8 => 29
    | 11 => 711707
    | 14 => 703957
    | 16 => 379
    | 17 => 73
    | 19 => 110863
    | 20 => 29
    | 22 => 29
    | 23 => 1483
    | 25 => 881
    | 29 => 1009
    | _ => 1
  | 7 => fun j => match j with
    | 2 => 22567
    | 4 => 3
    | 5 => 5
    | 7 => 37
    | 8 => 3
    | 10 => 5
    | 11 => 229
    | 16 => 3
    | 19 => 587
    | 20 => 3
    | 23 => 83857
    | 25 => 5
    | 26 => 179
    | 28 => 3
    | 29 => 2467
    | 31 => 37
    | _ => 1
  | 8 => fun j => match j with
    | 2 => 3
    | 4 => 184559
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 4567
    | 17 => 3
    | 19 => 3
    | 20 => 11
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 13
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 10 => fun j => match j with
    | 4 => 3
    | 5 => 43
    | 8 => 3
    | 10 => 1358701
    | 11 => 199
    | 16 => 3
    | 19 => 563
    | 20 => 3
    | 22 => 43
    | 23 => 5471
    | 25 => 17077
    | 26 => 37
    | 28 => 3
    | 29 => 18301
    | 31 => 982903
    | _ => 1
  | 11 => fun j => match j with
    | 2 => 181
    | 4 => 5
    | 5 => 589763
    | 7 => 5
    | 8 => 257
    | 10 => 29
    | 11 => 113
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 1714327
    | 20 => 33619
    | 22 => 613
    | 23 => 5
    | 25 => 400151
    | 26 => 5
    | 29 => 73
    | 31 => 23
    | _ => 1
  | 13 => fun j => match j with
    | 4 => 7
    | 5 => 5
    | 7 => 157
    | 10 => 5
    | 11 => 5737
    | 13 => 59
    | 14 => 4483
    | 17 => 19081
    | 19 => 23
    | 20 => 5
    | 25 => 5
    | 26 => 32569
    | 28 => 7
    | 29 => 23
    | _ => 1
  | 14 => fun j => match j with
    | 2 => 5
    | 5 => 157
    | 8 => 5
    | 11 => 5
    | 16 => 43
    | 17 => 71
    | 19 => 5
    | 20 => 79
    | 22 => 5
    | 23 => 2503
    | 25 => 223
    | 26 => 3467
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 16 => fun j => match j with
    | 2 => 3
    | 4 => 13
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 2381
    | 17 => 3
    | 19 => 3
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 17 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 163
    | 7 => 1997
    | 8 => 3
    | 10 => 29
    | 11 => 5
    | 13 => 79
    | 16 => 3
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 37
    | 25 => 101
    | 26 => 71
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 19 => fun j => match j with
    | 2 => 36947
    | 4 => 7
    | 7 => 13
    | 8 => 29
    | 11 => 2267
    | 13 => 41
    | 14 => 11
    | 16 => 11
    | 17 => 1019
    | 19 => 10771
    | 20 => 7
    | 22 => 29
    | 26 => 11
    | 28 => 7
    | 29 => 11807
    | _ => 1
  | 20 => fun j => match j with
    | 2 => 3
    | 4 => 31
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 617
    | 17 => 3
    | 19 => 3
    | 20 => 101
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 1297
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 22 => fun j => match j with
    | 2 => 193
    | 4 => 11
    | 7 => 41
    | 8 => 23
    | 10 => 991
    | 13 => 41
    | 14 => 11
    | 16 => 11
    | 17 => 20521
    | 19 => 4889
    | 20 => 1613
    | 22 => 5179
    | 26 => 11
    | 28 => 1283
    | 29 => 37
    | 31 => 3089
    | _ => 1
  | 23 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 7 => 2333
    | 8 => 3
    | 10 => 4591
    | 11 => 5
    | 13 => 193
    | 14 => 1601
    | 16 => 3
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 25 => fun j => match j with
    | 4 => 3
    | 5 => 587
    | 7 => 799837
    | 8 => 3
    | 10 => 29
    | 11 => 193
    | 13 => 223
    | 14 => 173
    | 16 => 3
    | 20 => 3
    | 22 => 818819
    | 23 => 53
    | 28 => 3
    | 29 => 937
    | 31 => 53
    | _ => 1
  | 26 => fun j => match j with
    | 2 => 37
    | 4 => 3
    | 5 => 5
    | 8 => 3
    | 10 => 5
    | 11 => 223
    | 13 => 1229
    | 14 => 52553
    | 16 => 3
    | 17 => 67453
    | 20 => 3
    | 22 => 263
    | 23 => 4159
    | 25 => 5
    | 26 => 83
    | 28 => 3
    | 29 => 6691
    | _ => 1
  | 28 => fun j => match j with
    | 2 => 3
    | 4 => 1270559
    | 5 => 3
    | 7 => 3
    | 8 => 7
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 7
    | 17 => 3
    | 19 => 3
    | 20 => 11
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 197
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 29 => fun j => match j with
    | 2 => 419
    | 4 => 5
    | 5 => 991
    | 7 => 5
    | 8 => 87383
    | 10 => 3557
    | 11 => 609437
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 71
    | 20 => 7
    | 22 => 177811
    | 23 => 5
    | 25 => 73
    | 26 => 5
    | 28 => 7
    | 29 => 173
    | 31 => 6551
    | _ => 1
  | 31 => fun j => match j with
    | 2 => 16267
    | 4 => 3
    | 5 => 109
    | 7 => 5
    | 8 => 3
    | 10 => 29
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 113
    | 20 => 3
    | 22 => 1083881
    | 23 => 5
    | 25 => 37
    | 26 => 5
    | 28 => 3
    | 31 => 47591
    | _ => 1
  | 32 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 151
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 251
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 312773
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 34 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 43
    | 7 => 13
    | 8 => 3
    | 10 => 73
    | 11 => 5
    | 13 => 2677
    | 14 => 13
    | 16 => 3
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 25 => 19
    | 26 => 11681
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 35 => fun j => match j with
    | 2 => 677
    | 4 => 7
    | 5 => 23
    | 7 => 3847
    | 8 => 113
    | 10 => 351929
    | 13 => 46819
    | 14 => 17
    | 16 => 157
    | 17 => 37
    | 19 => 23
    | 20 => 7
    | 22 => 17
    | 23 => 71
    | 25 => 877
    | 26 => 853
    | 28 => 7
    | 29 => 23
    | 31 => 127
    | _ => 1
  | 37 => fun j => match j with
    | 2 => 5
    | 4 => 17
    | 5 => 105211
    | 7 => 13
    | 8 => 5
    | 11 => 5
    | 14 => 13
    | 16 => 563
    | 17 => 23
    | 19 => 5
    | 20 => 29
    | 22 => 5
    | 26 => 263
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 38 => fun j => match j with
    | 2 => 100361
    | 4 => 5
    | 7 => 5
    | 8 => 37
    | 10 => 11
    | 11 => 181
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 11
    | 22 => 17
    | 23 => 5
    | 26 => 5
    | 28 => 9601
    | 31 => 113957
    | _ => 1
  | 40 => fun j => match j with
    | 2 => 3
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 766543
    | 17 => 3
    | 19 => 3
    | 20 => 1071569
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 1001983
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 41 => fun j => match j with
    | 4 => 3
    | 5 => 2089
    | 7 => 2293
    | 8 => 3
    | 10 => 13
    | 11 => 79
    | 14 => 11
    | 16 => 3
    | 17 => 37
    | 19 => 71
    | 20 => 3
    | 22 => 321707
    | 23 => 617
    | 25 => 20879
    | 26 => 11
    | 28 => 3
    | _ => 1
  | 43 => fun j => match j with
    | 2 => 5
    | 4 => 13
    | 5 => 191
    | 7 => 491
    | 8 => 5
    | 10 => 13
    | 11 => 5
    | 13 => 241
    | 14 => 191
    | 16 => 47
    | 17 => 1117
    | 19 => 5
    | 20 => 321707
    | 22 => 5
    | 23 => 79
    | 26 => 1607
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 44 => fun j => match j with
    | 2 => 3
    | 4 => 13
    | 5 => 3
    | 7 => 3
    | 8 => 7
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 7
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 541
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 46 => fun j => match j with
    | 5 => 5
    | 8 => 67
    | 10 => 5
    | 11 => 107
    | 13 => 71
    | 14 => 173
    | 19 => 1321
    | 20 => 5
    | 22 => 1877
    | 23 => 113381
    | 25 => 5
    | 26 => 191
    | 31 => 489959
    | _ => 1
  | 47 => fun j => match j with
    | 4 => 3
    | 5 => 5
    | 7 => 13
    | 8 => 3
    | 10 => 5
    | 11 => 359
    | 13 => 157
    | 14 => 13
    | 16 => 3
    | 19 => 391619
    | 20 => 3
    | 22 => 29
    | 25 => 5
    | 28 => 3
    | 29 => 131
    | _ => 1
  | 49 => fun j => match j with
    | 2 => 101
    | 4 => 3
    | 7 => 5
    | 8 => 3
    | 10 => 4153
    | 11 => 563
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 916061
    | 20 => 3
    | 22 => 55109
    | 23 => 5
    | 26 => 5
    | 28 => 3
    | 31 => 523
    | _ => 1
  | 50 => fun j => match j with
    | 2 => 5653
    | 4 => 3
    | 8 => 3
    | 10 => 3499
    | 11 => 6007
    | 13 => 80141
    | 16 => 3
    | 19 => 195541
    | 20 => 3
    | 22 => 941
    | 25 => 67
    | 26 => 31
    | 28 => 3
    | 29 => 2719
    | _ => 1
  | 52 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 49339
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 227
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 53 => fun j => match j with
    | 2 => 59
    | 4 => 29
    | 5 => 5
    | 7 => 1427
    | 10 => 5
    | 11 => 127
    | 14 => 11779
    | 16 => 47
    | 17 => 241639
    | 19 => 103
    | 20 => 5
    | 23 => 23833
    | 25 => 5
    | 26 => 71
    | 29 => 78607
    | 31 => 73
    | _ => 1
  | 55 => fun j => match j with
    | 2 => 1117
    | 4 => 3
    | 5 => 577
    | 7 => 43
    | 8 => 3
    | 10 => 49277
    | 11 => 37
    | 13 => 3739
    | 14 => 1151
    | 16 => 3
    | 20 => 3
    | 22 => 181
    | 28 => 3
    | _ => 1
  | 56 => fun j => match j with
    | 2 => 3
    | 4 => 43
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 73
    | 17 => 3
    | 19 => 3
    | 20 => 139589
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 58 => fun j => match j with
    | 4 => 3
    | 5 => 491
    | 7 => 5
    | 8 => 3
    | 10 => 11
    | 11 => 53
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 61493
    | 20 => 3
    | 22 => 283
    | 23 => 5
    | 25 => 1873
    | 26 => 5
    | 28 => 3
    | 29 => 181
    | _ => 1
  | 59 => fun j => match j with
    | 2 => 12157
    | 4 => 11
    | 7 => 23
    | 10 => 29
    | 11 => 10163
    | 13 => 41
    | 14 => 11
    | 16 => 11
    | 17 => 23
    | 19 => 59
    | 20 => 61
    | 22 => 12149
    | 23 => 37
    | 26 => 11
    | 28 => 37
    | 29 => 4073
    | 31 => 23
    | _ => 1
  | 61 => fun j => match j with
    | 2 => 47737
    | 4 => 7
    | 5 => 23
    | 7 => 41
    | 8 => 29
    | 10 => 61
    | 11 => 263399
    | 13 => 41
    | 14 => 11
    | 16 => 11
    | 19 => 23
    | 20 => 7
    | 22 => 29
    | 23 => 1373
    | 26 => 11
    | 28 => 7
    | 29 => 23
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000002300173,[3000002300161,3000002300117,3000002299949,3000002299939,3000002299787,3000002299711,3000002299627,3000002299499,3000002297143,3000002296771,3000002295967,3000002292967,3000002282437,3000002274541,3000002271491,3000002245883,3000002245879,3000002245871,3000002245829,3000002245507,3000002225147,3000002178611,3000002158031,3000002157989,3000002157667,3000002156447,3000001325771,3000000945983,2999999749751,2999999749709,2999999748167,2999999721107,2999999674739,2999994046877,2999993064787,2999984744387,2999984698019,2999978139331,2999978088067,2999963211979,2999956533961,2999945731243,2999899966009,2999899965577,2999836720031,2999836665743,2999688620639,2999688620419,2999181076523,2999181076291,2999181072343,2999181058813,2999181047867,2999175373637,2999156918707,2998165988269,2998165988261,2998165988101,2998165014101,2998163437861,2997031085099,2997028534691,2996209861451,2994373549547,2994373545367,2994373531837,2994373520891,2994373474523,2994349391731,2994334461379,2993940055111,2992223558099,2987416031123,2987416030979,2987415889019,2987413480739,2986594807499,2985266039719,2985266011067,2985265964699,2982294824651,2967051019633,2946686008559,2946685954711,2946372329479,2898998468447,2898998468363,2897162156549,2860415887319,2860400956967,2859597214079,2854789687103,2845682177279,2735569489463,2735531747563,2735405255591,2733734523829,2727792093683,2595986973287,2408715570293,2043280274107,2043280273691,2037651523507,1187562079811,1187562079807,1187562079579,1187562075631,1187561958419,1187396499671,1184590864739,1174975810787,1047978217367,596275349933,495268967803,489642767587],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000002300173 p) : p∈[3000002300161,3000002300117,3000002299949,3000002299939,3000002299787,3000002299711,3000002299627,3000002299499,3000002297143,3000002296771,3000002295967,3000002292967,3000002282437,3000002274541,3000002271491,3000002245883,3000002245879,3000002245871,3000002245829,3000002245507,3000002225147,3000002178611,3000002158031,3000002157989,3000002157667,3000002156447,3000001325771,3000000945983,2999999749751,2999999749709,2999999748167,2999999721107,2999999674739,2999994046877,2999993064787,2999984744387,2999984698019,2999978139331,2999978088067,2999963211979,2999956533961,2999945731243,2999899966009,2999899965577,2999836720031,2999836665743,2999688620639,2999688620419,2999181076523,2999181076291,2999181072343,2999181058813,2999181047867,2999175373637,2999156918707,2998165988269,2998165988261,2998165988101,2998165014101,2998163437861,2997031085099,2997028534691,2996209861451,2994373549547,2994373545367,2994373531837,2994373520891,2994373474523,2994349391731,2994334461379,2993940055111,2992223558099,2987416031123,2987416030979,2987415889019,2987413480739,2986594807499,2985266039719,2985266011067,2985265964699,2982294824651,2967051019633,2946686008559,2946685954711,2946372329479,2898998468447,2898998468363,2897162156549,2860415887319,2860400956967,2859597214079,2854789687103,2845682177279,2735569489463,2735531747563,2735405255591,2733734523829,2727792093683,2595986973287,2408715570293,2043280274107,2043280273691,2037651523507,1187562079811,1187562079807,1187562079579,1187562075631,1187561958419,1187396499671,1184590864739,1174975810787,1047978217367,596275349933,495268967803,489642767587] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000002300161 : RepresentsWith 3000002300173 3000002300161 := by
  refine ⟨prime_3000002300161,by decide +kernel,4,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 4).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002300161+(fibPair 4).1+(fibPair 4).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002300117 : RepresentsWith 3000002300173 3000002300117 := by
  refine ⟨prime_3000002300117,by decide +kernel,10,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002300117+(fibPair 10).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299949 : RepresentsWith 3000002300173 3000002299949 := by
  refine ⟨prime_3000002299949,by decide +kernel,10,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299949+(fibPair 10).1+(fibPair 7).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299939 : RepresentsWith 3000002300173 3000002299939 := by
  refine ⟨prime_3000002299939,by decide +kernel,13,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299939+(fibPair 13).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299787 : RepresentsWith 3000002300173 3000002299787 := by
  refine ⟨prime_3000002299787,by decide +kernel,14,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299787+(fibPair 14).1+(fibPair 4).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299711 : RepresentsWith 3000002300173 3000002299711 := by
  refine ⟨prime_3000002299711,by decide +kernel,8,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 8).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299711+(fibPair 8).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299627 : RepresentsWith 3000002300173 3000002299627 := by
  refine ⟨prime_3000002299627,by decide +kernel,14,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299627+(fibPair 14).1+(fibPair 7).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002299499 : RepresentsWith 3000002300173 3000002299499 := by
  refine ⟨prime_3000002299499,by decide +kernel,13,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002299499+(fibPair 13).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002297143 : RepresentsWith 3000002300173 3000002297143 := by
  refine ⟨prime_3000002297143,by decide +kernel,5,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002297143+(fibPair 5).1+(fibPair 10).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002296771 : RepresentsWith 3000002300173 3000002296771 := by
  refine ⟨prime_3000002296771,by decide +kernel,14,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002296771+(fibPair 14).1+(fibPair 10).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002295967 : RepresentsWith 3000002300173 3000002295967 := by
  refine ⟨prime_3000002295967,by decide +kernel,19,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002295967+(fibPair 19).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002292967 : RepresentsWith 3000002300173 3000002292967 := by
  refine ⟨prime_3000002292967,by decide +kernel,20,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 20).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002292967+(fibPair 20).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002282437 : RepresentsWith 3000002300173 3000002282437 := by
  refine ⟨prime_3000002282437,by decide +kernel,22,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002282437+(fibPair 22).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002274541 : RepresentsWith 3000002300173 3000002274541 := by
  refine ⟨prime_3000002274541,by decide +kernel,22,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002274541+(fibPair 22).1+(fibPair 11).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002271491 : RepresentsWith 3000002300173 3000002271491 := by
  refine ⟨prime_3000002271491,by decide +kernel,23,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002271491+(fibPair 23).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002245883 : RepresentsWith 3000002300173 3000002245883 := by
  refine ⟨prime_3000002245883,by decide +kernel,2,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002245883+(fibPair 2).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002245879 : RepresentsWith 3000002300173 3000002245879 := by
  refine ⟨prime_3000002245879,by decide +kernel,5,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002245879+(fibPair 5).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002245871 : RepresentsWith 3000002300173 3000002245871 := by
  refine ⟨prime_3000002245871,by decide +kernel,7,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002245871+(fibPair 7).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002245829 : RepresentsWith 3000002300173 3000002245829 := by
  refine ⟨prime_3000002245829,by decide +kernel,10,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002245829+(fibPair 10).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002245507 : RepresentsWith 3000002300173 3000002245507 := by
  refine ⟨prime_3000002245507,by decide +kernel,14,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002245507+(fibPair 14).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002225147 : RepresentsWith 3000002300173 3000002225147 := by
  refine ⟨prime_3000002225147,by decide +kernel,25,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002225147+(fibPair 25).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002178611 : RepresentsWith 3000002300173 3000002178611 := by
  refine ⟨prime_3000002178611,by decide +kernel,26,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002178611+(fibPair 26).1+(fibPair 7).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002158031 : RepresentsWith 3000002300173 3000002158031 := by
  refine ⟨prime_3000002158031,by decide +kernel,7,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002158031+(fibPair 7).1+(fibPair 14).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002157989 : RepresentsWith 3000002300173 3000002157989 := by
  refine ⟨prime_3000002157989,by decide +kernel,10,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002157989+(fibPair 10).1+(fibPair 14).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002157667 : RepresentsWith 3000002300173 3000002157667 := by
  refine ⟨prime_3000002157667,by decide +kernel,14,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002157667+(fibPair 14).1+(fibPair 14).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002156447 : RepresentsWith 3000002300173 3000002156447 := by
  refine ⟨prime_3000002156447,by decide +kernel,17,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002156447+(fibPair 17).1+(fibPair 14).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000001325771 : RepresentsWith 3000002300173 3000001325771 := by
  refine ⟨prime_3000001325771,by decide +kernel,13,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000001325771+(fibPair 13).1+(fibPair 16).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000945983 : RepresentsWith 3000002300173 3000000945983 := by
  refine ⟨prime_3000000945983,by decide +kernel,31,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000945983+(fibPair 31).1+(fibPair 11).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999749751 : RepresentsWith 3000002300173 2999999749751 := by
  refine ⟨prime_2999999749751,by decide +kernel,7,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999749751+(fibPair 7).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999749709 : RepresentsWith 3000002300173 2999999749709 := by
  refine ⟨prime_2999999749709,by decide +kernel,10,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999749709+(fibPair 10).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999748167 : RepresentsWith 3000002300173 2999999748167 := by
  refine ⟨prime_2999999748167,by decide +kernel,17,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999748167+(fibPair 17).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999721107 : RepresentsWith 3000002300173 2999999721107 := by
  refine ⟨prime_2999999721107,by decide +kernel,23,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999721107+(fibPair 23).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999674739 : RepresentsWith 3000002300173 2999999674739 := by
  refine ⟨prime_2999999674739,by decide +kernel,25,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999674739+(fibPair 25).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999994046877 : RepresentsWith 3000002300173 2999994046877 := by
  refine ⟨prime_2999994046877,by decide +kernel,34,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999994046877+(fibPair 34).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999993064787 : RepresentsWith 3000002300173 2999993064787 := by
  refine ⟨prime_2999993064787,by decide +kernel,35,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999993064787+(fibPair 35).1+(fibPair 11).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999984744387 : RepresentsWith 3000002300173 2999984744387 := by
  refine ⟨prime_2999984744387,by decide +kernel,25,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999984744387+(fibPair 25).1+(fibPair 19).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999984698019 : RepresentsWith 3000002300173 2999984698019 := by
  refine ⟨prime_2999984698019,by decide +kernel,26,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999984698019+(fibPair 26).1+(fibPair 19).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999978139331 : RepresentsWith 3000002300173 2999978139331 := by
  refine ⟨prime_2999978139331,by decide +kernel,37,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999978139331+(fibPair 37).1+(fibPair 10).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999978088067 : RepresentsWith 3000002300173 2999978088067 := by
  refine ⟨prime_2999978088067,by decide +kernel,37,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999978088067+(fibPair 37).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999963211979 : RepresentsWith 3000002300173 2999963211979 := by
  refine ⟨prime_2999963211979,by decide +kernel,38,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999963211979+(fibPair 38).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999956533961 : RepresentsWith 3000002300173 2999956533961 := by
  refine ⟨prime_2999956533961,by decide +kernel,16,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999956533961+(fibPair 16).1+(fibPair 20).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999945731243 : RepresentsWith 3000002300173 2999945731243 := by
  refine ⟨prime_2999945731243,by decide +kernel,38,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999945731243+(fibPair 38).1+(fibPair 19).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999899966009 : RepresentsWith 3000002300173 2999899966009 := by
  refine ⟨prime_2999899966009,by decide +kernel,40,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 40).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999899966009+(fibPair 40).1+(fibPair 4).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999899965577 : RepresentsWith 3000002300173 2999899965577 := by
  refine ⟨prime_2999899965577,by decide +kernel,40,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 40).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999899965577+(fibPair 40).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999836720031 : RepresentsWith 3000002300173 2999836720031 := by
  refine ⟨prime_2999836720031,by decide +kernel,41,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999836720031+(fibPair 41).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999836665743 : RepresentsWith 3000002300173 2999836665743 := by
  refine ⟨prime_2999836665743,by decide +kernel,41,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999836665743+(fibPair 41).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999688620639 : RepresentsWith 3000002300173 2999688620639 := by
  refine ⟨prime_2999688620639,by decide +kernel,7,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999688620639+(fibPair 7).1+(fibPair 22).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999688620419 : RepresentsWith 3000002300173 2999688620419 := by
  refine ⟨prime_2999688620419,by decide +kernel,13,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999688620419+(fibPair 13).1+(fibPair 22).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181076523 : RepresentsWith 3000002300173 2999181076523 := by
  refine ⟨prime_2999181076523,by decide +kernel,2,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181076523+(fibPair 2).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181076291 : RepresentsWith 3000002300173 2999181076291 := by
  refine ⟨prime_2999181076291,by decide +kernel,13,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181076291+(fibPair 13).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181072343 : RepresentsWith 3000002300173 2999181072343 := by
  refine ⟨prime_2999181072343,by decide +kernel,19,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181072343+(fibPair 19).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181058813 : RepresentsWith 3000002300173 2999181058813 := by
  refine ⟨prime_2999181058813,by decide +kernel,22,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181058813+(fibPair 22).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181047867 : RepresentsWith 3000002300173 2999181047867 := by
  refine ⟨prime_2999181047867,by decide +kernel,23,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181047867+(fibPair 23).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999175373637 : RepresentsWith 3000002300173 2999175373637 := by
  refine ⟨prime_2999175373637,by decide +kernel,34,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999175373637+(fibPair 34).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999156918707 : RepresentsWith 3000002300173 2999156918707 := by
  refine ⟨prime_2999156918707,by decide +kernel,37,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999156918707+(fibPair 37).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998165988269 : RepresentsWith 3000002300173 2998165988269 := by
  refine ⟨prime_2998165988269,by decide +kernel,46,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998165988269+(fibPair 46).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998165988261 : RepresentsWith 3000002300173 2998165988261 := by
  refine ⟨prime_2998165988261,by decide +kernel,46,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998165988261+(fibPair 46).1+(fibPair 4).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998165988101 : RepresentsWith 3000002300173 2998165988101 := by
  refine ⟨prime_2998165988101,by decide +kernel,46,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998165988101+(fibPair 46).1+(fibPair 7).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998165014101 : RepresentsWith 3000002300173 2998165014101 := by
  refine ⟨prime_2998165014101,by decide +kernel,46,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998165014101+(fibPair 46).1+(fibPair 16).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998163437861 : RepresentsWith 3000002300173 2998163437861 := by
  refine ⟨prime_2998163437861,by decide +kernel,46,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998163437861+(fibPair 46).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997031085099 : RepresentsWith 3000002300173 2997031085099 := by
  refine ⟨prime_2997031085099,by decide +kernel,47,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997031085099+(fibPair 47).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997028534691 : RepresentsWith 3000002300173 2997028534691 := by
  refine ⟨prime_2997028534691,by decide +kernel,47,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997028534691+(fibPair 47).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2996209861451 : RepresentsWith 3000002300173 2996209861451 := by
  refine ⟨prime_2996209861451,by decide +kernel,47,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2996209861451+(fibPair 47).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373549547 : RepresentsWith 3000002300173 2994373549547 := by
  refine ⟨prime_2994373549547,by decide +kernel,2,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373549547+(fibPair 2).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373545367 : RepresentsWith 3000002300173 2994373545367 := by
  refine ⟨prime_2994373545367,by decide +kernel,19,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373545367+(fibPair 19).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373531837 : RepresentsWith 3000002300173 2994373531837 := by
  refine ⟨prime_2994373531837,by decide +kernel,22,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373531837+(fibPair 22).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373520891 : RepresentsWith 3000002300173 2994373520891 := by
  refine ⟨prime_2994373520891,by decide +kernel,23,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373520891+(fibPair 23).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373474523 : RepresentsWith 3000002300173 2994373474523 := by
  refine ⟨prime_2994373474523,by decide +kernel,25,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373474523+(fibPair 25).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994349391731 : RepresentsWith 3000002300173 2994349391731 := by
  refine ⟨prime_2994349391731,by decide +kernel,37,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994349391731+(fibPair 37).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994334461379 : RepresentsWith 3000002300173 2994334461379 := by
  refine ⟨prime_2994334461379,by decide +kernel,38,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994334461379+(fibPair 38).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2993940055111 : RepresentsWith 3000002300173 2993940055111 := by
  refine ⟨prime_2993940055111,by decide +kernel,43,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2993940055111+(fibPair 43).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992223558099 : RepresentsWith 3000002300173 2992223558099 := by
  refine ⟨prime_2992223558099,by decide +kernel,49,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992223558099+(fibPair 49).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987416031123 : RepresentsWith 3000002300173 2987416031123 := by
  refine ⟨prime_2987416031123,by decide +kernel,50,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987416031123+(fibPair 50).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987416030979 : RepresentsWith 3000002300173 2987416030979 := by
  refine ⟨prime_2987416030979,by decide +kernel,50,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987416030979+(fibPair 50).1+(fibPair 7).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987415889019 : RepresentsWith 3000002300173 2987415889019 := by
  refine ⟨prime_2987415889019,by decide +kernel,50,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987415889019+(fibPair 50).1+(fibPair 14).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987413480739 : RepresentsWith 3000002300173 2987413480739 := by
  refine ⟨prime_2987413480739,by decide +kernel,50,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987413480739+(fibPair 50).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2986594807499 : RepresentsWith 3000002300173 2986594807499 := by
  refine ⟨prime_2986594807499,by decide +kernel,50,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2986594807499+(fibPair 50).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985266039719 : RepresentsWith 3000002300173 2985266039719 := by
  refine ⟨prime_2985266039719,by decide +kernel,5,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985266039719+(fibPair 5).1+(fibPair 26).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985266011067 : RepresentsWith 3000002300173 2985266011067 := by
  refine ⟨prime_2985266011067,by decide +kernel,23,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985266011067+(fibPair 23).1+(fibPair 26).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985265964699 : RepresentsWith 3000002300173 2985265964699 := by
  refine ⟨prime_2985265964699,by decide +kernel,25,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985265964699+(fibPair 25).1+(fibPair 26).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2982294824651 : RepresentsWith 3000002300173 2982294824651 := by
  refine ⟨prime_2982294824651,by decide +kernel,47,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2982294824651+(fibPair 47).1+(fibPair 26).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2967051019633 : RepresentsWith 3000002300173 2967051019633 := by
  refine ⟨prime_2967051019633,by decide +kernel,52,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 52).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2967051019633+(fibPair 52).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946686008559 : RepresentsWith 3000002300173 2946686008559 := by
  refine ⟨prime_2946686008559,by decide +kernel,53,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946686008559+(fibPair 53).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946685954711 : RepresentsWith 3000002300173 2946685954711 := by
  refine ⟨prime_2946685954711,by decide +kernel,53,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946685954711+(fibPair 53).1+(fibPair 13).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946372329479 : RepresentsWith 3000002300173 2946372329479 := by
  refine ⟨prime_2946372329479,by decide +kernel,53,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946372329479+(fibPair 53).1+(fibPair 22).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898998468447 : RepresentsWith 3000002300173 2898998468447 := by
  refine ⟨prime_2898998468447,by decide +kernel,5,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898998468447+(fibPair 5).1+(fibPair 28).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898998468363 : RepresentsWith 3000002300173 2898998468363 := by
  refine ⟨prime_2898998468363,by decide +kernel,11,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898998468363+(fibPair 11).1+(fibPair 28).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2897162156549 : RepresentsWith 3000002300173 2897162156549 := by
  refine ⟨prime_2897162156549,by decide +kernel,46,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2897162156549+(fibPair 46).1+(fibPair 28).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2860415887319 : RepresentsWith 3000002300173 2860415887319 := by
  refine ⟨prime_2860415887319,by decide +kernel,55,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2860415887319+(fibPair 55).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2860400956967 : RepresentsWith 3000002300173 2860400956967 := by
  refine ⟨prime_2860400956967,by decide +kernel,55,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2860400956967+(fibPair 55).1+(fibPair 19).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2859597214079 : RepresentsWith 3000002300173 2859597214079 := by
  refine ⟨prime_2859597214079,by decide +kernel,55,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2859597214079+(fibPair 55).1+(fibPair 23).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2854789687103 : RepresentsWith 3000002300173 2854789687103 := by
  refine ⟨prime_2854789687103,by decide +kernel,55,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2854789687103+(fibPair 55).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2845682177279 : RepresentsWith 3000002300173 2845682177279 := by
  refine ⟨prime_2845682177279,by decide +kernel,55,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2845682177279+(fibPair 55).1+(fibPair 26).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735569489463 : RepresentsWith 3000002300173 2735569489463 := by
  refine ⟨prime_2735569489463,by decide +kernel,31,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735569489463+(fibPair 31).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735531747563 : RepresentsWith 3000002300173 2735531747563 := by
  refine ⟨prime_2735531747563,by decide +kernel,38,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735531747563+(fibPair 38).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735405255591 : RepresentsWith 3000002300173 2735405255591 := by
  refine ⟨prime_2735405255591,by decide +kernel,41,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735405255591+(fibPair 41).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2733734523829 : RepresentsWith 3000002300173 2733734523829 := by
  refine ⟨prime_2733734523829,by decide +kernel,46,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2733734523829+(fibPair 46).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2727792093683 : RepresentsWith 3000002300173 2727792093683 := by
  refine ⟨prime_2727792093683,by decide +kernel,49,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2727792093683+(fibPair 49).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2595986973287 : RepresentsWith 3000002300173 2595986973287 := by
  refine ⟨prime_2595986973287,by decide +kernel,55,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2595986973287+(fibPair 55).1+(fibPair 29).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408715570293 : RepresentsWith 3000002300173 2408715570293 := by
  refine ⟨prime_2408715570293,by decide +kernel,58,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408715570293+(fibPair 58).1+(fibPair 2).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043280274107 : RepresentsWith 3000002300173 2043280274107 := by
  refine ⟨prime_2043280274107,by decide +kernel,59,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043280274107+(fibPair 59).1+(fibPair 5).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043280273691 : RepresentsWith 3000002300173 2043280273691 := by
  refine ⟨prime_2043280273691,by decide +kernel,59,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043280273691+(fibPair 59).1+(fibPair 8).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2037651523507 : RepresentsWith 3000002300173 2037651523507 := by
  refine ⟨prime_2037651523507,by decide +kernel,59,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2037651523507+(fibPair 59).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562079811 : RepresentsWith 3000002300173 1187562079811 := by
  refine ⟨prime_1187562079811,by decide +kernel,2,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562079811+(fibPair 2).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562079807 : RepresentsWith 3000002300173 1187562079807 := by
  refine ⟨prime_1187562079807,by decide +kernel,5,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562079807+(fibPair 5).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562079579 : RepresentsWith 3000002300173 1187562079579 := by
  refine ⟨prime_1187562079579,by decide +kernel,13,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562079579+(fibPair 13).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562075631 : RepresentsWith 3000002300173 1187562075631 := by
  refine ⟨prime_1187562075631,by decide +kernel,19,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562075631+(fibPair 19).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187561958419 : RepresentsWith 3000002300173 1187561958419 := by
  refine ⟨prime_1187561958419,by decide +kernel,26,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187561958419+(fibPair 26).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187396499671 : RepresentsWith 3000002300173 1187396499671 := by
  refine ⟨prime_1187396499671,by decide +kernel,41,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187396499671+(fibPair 41).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1184590864739 : RepresentsWith 3000002300173 1184590864739 := by
  refine ⟨prime_1184590864739,by decide +kernel,47,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1184590864739+(fibPair 47).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1174975810787 : RepresentsWith 3000002300173 1174975810787 := by
  refine ⟨prime_1174975810787,by decide +kernel,50,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1174975810787+(fibPair 50).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1047978217367 : RepresentsWith 3000002300173 1047978217367 := by
  refine ⟨prime_1047978217367,by decide +kernel,55,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1047978217367+(fibPair 55).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_596275349933 : RepresentsWith 3000002300173 596275349933 := by
  refine ⟨prime_596275349933,by decide +kernel,58,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 596275349933+(fibPair 58).1+(fibPair 31).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495268967803 : RepresentsWith 3000002300173 495268967803 := by
  refine ⟨prime_495268967803,by decide +kernel,61,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495268967803+(fibPair 61).1+(fibPair 17).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_489642767587 : RepresentsWith 3000002300173 489642767587 := by
  refine ⟨prime_489642767587,by decide +kernel,61,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 489642767587+(fibPair 61).1+(fibPair 25).1^2=3000002300173 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000002300173 p ↔ p∈[3000002300161,3000002300117,3000002299949,3000002299939,3000002299787,3000002299711,3000002299627,3000002299499,3000002297143,3000002296771,3000002295967,3000002292967,3000002282437,3000002274541,3000002271491,3000002245883,3000002245879,3000002245871,3000002245829,3000002245507,3000002225147,3000002178611,3000002158031,3000002157989,3000002157667,3000002156447,3000001325771,3000000945983,2999999749751,2999999749709,2999999748167,2999999721107,2999999674739,2999994046877,2999993064787,2999984744387,2999984698019,2999978139331,2999978088067,2999963211979,2999956533961,2999945731243,2999899966009,2999899965577,2999836720031,2999836665743,2999688620639,2999688620419,2999181076523,2999181076291,2999181072343,2999181058813,2999181047867,2999175373637,2999156918707,2998165988269,2998165988261,2998165988101,2998165014101,2998163437861,2997031085099,2997028534691,2996209861451,2994373549547,2994373545367,2994373531837,2994373520891,2994373474523,2994349391731,2994334461379,2993940055111,2992223558099,2987416031123,2987416030979,2987415889019,2987413480739,2986594807499,2985266039719,2985266011067,2985265964699,2982294824651,2967051019633,2946686008559,2946685954711,2946372329479,2898998468447,2898998468363,2897162156549,2860415887319,2860400956967,2859597214079,2854789687103,2845682177279,2735569489463,2735531747563,2735405255591,2733734523829,2727792093683,2595986973287,2408715570293,2043280274107,2043280273691,2037651523507,1187562079811,1187562079807,1187562079579,1187562075631,1187561958419,1187396499671,1184590864739,1174975810787,1047978217367,596275349933,495268967803,489642767587] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000002300161
    · exact witness_3000002300117
    · exact witness_3000002299949
    · exact witness_3000002299939
    · exact witness_3000002299787
    · exact witness_3000002299711
    · exact witness_3000002299627
    · exact witness_3000002299499
    · exact witness_3000002297143
    · exact witness_3000002296771
    · exact witness_3000002295967
    · exact witness_3000002292967
    · exact witness_3000002282437
    · exact witness_3000002274541
    · exact witness_3000002271491
    · exact witness_3000002245883
    · exact witness_3000002245879
    · exact witness_3000002245871
    · exact witness_3000002245829
    · exact witness_3000002245507
    · exact witness_3000002225147
    · exact witness_3000002178611
    · exact witness_3000002158031
    · exact witness_3000002157989
    · exact witness_3000002157667
    · exact witness_3000002156447
    · exact witness_3000001325771
    · exact witness_3000000945983
    · exact witness_2999999749751
    · exact witness_2999999749709
    · exact witness_2999999748167
    · exact witness_2999999721107
    · exact witness_2999999674739
    · exact witness_2999994046877
    · exact witness_2999993064787
    · exact witness_2999984744387
    · exact witness_2999984698019
    · exact witness_2999978139331
    · exact witness_2999978088067
    · exact witness_2999963211979
    · exact witness_2999956533961
    · exact witness_2999945731243
    · exact witness_2999899966009
    · exact witness_2999899965577
    · exact witness_2999836720031
    · exact witness_2999836665743
    · exact witness_2999688620639
    · exact witness_2999688620419
    · exact witness_2999181076523
    · exact witness_2999181076291
    · exact witness_2999181072343
    · exact witness_2999181058813
    · exact witness_2999181047867
    · exact witness_2999175373637
    · exact witness_2999156918707
    · exact witness_2998165988269
    · exact witness_2998165988261
    · exact witness_2998165988101
    · exact witness_2998165014101
    · exact witness_2998163437861
    · exact witness_2997031085099
    · exact witness_2997028534691
    · exact witness_2996209861451
    · exact witness_2994373549547
    · exact witness_2994373545367
    · exact witness_2994373531837
    · exact witness_2994373520891
    · exact witness_2994373474523
    · exact witness_2994349391731
    · exact witness_2994334461379
    · exact witness_2993940055111
    · exact witness_2992223558099
    · exact witness_2987416031123
    · exact witness_2987416030979
    · exact witness_2987415889019
    · exact witness_2987413480739
    · exact witness_2986594807499
    · exact witness_2985266039719
    · exact witness_2985266011067
    · exact witness_2985265964699
    · exact witness_2982294824651
    · exact witness_2967051019633
    · exact witness_2946686008559
    · exact witness_2946685954711
    · exact witness_2946372329479
    · exact witness_2898998468447
    · exact witness_2898998468363
    · exact witness_2897162156549
    · exact witness_2860415887319
    · exact witness_2860400956967
    · exact witness_2859597214079
    · exact witness_2854789687103
    · exact witness_2845682177279
    · exact witness_2735569489463
    · exact witness_2735531747563
    · exact witness_2735405255591
    · exact witness_2733734523829
    · exact witness_2727792093683
    · exact witness_2595986973287
    · exact witness_2408715570293
    · exact witness_2043280274107
    · exact witness_2043280273691
    · exact witness_2037651523507
    · exact witness_1187562079811
    · exact witness_1187562079807
    · exact witness_1187562079579
    · exact witness_1187562075631
    · exact witness_1187561958419
    · exact witness_1187396499671
    · exact witness_1184590864739
    · exact witness_1174975810787
    · exact witness_1047978217367
    · exact witness_596275349933
    · exact witness_495268967803
    · exact witness_489642767587

theorem count_distinct : ([3000002300161,3000002300117,3000002299949,3000002299939,3000002299787,3000002299711,3000002299627,3000002299499,3000002297143,3000002296771,3000002295967,3000002292967,3000002282437,3000002274541,3000002271491,3000002245883,3000002245879,3000002245871,3000002245829,3000002245507,3000002225147,3000002178611,3000002158031,3000002157989,3000002157667,3000002156447,3000001325771,3000000945983,2999999749751,2999999749709,2999999748167,2999999721107,2999999674739,2999994046877,2999993064787,2999984744387,2999984698019,2999978139331,2999978088067,2999963211979,2999956533961,2999945731243,2999899966009,2999899965577,2999836720031,2999836665743,2999688620639,2999688620419,2999181076523,2999181076291,2999181072343,2999181058813,2999181047867,2999175373637,2999156918707,2998165988269,2998165988261,2998165988101,2998165014101,2998163437861,2997031085099,2997028534691,2996209861451,2994373549547,2994373545367,2994373531837,2994373520891,2994373474523,2994349391731,2994334461379,2993940055111,2992223558099,2987416031123,2987416030979,2987415889019,2987413480739,2986594807499,2985266039719,2985266011067,2985265964699,2982294824651,2967051019633,2946686008559,2946685954711,2946372329479,2898998468447,2898998468363,2897162156549,2860415887319,2860400956967,2859597214079,2854789687103,2845682177279,2735569489463,2735531747563,2735405255591,2733734523829,2727792093683,2595986973287,2408715570293,2043280274107,2043280273691,2037651523507,1187562079811,1187562079807,1187562079579,1187562075631,1187561958419,1187396499671,1184590864739,1174975810787,1047978217367,596275349933,495268967803,489642767587] : List ℕ).Nodup ∧ ([3000002300161,3000002300117,3000002299949,3000002299939,3000002299787,3000002299711,3000002299627,3000002299499,3000002297143,3000002296771,3000002295967,3000002292967,3000002282437,3000002274541,3000002271491,3000002245883,3000002245879,3000002245871,3000002245829,3000002245507,3000002225147,3000002178611,3000002158031,3000002157989,3000002157667,3000002156447,3000001325771,3000000945983,2999999749751,2999999749709,2999999748167,2999999721107,2999999674739,2999994046877,2999993064787,2999984744387,2999984698019,2999978139331,2999978088067,2999963211979,2999956533961,2999945731243,2999899966009,2999899965577,2999836720031,2999836665743,2999688620639,2999688620419,2999181076523,2999181076291,2999181072343,2999181058813,2999181047867,2999175373637,2999156918707,2998165988269,2998165988261,2998165988101,2998165014101,2998163437861,2997031085099,2997028534691,2996209861451,2994373549547,2994373545367,2994373531837,2994373520891,2994373474523,2994349391731,2994334461379,2993940055111,2992223558099,2987416031123,2987416030979,2987415889019,2987413480739,2986594807499,2985266039719,2985266011067,2985265964699,2982294824651,2967051019633,2946686008559,2946685954711,2946372329479,2898998468447,2898998468363,2897162156549,2860415887319,2860400956967,2859597214079,2854789687103,2845682177279,2735569489463,2735531747563,2735405255591,2733734523829,2727792093683,2595986973287,2408715570293,2043280274107,2043280273691,2037651523507,1187562079811,1187562079807,1187562079579,1187562075631,1187561958419,1187396499671,1184590864739,1174975810787,1047978217367,596275349933,495268967803,489642767587] : List ℕ).length=115 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000002300173
