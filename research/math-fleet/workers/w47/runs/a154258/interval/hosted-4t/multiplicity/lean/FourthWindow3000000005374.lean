import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000000005374
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 3 => 923653
    | 6 => 47
    | 12 => 3
    | 15 => 113
    | 18 => 61
    | 24 => 3
    | 27 => 73
    | 30 => 1429
    | _ => 1
  | 3 => fun j => match j with
    | 4 => 29
    | 5 => 1399
    | 7 => 89
    | 10 => 29
    | 11 => 197
    | 13 => 37
    | 14 => 101
    | 16 => 83
    | 22 => 71
    | 23 => 43
    | 25 => 37
    | 28 => 22483
    | 29 => 89
    | 31 => 83
    | _ => 1
  | 4 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 36677
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 5 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 12 => 317
    | 15 => 17729
    | 21 => 149
    | 24 => 5
    | 27 => 5
    | 30 => 43
    | _ => 1
  | 6 => fun j => match j with
    | 2 => 5
    | 4 => 6329
    | 5 => 5659
    | 7 => 13
    | 8 => 5
    | 10 => 17
    | 11 => 5
    | 13 => 179
    | 14 => 13
    | 16 => 7
    | 17 => 11813
    | 19 => 5
    | 20 => 2903
    | 22 => 5
    | 25 => 17
    | 26 => 17
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 7 => fun j => match j with
    | 3 => 6329
    | 6 => 23
    | 9 => 5
    | 12 => 3
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 109
    | 30 => 23
    | _ => 1
  | 8 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 151
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 31
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 9 => fun j => match j with
    | 2 => 463
    | 4 => 3
    | 5 => 5
    | 7 => 13
    | 8 => 3
    | 10 => 5
    | 13 => 103
    | 14 => 13
    | 16 => 3
    | 17 => 73
    | 19 => 2129
    | 20 => 3
    | 22 => 29
    | 23 => 397
    | 25 => 5
    | 26 => 41
    | 28 => 3
    | 31 => 167
    | _ => 1
  | 10 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 79
    | 12 => 3
    | 15 => 683
    | 18 => 229
    | 21 => 4283
    | 24 => 3
    | 27 => 5
    | _ => 1
  | 11 => fun j => match j with
    | 3 => 4691
    | 6 => 907
    | 9 => 83
    | 15 => 5
    | 18 => 29
    | 24 => 29
    | 30 => 5
    | _ => 1
  | 12 => fun j => match j with
    | 2 => 3
    | 4 => 907
    | 5 => 3
    | 7 => 3
    | 8 => 17
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 43
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 17
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 13 => fun j => match j with
    | 6 => 12641
    | 9 => 5
    | 12 => 5
    | 15 => 31
    | 18 => 5
    | 21 => 5
    | 24 => 13
    | 27 => 227
    | _ => 1
  | 14 => fun j => match j with
    | 3 => 17
    | 6 => 47
    | 9 => 41
    | 12 => 7
    | 15 => 17
    | 18 => 53
    | 21 => 17
    | 27 => 157279
    | 30 => 71
    | _ => 1
  | 15 => fun j => match j with
    | 4 => 3
    | 5 => 6841
    | 7 => 5
    | 8 => 3
    | 10 => 13
    | 11 => 97
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 20 => 3
    | 22 => 17
    | 23 => 5
    | 25 => 18797
    | 26 => 5
    | 28 => 3
    | 29 => 137
    | 31 => 113567
    | _ => 1
  | 16 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 11
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 13
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 17 => fun j => match j with
    | 3 => 2819
    | 9 => 13907
    | 12 => 3
    | 15 => 31
    | 18 => 29
    | 24 => 3
    | 30 => 83
    | _ => 1
  | 18 => fun j => match j with
    | 2 => 28759
    | 4 => 3
    | 5 => 5
    | 7 => 13907
    | 8 => 3
    | 10 => 5
    | 11 => 367
    | 14 => 173
    | 16 => 3
    | 17 => 11933
    | 19 => 3631
    | 20 => 3
    | 22 => 523
    | 23 => 599
    | 25 => 5
    | 26 => 353
    | 28 => 3
    | _ => 1
  | 19 => fun j => match j with
    | 6 => 29
    | 9 => 227
    | 12 => 23
    | 15 => 109
    | 21 => 13
    | 24 => 37
    | 27 => 10789
    | 30 => 10889
    | _ => 1
  | 20 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 5
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 21 => fun j => match j with
    | 2 => 3299
    | 4 => 17
    | 8 => 1697
    | 10 => 647
    | 13 => 983
    | 14 => 17
    | 16 => 569
    | 17 => 2687
    | 19 => 1789
    | 22 => 17
    | 23 => 103
    | 26 => 1399
    | 29 => 1047533
    | _ => 1
  | 22 => fun j => match j with
    | 3 => 269
    | 15 => 9859
    | 18 => 271
    | 21 => 211
    | 24 => 7
    | 27 => 40583
    | 30 => 1227131
    | _ => 1
  | 23 => fun j => match j with
    | 3 => 137
    | 6 => 29
    | 9 => 1451
    | 12 => 3
    | 15 => 759463
    | 18 => 2293
    | 21 => 719
    | 24 => 3
    | 27 => 44249
    | 30 => 277
    | _ => 1
  | 24 => fun j => match j with
    | 2 => 3
    | 4 => 67
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 17 => 3
    | 19 => 3
    | 20 => 2441
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 25 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 59
    | 12 => 3
    | 15 => 1439
    | 18 => 29
    | 21 => 113
    | 24 => 3
    | 27 => 5
    | 30 => 173
    | _ => 1
  | 26 => fun j => match j with
    | 6 => 1061
    | 9 => 5
    | 12 => 3
    | 15 => 557
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 19
    | 30 => 89
    | _ => 1
  | 27 => fun j => match j with
    | 2 => 5
    | 5 => 43
    | 7 => 613
    | 8 => 5
    | 10 => 62819
    | 11 => 5
    | 13 => 61
    | 14 => 61
    | 16 => 61
    | 17 => 61
    | 19 => 5
    | 20 => 4937
    | 22 => 5
    | 26 => 1453919
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 28 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 61
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 89
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 29 => fun j => match j with
    | 6 => 2531
    | 9 => 37
    | 12 => 23
    | 15 => 5
    | 21 => 599
    | 24 => 41
    | 27 => 9277
    | 30 => 5
    | _ => 1
  | 30 => fun j => match j with
    | 4 => 5
    | 7 => 5
    | 10 => 37
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 7
    | 22 => 1595417
    | 23 => 5
    | 25 => 52289
    | 26 => 5
    | 28 => 7
    | 29 => 151
    | 31 => 59
    | _ => 1
  | 31 => fun j => match j with
    | 6 => 41
    | 12 => 3
    | 15 => 5
    | 18 => 29
    | 24 => 3
    | 27 => 53
    | 30 => 5
    | _ => 1
  | 32 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 10859
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 47
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 33 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 827
    | 8 => 3
    | 10 => 47
    | 11 => 5
    | 13 => 61
    | 14 => 61
    | 16 => 3
    | 17 => 61
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 53
    | 26 => 47
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 34 => fun j => match j with
    | 3 => 2969
    | 6 => 47
    | 9 => 37
    | 12 => 3
    | 15 => 61
    | 18 => 19
    | 21 => 13
    | 24 => 3
    | 30 => 61
    | _ => 1
  | 35 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 107
    | 12 => 43
    | 15 => 10427
    | 18 => 53
    | 21 => 755861
    | 24 => 5
    | 27 => 5
    | 30 => 229
    | _ => 1
  | 36 => fun j => match j with
    | 2 => 3
    | 4 => 1149361
    | 5 => 3
    | 7 => 3
    | 8 => 11
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 53
    | 17 => 3
    | 19 => 3
    | 20 => 151
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 11
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 37 => fun j => match j with
    | 3 => 661
    | 6 => 29
    | 9 => 107
    | 18 => 389
    | 21 => 13
    | 24 => 2539
    | 27 => 107
    | 30 => 23021
    | _ => 1
  | 38 => fun j => match j with
    | 6 => 31
    | 9 => 107
    | 12 => 1709
    | 15 => 5
    | 21 => 83
    | 24 => 7
    | 27 => 107
    | 30 => 5
    | _ => 1
  | 39 => fun j => match j with
    | 2 => 12143
    | 4 => 3
    | 7 => 331
    | 8 => 3
    | 10 => 29
    | 16 => 3
    | 19 => 24943
    | 20 => 3
    | 25 => 2221
    | 28 => 3
    | 31 => 4549
    | _ => 1
  | 40 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 7129
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 5
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 41 => fun j => match j with
    | 3 => 6659
    | 6 => 23
    | 9 => 103
    | 12 => 3
    | 15 => 43
    | 18 => 13
    | 24 => 3
    | 30 => 23
    | _ => 1
  | 42 => fun j => match j with
    | 4 => 3
    | 5 => 473951
    | 7 => 17
    | 8 => 3
    | 10 => 17
    | 11 => 17
    | 16 => 3
    | 20 => 3
    | 25 => 17
    | 26 => 17
    | 28 => 3
    | 29 => 17
    | 31 => 907
    | _ => 1
  | 43 => fun j => match j with
    | 6 => 12101
    | 9 => 20261
    | 15 => 31
    | 18 => 13
    | 24 => 13
    | _ => 1
  | 44 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 13
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 45 => fun j => match j with
    | 4 => 5
    | 5 => 37
    | 7 => 5
    | 8 => 210169
    | 10 => 29
    | 11 => 59
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 181
    | 20 => 133831
    | 22 => 523
    | 23 => 5
    | 25 => 26003
    | 26 => 5
    | 28 => 653
    | 31 => 20899
    | _ => 1
  | 46 => fun j => match j with
    | 3 => 149
    | 6 => 47
    | 9 => 5
    | 12 => 5
    | 18 => 5
    | 21 => 5
    | 24 => 305479
    | 27 => 389
    | 30 => 173
    | _ => 1
  | 47 => fun j => match j with
    | 3 => 276499
    | 6 => 29
    | 9 => 5
    | 12 => 3
    | 15 => 31
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 101
    | 30 => 263
    | _ => 1
  | 48 => fun j => match j with
    | 2 => 3
    | 5 => 3
    | 7 => 3
    | 8 => 17
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 248137
    | 17 => 3
    | 19 => 3
    | 20 => 312029
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 17
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 49 => fun j => match j with
    | 3 => 60703
    | 6 => 37
    | 9 => 71
    | 12 => 3
    | 15 => 5
    | 18 => 353
    | 21 => 193
    | 24 => 3
    | 27 => 83
    | 30 => 5
    | _ => 1
  | 50 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 187303
    | 12 => 3
    | 15 => 17
    | 21 => 17
    | 24 => 3
    | 27 => 5
    | _ => 1
  | 51 => fun j => match j with
    | 4 => 17
    | 5 => 5
    | 7 => 257
    | 8 => 29
    | 10 => 5
    | 11 => 71
    | 13 => 9539
    | 14 => 17
    | 16 => 41
    | 17 => 113
    | 20 => 5
    | 22 => 17
    | 25 => 5
    | 26 => 50221
    | 29 => 613
    | 31 => 37339
    | _ => 1
  | 52 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 55249
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 50221
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 53 => fun j => match j with
    | 3 => 9833
    | 9 => 5
    | 12 => 5
    | 18 => 5
    | 21 => 5
    | 24 => 29
    | 27 => 101
    | 30 => 191
    | _ => 1
  | 54 => fun j => match j with
    | 4 => 13
    | 5 => 71
    | 8 => 7
    | 10 => 13
    | 11 => 41
    | 13 => 226487
    | 16 => 7
    | 17 => 228923
    | 19 => 37
    | 22 => 563
    | 23 => 983
    | 25 => 101
    | 26 => 59
    | 28 => 641
    | 29 => 41
    | 31 => 41
    | _ => 1
  | 55 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 317
    | 12 => 3
    | 15 => 313
    | 18 => 23
    | 24 => 3
    | 27 => 5
    | 30 => 23
    | _ => 1
  | 56 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 11
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 149
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 57 => fun j => match j with
    | 4 => 3
    | 7 => 67
    | 8 => 3
    | 10 => 463
    | 11 => 239
    | 14 => 17
    | 16 => 3
    | 17 => 2677
    | 19 => 850033
    | 20 => 3
    | 22 => 17
    | 28 => 3
    | 31 => 491
    | _ => 1
  | 58 => fun j => match j with
    | 3 => 73
    | 6 => 97
    | 9 => 367531
    | 12 => 3
    | 15 => 5
    | 24 => 3
    | 30 => 5
    | _ => 1
  | 59 => fun j => match j with
    | 3 => 50111
    | 6 => 22861
    | 9 => 2371
    | 12 => 61
    | 15 => 151
    | 18 => 29
    | 21 => 10267
    | 24 => 29
    | 27 => 1303
    | 30 => 43201
    | _ => 1
  | 60 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 4457
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 43201
    | 29 => 3
    | _ => 1
  | 61 => fun j => match j with
    | 3 => 128833
    | 6 => 29
    | 12 => 61
    | 15 => 1069
    | 18 => 61
    | 24 => 1283
    | 27 => 10639
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000000005374,[3000000005371,3000000005137,3000000004931,3000000004763,3000000004217,3000000004213,3000000003713,3000000001189,2999999997419,2999999994403,2999999994259,2999999987599,2999999986507,2999999984549,2999999977873,2999999966927,2999999948501,2999999883977,2999999808947,2999999633261,2999999491141,2999999173333,2999999173309,2999999172893,2999999165413,2999998984837,2999998659101,2999998657949,2999997454963,2999996480627,2999993328313,2999993324137,2999992814089,2999982524611,2999982524003,2999981692573,2999975826821,2999975475457,2999960917201,2999954240149,2999954240147,2999954229203,2999936759363,2999936751467,2999936705099,2999936617259,2999934208979,2999880190457,2999880190369,2999880188861,2999878844189,2999732091077,2999732036789,2999731948949,2999729540669,2999714610317,2999623079867,2999566510933,2999566490201,2999446696021,2999418411557,2999178781717,2999178585307,2999115535739,2998910867429,2998865102203,2998163321371,2997850013573,2995192478389,2994371243803,2994371058331,2994367730171,2987407059293,2985263744923,2985200498939,2979634994299,2979617513539,2978813770651,2961419974561,2961419973053,2961414271763,2961254394509,2960986480213,2946683714137,2946683342101,2913732434101,2913732433933,2913732291973,2913686668877,2898996162707,2878631162579,2860296328013,2735568540899,2735568538349,2735505294947,2734433637763,2634564709211,2634564709187,2634564654923,2633743485563,2628935958587,2619828448763,2408706598439,2408593460579,2370133244771,2307709443719,2307709443541,2307275949337,2295123174749,1451945484229,1187559782429,1187559774067,495269222257,495149408497],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000000005374 p) : p∈[3000000005371,3000000005137,3000000004931,3000000004763,3000000004217,3000000004213,3000000003713,3000000001189,2999999997419,2999999994403,2999999994259,2999999987599,2999999986507,2999999984549,2999999977873,2999999966927,2999999948501,2999999883977,2999999808947,2999999633261,2999999491141,2999999173333,2999999173309,2999999172893,2999999165413,2999998984837,2999998659101,2999998657949,2999997454963,2999996480627,2999993328313,2999993324137,2999992814089,2999982524611,2999982524003,2999981692573,2999975826821,2999975475457,2999960917201,2999954240149,2999954240147,2999954229203,2999936759363,2999936751467,2999936705099,2999936617259,2999934208979,2999880190457,2999880190369,2999880188861,2999878844189,2999732091077,2999732036789,2999731948949,2999729540669,2999714610317,2999623079867,2999566510933,2999566490201,2999446696021,2999418411557,2999178781717,2999178585307,2999115535739,2998910867429,2998865102203,2998163321371,2997850013573,2995192478389,2994371243803,2994371058331,2994367730171,2987407059293,2985263744923,2985200498939,2979634994299,2979617513539,2978813770651,2961419974561,2961419973053,2961414271763,2961254394509,2960986480213,2946683714137,2946683342101,2913732434101,2913732433933,2913732291973,2913686668877,2898996162707,2878631162579,2860296328013,2735568540899,2735568538349,2735505294947,2734433637763,2634564709211,2634564709187,2634564654923,2633743485563,2628935958587,2619828448763,2408706598439,2408593460579,2370133244771,2307709443719,2307709443541,2307275949337,2295123174749,1451945484229,1187559782429,1187559774067,495269222257,495149408497] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000000005371 : RepresentsWith 3000000005374 3000000005371 := by
  refine ⟨prime_3000000005371,by decide +kernel,3,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000005371+(fibPair 3).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000005137 : RepresentsWith 3000000005374 3000000005137 := by
  refine ⟨prime_3000000005137,by decide +kernel,13,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000005137+(fibPair 13).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000004931 : RepresentsWith 3000000005374 3000000004931 := by
  refine ⟨prime_3000000004931,by decide +kernel,3,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000004931+(fibPair 3).1+(fibPair 8).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000004763 : RepresentsWith 3000000005374 3000000004763 := by
  refine ⟨prime_3000000004763,by decide +kernel,15,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 15).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000004763+(fibPair 15).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000004217 : RepresentsWith 3000000005374 3000000004217 := by
  refine ⟨prime_3000000004217,by decide +kernel,2,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000004217+(fibPair 2).1+(fibPair 9).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000004213 : RepresentsWith 3000000005374 3000000004213 := by
  refine ⟨prime_3000000004213,by decide +kernel,5,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000004213+(fibPair 5).1+(fibPair 9).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000003713 : RepresentsWith 3000000005374 3000000003713 := by
  refine ⟨prime_3000000003713,by decide +kernel,17,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000003713+(fibPair 17).1+(fibPair 6).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000001189 : RepresentsWith 3000000005374 3000000001189 := by
  refine ⟨prime_3000000001189,by decide +kernel,19,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000001189+(fibPair 19).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999997419 : RepresentsWith 3000000005374 2999999997419 := by
  refine ⟨prime_2999999997419,by decide +kernel,9,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 9).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999997419+(fibPair 9).1+(fibPair 11).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999994403 : RepresentsWith 3000000005374 2999999994403 := by
  refine ⟨prime_2999999994403,by decide +kernel,21,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999994403+(fibPair 21).1+(fibPair 5).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999994259 : RepresentsWith 3000000005374 2999999994259 := by
  refine ⟨prime_2999999994259,by decide +kernel,21,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999994259+(fibPair 21).1+(fibPair 7).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999987599 : RepresentsWith 3000000005374 2999999987599 := by
  refine ⟨prime_2999999987599,by decide +kernel,22,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999987599+(fibPair 22).1+(fibPair 6).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999986507 : RepresentsWith 3000000005374 2999999986507 := by
  refine ⟨prime_2999999986507,by decide +kernel,22,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999986507+(fibPair 22).1+(fibPair 9).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999984549 : RepresentsWith 3000000005374 2999999984549 := by
  refine ⟨prime_2999999984549,by decide +kernel,11,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999984549+(fibPair 11).1+(fibPair 12).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999977873 : RepresentsWith 3000000005374 2999999977873 := by
  refine ⟨prime_2999999977873,by decide +kernel,20,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 20).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999977873+(fibPair 20).1+(fibPair 12).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999966927 : RepresentsWith 3000000005374 2999999966927 := by
  refine ⟨prime_2999999966927,by decide +kernel,22,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999966927+(fibPair 22).1+(fibPair 12).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999948501 : RepresentsWith 3000000005374 2999999948501 := by
  refine ⟨prime_2999999948501,by decide +kernel,18,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999948501+(fibPair 18).1+(fibPair 13).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999883977 : RepresentsWith 3000000005374 2999999883977 := by
  refine ⟨prime_2999999883977,by decide +kernel,26,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999883977+(fibPair 26).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999808947 : RepresentsWith 3000000005374 2999999808947 := by
  refine ⟨prime_2999999808947,by decide +kernel,27,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999808947+(fibPair 27).1+(fibPair 4).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999633261 : RepresentsWith 3000000005374 2999999633261 := by
  refine ⟨prime_2999999633261,by decide +kernel,7,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999633261+(fibPair 7).1+(fibPair 15).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999491141 : RepresentsWith 3000000005374 2999999491141 := by
  refine ⟨prime_2999999491141,by decide +kernel,29,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999491141+(fibPair 29).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999173333 : RepresentsWith 3000000005374 2999999173333 := by
  refine ⟨prime_2999999173333,by decide +kernel,30,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999173333+(fibPair 30).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999173309 : RepresentsWith 3000000005374 2999999173309 := by
  refine ⟨prime_2999999173309,by decide +kernel,30,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999173309+(fibPair 30).1+(fibPair 5).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999172893 : RepresentsWith 3000000005374 2999999172893 := by
  refine ⟨prime_2999999172893,by decide +kernel,30,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999172893+(fibPair 30).1+(fibPair 8).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999165413 : RepresentsWith 3000000005374 2999999165413 := by
  refine ⟨prime_2999999165413,by decide +kernel,30,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999165413+(fibPair 30).1+(fibPair 11).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999998984837 : RepresentsWith 3000000005374 2999998984837 := by
  refine ⟨prime_2999998984837,by decide +kernel,24,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 24).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999998984837+(fibPair 24).1+(fibPair 16).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999998659101 : RepresentsWith 3000000005374 2999998659101 := by
  refine ⟨prime_2999998659101,by decide +kernel,31,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999998659101+(fibPair 31).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999998657949 : RepresentsWith 3000000005374 2999998657949 := by
  refine ⟨prime_2999998657949,by decide +kernel,31,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999998657949+(fibPair 31).1+(fibPair 9).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999997454963 : RepresentsWith 3000000005374 2999997454963 := by
  refine ⟨prime_2999997454963,by decide +kernel,3,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999997454963+(fibPair 3).1+(fibPair 17).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999996480627 : RepresentsWith 3000000005374 2999996480627 := by
  refine ⟨prime_2999996480627,by decide +kernel,33,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999996480627+(fibPair 33).1+(fibPair 7).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999993328313 : RepresentsWith 3000000005374 2999993328313 := by
  refine ⟨prime_2999993328313,by decide +kernel,5,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999993328313+(fibPair 5).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999993324137 : RepresentsWith 3000000005374 2999993324137 := by
  refine ⟨prime_2999993324137,by decide +kernel,19,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999993324137+(fibPair 19).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999992814089 : RepresentsWith 3000000005374 2999992814089 := by
  refine ⟨prime_2999992814089,by decide +kernel,29,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999992814089+(fibPair 29).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982524611 : RepresentsWith 3000000005374 2999982524611 := by
  refine ⟨prime_2999982524611,by decide +kernel,3,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982524611+(fibPair 3).1+(fibPair 19).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982524003 : RepresentsWith 3000000005374 2999982524003 := by
  refine ⟨prime_2999982524003,by decide +kernel,15,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 15).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982524003+(fibPair 15).1+(fibPair 19).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999981692573 : RepresentsWith 3000000005374 2999981692573 := by
  refine ⟨prime_2999981692573,by decide +kernel,30,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999981692573+(fibPair 30).1+(fibPair 19).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999975826821 : RepresentsWith 3000000005374 2999975826821 := by
  refine ⟨prime_2999975826821,by decide +kernel,37,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999975826821+(fibPair 37).1+(fibPair 12).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999975475457 : RepresentsWith 3000000005374 2999975475457 := by
  refine ⟨prime_2999975475457,by decide +kernel,37,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999975475457+(fibPair 37).1+(fibPair 15).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999960917201 : RepresentsWith 3000000005374 2999960917201 := by
  refine ⟨prime_2999960917201,by decide +kernel,38,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999960917201+(fibPair 38).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999954240149 : RepresentsWith 3000000005374 2999954240149 := by
  refine ⟨prime_2999954240149,by decide +kernel,38,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999954240149+(fibPair 38).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999954240147 : RepresentsWith 3000000005374 2999954240147 := by
  refine ⟨prime_2999954240147,by decide +kernel,3,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999954240147+(fibPair 3).1+(fibPair 20).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999954229203 : RepresentsWith 3000000005374 2999954229203 := by
  refine ⟨prime_2999954229203,by decide +kernel,21,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999954229203+(fibPair 21).1+(fibPair 20).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999936759363 : RepresentsWith 3000000005374 2999936759363 := by
  refine ⟨prime_2999936759363,by decide +kernel,39,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999936759363+(fibPair 39).1+(fibPair 5).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999936751467 : RepresentsWith 3000000005374 2999936751467 := by
  refine ⟨prime_2999936751467,by decide +kernel,39,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999936751467+(fibPair 39).1+(fibPair 11).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999936705099 : RepresentsWith 3000000005374 2999936705099 := by
  refine ⟨prime_2999936705099,by decide +kernel,39,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999936705099+(fibPair 39).1+(fibPair 13).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999936617259 : RepresentsWith 3000000005374 2999936617259 := by
  refine ⟨prime_2999936617259,by decide +kernel,39,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999936617259+(fibPair 39).1+(fibPair 14).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999934208979 : RepresentsWith 3000000005374 2999934208979 := by
  refine ⟨prime_2999934208979,by decide +kernel,39,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999934208979+(fibPair 39).1+(fibPair 17).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999880190457 : RepresentsWith 3000000005374 2999880190457 := by
  refine ⟨prime_2999880190457,by decide +kernel,2,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999880190457+(fibPair 2).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999880190369 : RepresentsWith 3000000005374 2999880190369 := by
  refine ⟨prime_2999880190369,by decide +kernel,11,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999880190369+(fibPair 11).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999880188861 : RepresentsWith 3000000005374 2999880188861 := by
  refine ⟨prime_2999880188861,by decide +kernel,17,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999880188861+(fibPair 17).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999878844189 : RepresentsWith 3000000005374 2999878844189 := by
  refine ⟨prime_2999878844189,by decide +kernel,31,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999878844189+(fibPair 31).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999732091077 : RepresentsWith 3000000005374 2999732091077 := by
  refine ⟨prime_2999732091077,by decide +kernel,42,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999732091077+(fibPair 42).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999732036789 : RepresentsWith 3000000005374 2999732036789 := by
  refine ⟨prime_2999732036789,by decide +kernel,42,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999732036789+(fibPair 42).1+(fibPair 13).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999731948949 : RepresentsWith 3000000005374 2999731948949 := by
  refine ⟨prime_2999731948949,by decide +kernel,42,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999731948949+(fibPair 42).1+(fibPair 14).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999729540669 : RepresentsWith 3000000005374 2999729540669 := by
  refine ⟨prime_2999729540669,by decide +kernel,42,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999729540669+(fibPair 42).1+(fibPair 17).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999714610317 : RepresentsWith 3000000005374 2999714610317 := by
  refine ⟨prime_2999714610317,by decide +kernel,42,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999714610317+(fibPair 42).1+(fibPair 19).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999623079867 : RepresentsWith 3000000005374 2999623079867 := by
  refine ⟨prime_2999623079867,by decide +kernel,39,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999623079867+(fibPair 39).1+(fibPair 22).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566510933 : RepresentsWith 3000000005374 2999566510933 := by
  refine ⟨prime_2999566510933,by decide +kernel,43,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566510933+(fibPair 43).1+(fibPair 3).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566490201 : RepresentsWith 3000000005374 2999566490201 := by
  refine ⟨prime_2999566490201,by decide +kernel,43,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566490201+(fibPair 43).1+(fibPair 12).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999446696021 : RepresentsWith 3000000005374 2999446696021 := by
  refine ⟨prime_2999446696021,by decide +kernel,43,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999446696021+(fibPair 43).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999418411557 : RepresentsWith 3000000005374 2999418411557 := by
  refine ⟨prime_2999418411557,by decide +kernel,42,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999418411557+(fibPair 42).1+(fibPair 22).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999178781717 : RepresentsWith 3000000005374 2999178781717 := by
  refine ⟨prime_2999178781717,by decide +kernel,6,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999178781717+(fibPair 6).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999178585307 : RepresentsWith 3000000005374 2999178585307 := by
  refine ⟨prime_2999178585307,by decide +kernel,27,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999178585307+(fibPair 27).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999115535739 : RepresentsWith 3000000005374 2999115535739 := by
  refine ⟨prime_2999115535739,by decide +kernel,39,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999115535739+(fibPair 39).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998910867429 : RepresentsWith 3000000005374 2998910867429 := by
  refine ⟨prime_2998910867429,by decide +kernel,42,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998910867429+(fibPair 42).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998865102203 : RepresentsWith 3000000005374 2998865102203 := by
  refine ⟨prime_2998865102203,by decide +kernel,45,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998865102203+(fibPair 45).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998163321371 : RepresentsWith 3000000005374 2998163321371 := by
  refine ⟨prime_2998163321371,by decide +kernel,46,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998163321371+(fibPair 46).1+(fibPair 15).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997850013573 : RepresentsWith 3000000005374 2997850013573 := by
  refine ⟨prime_2997850013573,by decide +kernel,14,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997850013573+(fibPair 14).1+(fibPair 24).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2995192478389 : RepresentsWith 3000000005374 2995192478389 := by
  refine ⟨prime_2995192478389,by decide +kernel,48,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 48).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2995192478389+(fibPair 48).1+(fibPair 4).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994371243803 : RepresentsWith 3000000005374 2994371243803 := by
  refine ⟨prime_2994371243803,by decide +kernel,21,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994371243803+(fibPair 21).1+(fibPair 25).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994371058331 : RepresentsWith 3000000005374 2994371058331 := by
  refine ⟨prime_2994371058331,by decide +kernel,27,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994371058331+(fibPair 27).1+(fibPair 25).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994367730171 : RepresentsWith 3000000005374 2994367730171 := by
  refine ⟨prime_2994367730171,by decide +kernel,33,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994367730171+(fibPair 33).1+(fibPair 25).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987407059293 : RepresentsWith 3000000005374 2987407059293 := by
  refine ⟨prime_2987407059293,by decide +kernel,50,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987407059293+(fibPair 50).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985263744923 : RepresentsWith 3000000005374 2985263744923 := by
  refine ⟨prime_2985263744923,by decide +kernel,3,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985263744923+(fibPair 3).1+(fibPair 26).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985200498939 : RepresentsWith 3000000005374 2985200498939 := by
  refine ⟨prime_2985200498939,by decide +kernel,39,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985200498939+(fibPair 39).1+(fibPair 26).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2979634994299 : RepresentsWith 3000000005374 2979634994299 := by
  refine ⟨prime_2979634994299,by decide +kernel,51,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2979634994299+(fibPair 51).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2979617513539 : RepresentsWith 3000000005374 2979617513539 := by
  refine ⟨prime_2979617513539,by decide +kernel,51,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2979617513539+(fibPair 51).1+(fibPair 19).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2978813770651 : RepresentsWith 3000000005374 2978813770651 := by
  refine ⟨prime_2978813770651,by decide +kernel,51,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2978813770651+(fibPair 51).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961419974561 : RepresentsWith 3000000005374 2961419974561 := by
  refine ⟨prime_2961419974561,by decide +kernel,11,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961419974561+(fibPair 11).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961419973053 : RepresentsWith 3000000005374 2961419973053 := by
  refine ⟨prime_2961419973053,by decide +kernel,17,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961419973053+(fibPair 17).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961414271763 : RepresentsWith 3000000005374 2961414271763 := by
  refine ⟨prime_2961414271763,by decide +kernel,34,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961414271763+(fibPair 34).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961254394509 : RepresentsWith 3000000005374 2961254394509 := by
  refine ⟨prime_2961254394509,by decide +kernel,41,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961254394509+(fibPair 41).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2960986480213 : RepresentsWith 3000000005374 2960986480213 := by
  refine ⟨prime_2960986480213,by decide +kernel,43,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2960986480213+(fibPair 43).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683714137 : RepresentsWith 3000000005374 2946683714137 := by
  refine ⟨prime_2946683714137,by decide +kernel,53,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683714137+(fibPair 53).1+(fibPair 6).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683342101 : RepresentsWith 3000000005374 2946683342101 := by
  refine ⟨prime_2946683342101,by decide +kernel,53,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683342101+(fibPair 53).1+(fibPair 15).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913732434101 : RepresentsWith 3000000005374 2913732434101 := by
  refine ⟨prime_2913732434101,by decide +kernel,54,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913732434101+(fibPair 54).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913732433933 : RepresentsWith 3000000005374 2913732433933 := by
  refine ⟨prime_2913732433933,by decide +kernel,54,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913732433933+(fibPair 54).1+(fibPair 7).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913732291973 : RepresentsWith 3000000005374 2913732291973 := by
  refine ⟨prime_2913732291973,by decide +kernel,54,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913732291973+(fibPair 54).1+(fibPair 14).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913686668877 : RepresentsWith 3000000005374 2913686668877 := by
  refine ⟨prime_2913686668877,by decide +kernel,54,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913686668877+(fibPair 54).1+(fibPair 20).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898996162707 : RepresentsWith 3000000005374 2898996162707 := by
  refine ⟨prime_2898996162707,by decide +kernel,21,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898996162707+(fibPair 21).1+(fibPair 28).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2878631162579 : RepresentsWith 3000000005374 2878631162579 := by
  refine ⟨prime_2878631162579,by decide +kernel,51,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2878631162579+(fibPair 51).1+(fibPair 28).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2860296328013 : RepresentsWith 3000000005374 2860296328013 := by
  refine ⟨prime_2860296328013,by decide +kernel,55,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2860296328013+(fibPair 55).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735568540899 : RepresentsWith 3000000005374 2735568540899 := by
  refine ⟨prime_2735568540899,by decide +kernel,9,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 9).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735568540899+(fibPair 9).1+(fibPair 29).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735568538349 : RepresentsWith 3000000005374 2735568538349 := by
  refine ⟨prime_2735568538349,by decide +kernel,18,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735568538349+(fibPair 18).1+(fibPair 29).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735505294947 : RepresentsWith 3000000005374 2735505294947 := by
  refine ⟨prime_2735505294947,by decide +kernel,39,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735505294947+(fibPair 39).1+(fibPair 29).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2734433637763 : RepresentsWith 3000000005374 2734433637763 := by
  refine ⟨prime_2734433637763,by decide +kernel,45,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2734433637763+(fibPair 45).1+(fibPair 29).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2634564709211 : RepresentsWith 3000000005374 2634564709211 := by
  refine ⟨prime_2634564709211,by decide +kernel,57,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2634564709211+(fibPair 57).1+(fibPair 2).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2634564709187 : RepresentsWith 3000000005374 2634564709187 := by
  refine ⟨prime_2634564709187,by decide +kernel,57,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2634564709187+(fibPair 57).1+(fibPair 5).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2634564654923 : RepresentsWith 3000000005374 2634564654923 := by
  refine ⟨prime_2634564654923,by decide +kernel,57,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2634564654923+(fibPair 57).1+(fibPair 13).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2633743485563 : RepresentsWith 3000000005374 2633743485563 := by
  refine ⟨prime_2633743485563,by decide +kernel,57,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2633743485563+(fibPair 57).1+(fibPair 23).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2628935958587 : RepresentsWith 3000000005374 2628935958587 := by
  refine ⟨prime_2628935958587,by decide +kernel,57,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2628935958587+(fibPair 57).1+(fibPair 25).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2619828448763 : RepresentsWith 3000000005374 2619828448763 := by
  refine ⟨prime_2619828448763,by decide +kernel,57,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2619828448763+(fibPair 57).1+(fibPair 26).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408706598439 : RepresentsWith 3000000005374 2408706598439 := by
  refine ⟨prime_2408706598439,by decide +kernel,58,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408706598439+(fibPair 58).1+(fibPair 18).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408593460579 : RepresentsWith 3000000005374 2408593460579 := by
  refine ⟨prime_2408593460579,by decide +kernel,58,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408593460579+(fibPair 58).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2370133244771 : RepresentsWith 3000000005374 2370133244771 := by
  refine ⟨prime_2370133244771,by decide +kernel,58,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2370133244771+(fibPair 58).1+(fibPair 27).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307709443719 : RepresentsWith 3000000005374 2307709443719 := by
  refine ⟨prime_2307709443719,by decide +kernel,10,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307709443719+(fibPair 10).1+(fibPair 30).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307709443541 : RepresentsWith 3000000005374 2307709443541 := by
  refine ⟨prime_2307709443541,by decide +kernel,13,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307709443541+(fibPair 13).1+(fibPair 30).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307275949337 : RepresentsWith 3000000005374 2307275949337 := by
  refine ⟨prime_2307275949337,by decide +kernel,43,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307275949337+(fibPair 43).1+(fibPair 30).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2295123174749 : RepresentsWith 3000000005374 2295123174749 := by
  refine ⟨prime_2295123174749,by decide +kernel,50,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2295123174749+(fibPair 50).1+(fibPair 30).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1451945484229 : RepresentsWith 3000000005374 1451945484229 := by
  refine ⟨prime_1451945484229,by decide +kernel,60,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 60).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1451945484229+(fibPair 60).1+(fibPair 20).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187559782429 : RepresentsWith 3000000005374 1187559782429 := by
  refine ⟨prime_1187559782429,by decide +kernel,18,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187559782429+(fibPair 18).1+(fibPair 31).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187559774067 : RepresentsWith 3000000005374 1187559774067 := by
  refine ⟨prime_1187559774067,by decide +kernel,21,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187559774067+(fibPair 21).1+(fibPair 31).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495269222257 : RepresentsWith 3000000005374 495269222257 := by
  refine ⟨prime_495269222257,by decide +kernel,61,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495269222257+(fibPair 61).1+(fibPair 9).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495149408497 : RepresentsWith 3000000005374 495149408497 := by
  refine ⟨prime_495149408497,by decide +kernel,61,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495149408497+(fibPair 61).1+(fibPair 21).1^2=3000000005374 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000000005374 p ↔ p∈[3000000005371,3000000005137,3000000004931,3000000004763,3000000004217,3000000004213,3000000003713,3000000001189,2999999997419,2999999994403,2999999994259,2999999987599,2999999986507,2999999984549,2999999977873,2999999966927,2999999948501,2999999883977,2999999808947,2999999633261,2999999491141,2999999173333,2999999173309,2999999172893,2999999165413,2999998984837,2999998659101,2999998657949,2999997454963,2999996480627,2999993328313,2999993324137,2999992814089,2999982524611,2999982524003,2999981692573,2999975826821,2999975475457,2999960917201,2999954240149,2999954240147,2999954229203,2999936759363,2999936751467,2999936705099,2999936617259,2999934208979,2999880190457,2999880190369,2999880188861,2999878844189,2999732091077,2999732036789,2999731948949,2999729540669,2999714610317,2999623079867,2999566510933,2999566490201,2999446696021,2999418411557,2999178781717,2999178585307,2999115535739,2998910867429,2998865102203,2998163321371,2997850013573,2995192478389,2994371243803,2994371058331,2994367730171,2987407059293,2985263744923,2985200498939,2979634994299,2979617513539,2978813770651,2961419974561,2961419973053,2961414271763,2961254394509,2960986480213,2946683714137,2946683342101,2913732434101,2913732433933,2913732291973,2913686668877,2898996162707,2878631162579,2860296328013,2735568540899,2735568538349,2735505294947,2734433637763,2634564709211,2634564709187,2634564654923,2633743485563,2628935958587,2619828448763,2408706598439,2408593460579,2370133244771,2307709443719,2307709443541,2307275949337,2295123174749,1451945484229,1187559782429,1187559774067,495269222257,495149408497] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000000005371
    · exact witness_3000000005137
    · exact witness_3000000004931
    · exact witness_3000000004763
    · exact witness_3000000004217
    · exact witness_3000000004213
    · exact witness_3000000003713
    · exact witness_3000000001189
    · exact witness_2999999997419
    · exact witness_2999999994403
    · exact witness_2999999994259
    · exact witness_2999999987599
    · exact witness_2999999986507
    · exact witness_2999999984549
    · exact witness_2999999977873
    · exact witness_2999999966927
    · exact witness_2999999948501
    · exact witness_2999999883977
    · exact witness_2999999808947
    · exact witness_2999999633261
    · exact witness_2999999491141
    · exact witness_2999999173333
    · exact witness_2999999173309
    · exact witness_2999999172893
    · exact witness_2999999165413
    · exact witness_2999998984837
    · exact witness_2999998659101
    · exact witness_2999998657949
    · exact witness_2999997454963
    · exact witness_2999996480627
    · exact witness_2999993328313
    · exact witness_2999993324137
    · exact witness_2999992814089
    · exact witness_2999982524611
    · exact witness_2999982524003
    · exact witness_2999981692573
    · exact witness_2999975826821
    · exact witness_2999975475457
    · exact witness_2999960917201
    · exact witness_2999954240149
    · exact witness_2999954240147
    · exact witness_2999954229203
    · exact witness_2999936759363
    · exact witness_2999936751467
    · exact witness_2999936705099
    · exact witness_2999936617259
    · exact witness_2999934208979
    · exact witness_2999880190457
    · exact witness_2999880190369
    · exact witness_2999880188861
    · exact witness_2999878844189
    · exact witness_2999732091077
    · exact witness_2999732036789
    · exact witness_2999731948949
    · exact witness_2999729540669
    · exact witness_2999714610317
    · exact witness_2999623079867
    · exact witness_2999566510933
    · exact witness_2999566490201
    · exact witness_2999446696021
    · exact witness_2999418411557
    · exact witness_2999178781717
    · exact witness_2999178585307
    · exact witness_2999115535739
    · exact witness_2998910867429
    · exact witness_2998865102203
    · exact witness_2998163321371
    · exact witness_2997850013573
    · exact witness_2995192478389
    · exact witness_2994371243803
    · exact witness_2994371058331
    · exact witness_2994367730171
    · exact witness_2987407059293
    · exact witness_2985263744923
    · exact witness_2985200498939
    · exact witness_2979634994299
    · exact witness_2979617513539
    · exact witness_2978813770651
    · exact witness_2961419974561
    · exact witness_2961419973053
    · exact witness_2961414271763
    · exact witness_2961254394509
    · exact witness_2960986480213
    · exact witness_2946683714137
    · exact witness_2946683342101
    · exact witness_2913732434101
    · exact witness_2913732433933
    · exact witness_2913732291973
    · exact witness_2913686668877
    · exact witness_2898996162707
    · exact witness_2878631162579
    · exact witness_2860296328013
    · exact witness_2735568540899
    · exact witness_2735568538349
    · exact witness_2735505294947
    · exact witness_2734433637763
    · exact witness_2634564709211
    · exact witness_2634564709187
    · exact witness_2634564654923
    · exact witness_2633743485563
    · exact witness_2628935958587
    · exact witness_2619828448763
    · exact witness_2408706598439
    · exact witness_2408593460579
    · exact witness_2370133244771
    · exact witness_2307709443719
    · exact witness_2307709443541
    · exact witness_2307275949337
    · exact witness_2295123174749
    · exact witness_1451945484229
    · exact witness_1187559782429
    · exact witness_1187559774067
    · exact witness_495269222257
    · exact witness_495149408497

theorem count_distinct : ([3000000005371,3000000005137,3000000004931,3000000004763,3000000004217,3000000004213,3000000003713,3000000001189,2999999997419,2999999994403,2999999994259,2999999987599,2999999986507,2999999984549,2999999977873,2999999966927,2999999948501,2999999883977,2999999808947,2999999633261,2999999491141,2999999173333,2999999173309,2999999172893,2999999165413,2999998984837,2999998659101,2999998657949,2999997454963,2999996480627,2999993328313,2999993324137,2999992814089,2999982524611,2999982524003,2999981692573,2999975826821,2999975475457,2999960917201,2999954240149,2999954240147,2999954229203,2999936759363,2999936751467,2999936705099,2999936617259,2999934208979,2999880190457,2999880190369,2999880188861,2999878844189,2999732091077,2999732036789,2999731948949,2999729540669,2999714610317,2999623079867,2999566510933,2999566490201,2999446696021,2999418411557,2999178781717,2999178585307,2999115535739,2998910867429,2998865102203,2998163321371,2997850013573,2995192478389,2994371243803,2994371058331,2994367730171,2987407059293,2985263744923,2985200498939,2979634994299,2979617513539,2978813770651,2961419974561,2961419973053,2961414271763,2961254394509,2960986480213,2946683714137,2946683342101,2913732434101,2913732433933,2913732291973,2913686668877,2898996162707,2878631162579,2860296328013,2735568540899,2735568538349,2735505294947,2734433637763,2634564709211,2634564709187,2634564654923,2633743485563,2628935958587,2619828448763,2408706598439,2408593460579,2370133244771,2307709443719,2307709443541,2307275949337,2295123174749,1451945484229,1187559782429,1187559774067,495269222257,495149408497] : List ℕ).Nodup ∧ ([3000000005371,3000000005137,3000000004931,3000000004763,3000000004217,3000000004213,3000000003713,3000000001189,2999999997419,2999999994403,2999999994259,2999999987599,2999999986507,2999999984549,2999999977873,2999999966927,2999999948501,2999999883977,2999999808947,2999999633261,2999999491141,2999999173333,2999999173309,2999999172893,2999999165413,2999998984837,2999998659101,2999998657949,2999997454963,2999996480627,2999993328313,2999993324137,2999992814089,2999982524611,2999982524003,2999981692573,2999975826821,2999975475457,2999960917201,2999954240149,2999954240147,2999954229203,2999936759363,2999936751467,2999936705099,2999936617259,2999934208979,2999880190457,2999880190369,2999880188861,2999878844189,2999732091077,2999732036789,2999731948949,2999729540669,2999714610317,2999623079867,2999566510933,2999566490201,2999446696021,2999418411557,2999178781717,2999178585307,2999115535739,2998910867429,2998865102203,2998163321371,2997850013573,2995192478389,2994371243803,2994371058331,2994367730171,2987407059293,2985263744923,2985200498939,2979634994299,2979617513539,2978813770651,2961419974561,2961419973053,2961414271763,2961254394509,2960986480213,2946683714137,2946683342101,2913732434101,2913732433933,2913732291973,2913686668877,2898996162707,2878631162579,2860296328013,2735568540899,2735568538349,2735505294947,2734433637763,2634564709211,2634564709187,2634564654923,2633743485563,2628935958587,2619828448763,2408706598439,2408593460579,2370133244771,2307709443719,2307709443541,2307275949337,2295123174749,1451945484229,1187559782429,1187559774067,495269222257,495149408497] : List ℕ).length=114 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000000005374
