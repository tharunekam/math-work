import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000000053546
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 13
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 271
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 3 => fun j => match j with
    | 2 => 982363
    | 4 => 3
    | 5 => 7
    | 7 => 5
    | 8 => 3
    | 10 => 17
    | 11 => 7
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 7
    | 20 => 3
    | 22 => 1213
    | 23 => 5
    | 25 => 17
    | 26 => 5
    | 28 => 3
    | 29 => 7
    | 31 => 925891
    | _ => 1
  | 4 => fun j => match j with
    | 3 => 109
    | 6 => 11
    | 9 => 13
    | 12 => 445507
    | 15 => 101
    | 18 => 2029
    | 21 => 701
    | 24 => 11
    | 27 => 2003
    | 30 => 947483
    | _ => 1
  | 5 => fun j => match j with
    | 3 => 4549
    | 6 => 7
    | 9 => 5
    | 12 => 3
    | 15 => 7
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 30 => 7
    | _ => 1
  | 6 => fun j => match j with
    | 2 => 4549
    | 4 => 3
    | 5 => 353
    | 7 => 11
    | 8 => 3
    | 11 => 19
    | 13 => 11
    | 14 => 71
    | 16 => 3
    | 17 => 11
    | 19 => 673247
    | 20 => 3
    | 22 => 29
    | 23 => 11
    | 25 => 19
    | 26 => 109
    | 28 => 3
    | 29 => 19
    | 31 => 43
    | _ => 1
  | 7 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 29
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 8 => fun j => match j with
    | 3 => 19
    | 9 => 53
    | 12 => 43
    | 15 => 5
    | 18 => 1229
    | 21 => 19
    | 24 => 83
    | 27 => 107
    | 30 => 5
    | _ => 1
  | 9 => fun j => match j with
    | 2 => 3
    | 4 => 29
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
    | 28 => 57163
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 10 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 11 => fun j => match j with
    | 3 => 13
    | 6 => 7
    | 9 => 7
    | 12 => 3
    | 15 => 7
    | 18 => 7
    | 24 => 3
    | 30 => 7
    | _ => 1
  | 12 => fun j => match j with
    | 2 => 13
    | 4 => 7
    | 5 => 5171
    | 8 => 2693
    | 10 => 11
    | 11 => 349
    | 13 => 13
    | 14 => 23
    | 16 => 13
    | 17 => 888493
    | 19 => 71
    | 20 => 7
    | 23 => 293
    | 25 => 10651
    | 26 => 13
    | 28 => 7
    | 29 => 13
    | 31 => 31
    | _ => 1
  | 13 => fun j => match j with
    | 3 => 7
    | 6 => 47
    | 9 => 53
    | 12 => 3
    | 15 => 709
    | 18 => 37
    | 21 => 7
    | 24 => 3
    | 27 => 7
    | 30 => 401
    | _ => 1
  | 14 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 109
    | 12 => 3
    | 15 => 197
    | 18 => 67
    | 21 => 59
    | 24 => 3
    | 27 => 5
    | 30 => 277
    | _ => 1
  | 15 => fun j => match j with
    | 2 => 3
    | 4 => 122251
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 59
    | 17 => 3
    | 19 => 3
    | 20 => 1093
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 16 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 17
    | 12 => 19
    | 18 => 17
    | 21 => 71
    | 24 => 5
    | 27 => 5
    | 30 => 19
    | _ => 1
  | 17 => fun j => match j with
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
  | 18 => fun j => match j with
    | 2 => 3
    | 4 => 12409
    | 5 => 3
    | 7 => 3
    | 8 => 3083
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 17
    | 17 => 3
    | 19 => 3
    | 20 => 17
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 1627
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 19 => fun j => match j with
    | 3 => 7
    | 6 => 43
    | 9 => 113
    | 12 => 3
    | 15 => 5
    | 18 => 29
    | 21 => 7
    | 24 => 3
    | 27 => 7
    | 30 => 5
    | _ => 1
  | 20 => fun j => match j with
    | 6 => 29
    | 9 => 5
    | 12 => 5
    | 15 => 29191
    | 18 => 5
    | 21 => 5
    | 24 => 47
    | 27 => 109
    | 30 => 389
    | _ => 1
  | 21 => fun j => match j with
    | 2 => 7
    | 4 => 3
    | 5 => 5
    | 7 => 7
    | 8 => 3
    | 10 => 5
    | 11 => 11257
    | 13 => 29
    | 14 => 7
    | 16 => 3
    | 17 => 7
    | 19 => 53
    | 20 => 3
    | 22 => 7
    | 23 => 7
    | 25 => 5
    | 26 => 7
    | 28 => 3
    | 29 => 29
    | 31 => 7
    | _ => 1
  | 22 => fun j => match j with
    | 3 => 17
    | 6 => 415631
    | 9 => 11257
    | 12 => 3
    | 15 => 5
    | 18 => 1258349
    | 21 => 17
    | 24 => 3
    | 27 => 43
    | 30 => 5
    | _ => 1
  | 23 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 95971
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 5
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 24 => fun j => match j with
    | 2 => 247999
    | 4 => 11
    | 5 => 383
    | 7 => 19
    | 8 => 97
    | 10 => 95971
    | 11 => 19
    | 13 => 443
    | 14 => 11
    | 16 => 11
    | 17 => 433
    | 19 => 487
    | 20 => 59
    | 22 => 17
    | 23 => 43
    | 25 => 19
    | 26 => 11
    | 28 => 373
    | 29 => 19
    | 31 => 708751
    | _ => 1
  | 25 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 26 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 79
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 27 => fun j => match j with
    | 2 => 7
    | 4 => 3
    | 5 => 37
    | 7 => 7
    | 8 => 3
    | 10 => 7
    | 11 => 281
    | 13 => 13
    | 14 => 7
    | 16 => 3
    | 17 => 7
    | 19 => 17
    | 20 => 3
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 3
    | 29 => 13
    | 31 => 7
    | _ => 1
  | 28 => fun j => match j with
    | 3 => 3947
    | 6 => 131
    | 9 => 107
    | 12 => 7
    | 15 => 5
    | 18 => 859
    | 21 => 457
    | 24 => 47
    | 27 => 107
    | 30 => 5
    | _ => 1
  | 29 => fun j => match j with
    | 3 => 7
    | 6 => 6883
    | 9 => 203051
    | 12 => 3
    | 15 => 13
    | 18 => 408223
    | 21 => 7
    | 24 => 3
    | 27 => 7
    | 30 => 11
    | _ => 1
  | 30 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 193
    | 7 => 313
    | 8 => 3
    | 10 => 191
    | 11 => 5
    | 13 => 13
    | 14 => 17
    | 16 => 3
    | 17 => 281
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 431
    | 25 => 163
    | 26 => 13
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 31 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 17
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 17
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 32 => fun j => match j with
    | 3 => 17
    | 6 => 13
    | 9 => 13
    | 12 => 97
    | 15 => 17
    | 18 => 43
    | 21 => 17
    | 24 => 4723
    | 27 => 545203
    | 30 => 11
    | _ => 1
  | 33 => fun j => match j with
    | 2 => 3
    | 4 => 29
    | 5 => 3
    | 7 => 3
    | 8 => 17
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 17 => 3
    | 19 => 3
    | 20 => 41
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 17
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 34 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 19
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 5
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 35 => fun j => match j with
    | 3 => 7
    | 6 => 14669
    | 9 => 5
    | 12 => 3
    | 15 => 29
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 7
    | 30 => 29
    | _ => 1
  | 36 => fun j => match j with
    | 2 => 17
    | 4 => 5
    | 5 => 19
    | 7 => 5
    | 8 => 827
    | 10 => 1979
    | 11 => 53
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 17
    | 20 => 17
    | 22 => 23
    | 23 => 5
    | 25 => 23
    | 26 => 5
    | 28 => 266867
    | 29 => 37
    | 31 => 19
    | _ => 1
  | 37 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 7
    | 12 => 3
    | 15 => 7
    | 18 => 7
    | 21 => 997
    | 24 => 3
    | 27 => 5
    | 30 => 7
    | _ => 1
  | 38 => fun j => match j with
    | 3 => 23
    | 6 => 13
    | 9 => 13
    | 12 => 3
    | 15 => 61
    | 18 => 17
    | 21 => 23
    | 24 => 3
    | 27 => 17
    | 30 => 31
    | _ => 1
  | 39 => fun j => match j with
    | 2 => 3
    | 4 => 97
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
    | 28 => 17
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 40 => fun j => match j with
    | 3 => 79
    | 6 => 3557
    | 9 => 5
    | 12 => 5
    | 15 => 13
    | 18 => 5
    | 21 => 5
    | 27 => 13
    | 30 => 13
    | _ => 1
  | 41 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 17
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 42 => fun j => match j with
    | 2 => 3
    | 4 => 373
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
    | 28 => 31
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 43 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 7
    | 12 => 3
    | 15 => 7
    | 18 => 7
    | 21 => 229
    | 24 => 3
    | 27 => 5
    | 30 => 7
    | _ => 1
  | 44 => fun j => match j with
    | 3 => 19
    | 6 => 11
    | 9 => 100937
    | 12 => 7
    | 15 => 19
    | 18 => 349
    | 21 => 19
    | 24 => 11
    | 27 => 1657
    | 30 => 83
    | _ => 1
  | 45 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 7
    | 7 => 181
    | 8 => 3
    | 10 => 47
    | 11 => 5
    | 13 => 7
    | 14 => 14737
    | 16 => 3
    | 17 => 13
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 4657
    | 25 => 13
    | 26 => 47
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 46 => fun j => match j with
    | 3 => 11
    | 9 => 53
    | 12 => 3
    | 18 => 3169
    | 21 => 4657
    | 24 => 3
    | 27 => 11
    | 30 => 27583
    | _ => 1
  | 47 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 10151
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 29
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 48 => fun j => match j with
    | 2 => 61
    | 5 => 5
    | 7 => 71
    | 8 => 29
    | 10 => 5
    | 11 => 589859
    | 14 => 12457
    | 16 => 79
    | 17 => 1237
    | 19 => 389
    | 20 => 5
    | 22 => 29
    | 23 => 37
    | 25 => 5
    | 26 => 109
    | 28 => 37
    | 29 => 61
    | 31 => 61
    | _ => 1
  | 49 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 29
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 727
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 50 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 191
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 51 => fun j => match j with
    | 2 => 43
    | 4 => 3
    | 5 => 7
    | 7 => 37
    | 8 => 3
    | 10 => 11
    | 11 => 7
    | 13 => 7
    | 14 => 577
    | 16 => 3
    | 17 => 132757
    | 19 => 7
    | 20 => 3
    | 22 => 47
    | 23 => 73
    | 25 => 698903
    | 26 => 19
    | 28 => 3
    | 29 => 7
    | 31 => 37
    | _ => 1
  | 52 => fun j => match j with
    | 3 => 287783
    | 6 => 19
    | 9 => 17
    | 12 => 19
    | 15 => 61
    | 18 => 17
    | 21 => 159059
    | 24 => 19
    | 27 => 17
    | 30 => 11
    | _ => 1
  | 53 => fun j => match j with
    | 6 => 7
    | 9 => 7
    | 12 => 3
    | 15 => 7
    | 18 => 7
    | 21 => 13
    | 24 => 3
    | 27 => 443
    | 30 => 7
    | _ => 1
  | 54 => fun j => match j with
    | 2 => 17
    | 4 => 3
    | 5 => 19
    | 7 => 5
    | 8 => 3
    | 10 => 557
    | 11 => 281
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 17
    | 20 => 3
    | 22 => 113
    | 23 => 5
    | 25 => 443
    | 26 => 5
    | 28 => 3
    | 29 => 1360207
    | 31 => 19
    | _ => 1
  | 55 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 56 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 991
    | 12 => 845653
    | 15 => 2063
    | 18 => 13151
    | 21 => 741641
    | 24 => 5
    | 27 => 5
    | 30 => 619
    | _ => 1
  | 57 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 7
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 6553
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 19
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 58 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 13
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 7
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 59 => fun j => match j with
    | 3 => 37
    | 6 => 7
    | 9 => 7
    | 12 => 3
    | 15 => 5
    | 18 => 7
    | 21 => 13
    | 24 => 3
    | 27 => 113
    | 30 => 5
    | _ => 1
  | 60 => fun j => match j with
    | 2 => 5
    | 4 => 7
    | 5 => 13
    | 7 => 19
    | 8 => 5
    | 10 => 23
    | 11 => 5
    | 13 => 557
    | 14 => 17
    | 16 => 113
    | 17 => 17747
    | 19 => 5
    | 20 => 7
    | 22 => 5
    | 23 => 13
    | 25 => 19
    | 26 => 619
    | 28 => 5
    | 29 => 5
    | _ => 1
  | 61 => fun j => match j with
    | 3 => 7
    | 6 => 39709
    | 9 => 23761
    | 12 => 3
    | 15 => 5
    | 18 => 29
    | 21 => 7
    | 24 => 3
    | 27 => 7
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000000053546,[3000000053461,3000000053233,3000000050513,3000000046777,3000000031213,2999999680459,2999995554799,2999880238541,2999686373881,2998163741579,2998163369543,2997747727967,2995192526561,2995192472281,2961420022817,2961420022733,2946683762369],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000000053546 p) : p∈[3000000053461,3000000053233,3000000050513,3000000046777,3000000031213,2999999680459,2999995554799,2999880238541,2999686373881,2998163741579,2998163369543,2997747727967,2995192526561,2995192472281,2961420022817,2961420022733,2946683762369] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000000053461 : RepresentsWith 3000000053546 3000000053461 := by
  refine ⟨prime_3000000053461,by decide +kernel,8,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 8).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000053461+(fibPair 8).1+(fibPair 6).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000053233 : RepresentsWith 3000000053546 3000000053233 := by
  refine ⟨prime_3000000053233,by decide +kernel,12,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 12).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000053233+(fibPair 12).1+(fibPair 7).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000050513 : RepresentsWith 3000000053546 3000000050513 := by
  refine ⟨prime_3000000050513,by decide +kernel,6,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000050513+(fibPair 6).1+(fibPair 10).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000046777 : RepresentsWith 3000000053546 3000000046777 := by
  refine ⟨prime_3000000046777,by decide +kernel,20,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 20).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000046777+(fibPair 20).1+(fibPair 3).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000031213 : RepresentsWith 3000000053546 3000000031213 := by
  refine ⟨prime_3000000031213,by decide +kernel,17,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000031213+(fibPair 17).1+(fibPair 12).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999680459 : RepresentsWith 3000000053546 2999999680459 := by
  refine ⟨prime_2999999680459,by decide +kernel,16,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999680459+(fibPair 16).1+(fibPair 15).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999995554799 : RepresentsWith 3000000053546 2999995554799 := by
  refine ⟨prime_2999995554799,by decide +kernel,33,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999995554799+(fibPair 33).1+(fibPair 16).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999880238541 : RepresentsWith 3000000053546 2999880238541 := by
  refine ⟨prime_2999880238541,by decide +kernel,11,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999880238541+(fibPair 11).1+(fibPair 21).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999686373881 : RepresentsWith 3000000053546 2999686373881 := by
  refine ⟨prime_2999686373881,by decide +kernel,12,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 12).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999686373881+(fibPair 12).1+(fibPair 22).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998163741579 : RepresentsWith 3000000053546 2998163741579 := by
  refine ⟨prime_2998163741579,by decide +kernel,46,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998163741579+(fibPair 46).1+(fibPair 6).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998163369543 : RepresentsWith 3000000053546 2998163369543 := by
  refine ⟨prime_2998163369543,by decide +kernel,46,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998163369543+(fibPair 46).1+(fibPair 15).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997747727967 : RepresentsWith 3000000053546 2997747727967 := by
  refine ⟨prime_2997747727967,by decide +kernel,40,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 40).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997747727967+(fibPair 40).1+(fibPair 24).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2995192526561 : RepresentsWith 3000000053546 2995192526561 := by
  refine ⟨prime_2995192526561,by decide +kernel,48,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 48).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2995192526561+(fibPair 48).1+(fibPair 4).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2995192472281 : RepresentsWith 3000000053546 2995192472281 := by
  refine ⟨prime_2995192472281,by decide +kernel,48,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 48).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2995192472281+(fibPair 48).1+(fibPair 13).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961420022817 : RepresentsWith 3000000053546 2961420022817 := by
  refine ⟨prime_2961420022817,by decide +kernel,5,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961420022817+(fibPair 5).1+(fibPair 27).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961420022733 : RepresentsWith 3000000053546 2961420022733 := by
  refine ⟨prime_2961420022733,by decide +kernel,11,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961420022733+(fibPair 11).1+(fibPair 27).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683762369 : RepresentsWith 3000000053546 2946683762369 := by
  refine ⟨prime_2946683762369,by decide +kernel,53,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683762369+(fibPair 53).1+(fibPair 3).1^2=3000000053546 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000000053546 p ↔ p∈[3000000053461,3000000053233,3000000050513,3000000046777,3000000031213,2999999680459,2999995554799,2999880238541,2999686373881,2998163741579,2998163369543,2997747727967,2995192526561,2995192472281,2961420022817,2961420022733,2946683762369] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000000053461
    · exact witness_3000000053233
    · exact witness_3000000050513
    · exact witness_3000000046777
    · exact witness_3000000031213
    · exact witness_2999999680459
    · exact witness_2999995554799
    · exact witness_2999880238541
    · exact witness_2999686373881
    · exact witness_2998163741579
    · exact witness_2998163369543
    · exact witness_2997747727967
    · exact witness_2995192526561
    · exact witness_2995192472281
    · exact witness_2961420022817
    · exact witness_2961420022733
    · exact witness_2946683762369

theorem count_distinct : ([3000000053461,3000000053233,3000000050513,3000000046777,3000000031213,2999999680459,2999995554799,2999880238541,2999686373881,2998163741579,2998163369543,2997747727967,2995192526561,2995192472281,2961420022817,2961420022733,2946683762369] : List ℕ).Nodup ∧ ([3000000053461,3000000053233,3000000050513,3000000046777,3000000031213,2999999680459,2999995554799,2999880238541,2999686373881,2998163741579,2998163369543,2997747727967,2995192526561,2995192472281,2961420022817,2961420022733,2946683762369] : List ℕ).length=17 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000000053546
