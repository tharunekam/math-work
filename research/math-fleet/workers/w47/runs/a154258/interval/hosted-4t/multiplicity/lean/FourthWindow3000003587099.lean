import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000003587099
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 2 => 3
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
    | 20 => 17
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 11
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 4 => fun j => match j with
    | 2 => 5
    | 4 => 13
    | 5 => 131
    | 7 => 17
    | 8 => 5
    | 10 => 13
    | 11 => 5
    | 13 => 23
    | 14 => 1789
    | 16 => 29
    | 17 => 2267
    | 19 => 5
    | 20 => 23
    | 22 => 5
    | 23 => 127
    | 25 => 17
    | 26 => 17
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 5 => fun j => match j with
    | 4 => 3
    | 5 => 211
    | 7 => 5
    | 8 => 3
    | 10 => 305857
    | 11 => 8663
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 199
    | 20 => 3
    | 23 => 5
    | 25 => 199
    | 26 => 5
    | 28 => 3
    | 31 => 37
    | _ => 1
  | 7 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 41
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 8 => fun j => match j with
    | 2 => 7
    | 4 => 211
    | 5 => 11
    | 7 => 7
    | 8 => 227
    | 10 => 7
    | 11 => 13
    | 13 => 191
    | 14 => 7
    | 16 => 51193
    | 17 => 7
    | 19 => 41
    | 20 => 31
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 29 => 139
    | 31 => 7
    | _ => 1
  | 10 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 59
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 11 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 5
    | 7 => 1249
    | 8 => 3
    | 10 => 5
    | 11 => 11
    | 13 => 13
    | 14 => 128489
    | 16 => 3
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 59
    | 25 => 5
    | 26 => 13
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 13 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 1249
    | 7 => 13
    | 8 => 3
    | 10 => 11
    | 11 => 5
    | 13 => 23
    | 14 => 13
    | 16 => 3
    | 17 => 73
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 331
    | 25 => 641
    | 26 => 386371
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 14 => fun j => match j with
    | 2 => 59
    | 4 => 3
    | 5 => 13
    | 7 => 17
    | 8 => 3
    | 10 => 17
    | 11 => 17
    | 13 => 5197
    | 14 => 241
    | 16 => 3
    | 17 => 29
    | 19 => 13
    | 20 => 3
    | 22 => 13
    | 23 => 13
    | 25 => 17
    | 26 => 17
    | 28 => 3
    | 29 => 17
    | 31 => 29
    | _ => 1
  | 16 => fun j => match j with
    | 2 => 7
    | 4 => 101
    | 5 => 127
    | 7 => 7
    | 8 => 257
    | 10 => 7
    | 11 => 347
    | 13 => 673
    | 14 => 7
    | 16 => 17
    | 17 => 7
    | 19 => 17
    | 20 => 17
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 13
    | 29 => 30941
    | 31 => 7
    | _ => 1
  | 17 => fun j => match j with
    | 2 => 3
    | 4 => 179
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
    | 28 => 653
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 19 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 67
    | 7 => 2789
    | 8 => 3
    | 10 => 1601
    | 11 => 11
    | 13 => 1873
    | 14 => 41
    | 16 => 3
    | 17 => 13
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 73
    | 25 => 13
    | 26 => 41
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 20 => fun j => match j with
    | 2 => 31
    | 4 => 5
    | 5 => 29
    | 7 => 5
    | 8 => 1601
    | 10 => 47
    | 11 => 23
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 29
    | 20 => 23
    | 22 => 47
    | 23 => 5
    | 26 => 5
    | 28 => 23
    | 29 => 31
    | 31 => 31
    | _ => 1
  | 22 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 61
    | 7 => 1447
    | 8 => 3
    | 10 => 165589
    | 11 => 11
    | 13 => 73
    | 14 => 41
    | 16 => 3
    | 17 => 423457
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 25 => 61
    | 26 => 41
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 23 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 53
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 499
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 25 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 673
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 26 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 28 => fun j => match j with
    | 2 => 139
    | 4 => 31
    | 5 => 7
    | 7 => 19
    | 8 => 13
    | 10 => 47
    | 11 => 7
    | 13 => 7
    | 14 => 67
    | 16 => 293
    | 17 => 29
    | 19 => 7
    | 20 => 13
    | 22 => 13
    | 23 => 13
    | 25 => 11
    | 26 => 31
    | 28 => 17981
    | 29 => 7
    | 31 => 29
    | _ => 1
  | 29 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 5
    | 7 => 61
    | 8 => 3
    | 10 => 5
    | 11 => 11
    | 13 => 16963
    | 14 => 17053
    | 16 => 3
    | 17 => 401
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 61
    | 25 => 5
    | 26 => 79
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 31 => fun j => match j with
    | 2 => 3
    | 4 => 28493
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
    | 28 => 11
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 32 => fun j => match j with
    | 2 => 7
    | 4 => 13
    | 5 => 5
    | 7 => 7
    | 8 => 11
    | 10 => 5
    | 11 => 11
    | 13 => 29
    | 14 => 7
    | 16 => 29
    | 17 => 7
    | 19 => 11
    | 20 => 5
    | 22 => 7
    | 23 => 7
    | 25 => 5
    | 26 => 7
    | 28 => 11
    | 29 => 11
    | 31 => 7
    | _ => 1
  | 34 => fun j => match j with
    | 2 => 3
    | 4 => 56269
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
    | 20 => 67
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 43
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 35 => fun j => match j with
    | 2 => 17
    | 4 => 3
    | 5 => 13
    | 7 => 5
    | 8 => 3
    | 10 => 37
    | 11 => 23
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 13
    | 20 => 3
    | 22 => 13
    | 23 => 5
    | 25 => 12421
    | 26 => 5
    | 28 => 3
    | 29 => 191
    | 31 => 233
    | _ => 1
  | 37 => fun j => match j with
    | 2 => 17
    | 4 => 3
    | 5 => 211
    | 7 => 1479857
    | 8 => 3
    | 10 => 11
    | 11 => 13
    | 13 => 16001
    | 14 => 21523
    | 16 => 3
    | 17 => 13
    | 19 => 17
    | 20 => 3
    | 22 => 281
    | 23 => 373
    | 25 => 13
    | 26 => 1049
    | 28 => 3
    | 29 => 137
    | 31 => 13
    | _ => 1
  | 38 => fun j => match j with
    | 2 => 17
    | 4 => 3
    | 5 => 5
    | 7 => 613
    | 8 => 3
    | 10 => 5
    | 11 => 6577
    | 13 => 139
    | 14 => 41
    | 16 => 3
    | 17 => 17
    | 19 => 17
    | 20 => 3
    | 22 => 689851
    | 23 => 752603
    | 25 => 5
    | 26 => 41
    | 28 => 3
    | 29 => 1417487
    | 31 => 3637
    | _ => 1
  | 40 => fun j => match j with
    | 2 => 7
    | 4 => 5
    | 5 => 123311
    | 7 => 5
    | 8 => 17
    | 10 => 7
    | 11 => 17
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 701
    | 22 => 7
    | 23 => 5
    | 25 => 7
    | 26 => 5
    | 28 => 17
    | 29 => 17
    | 31 => 7
    | _ => 1
  | 41 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 11
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 59
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 43 => fun j => match j with
    | 2 => 89
    | 4 => 3
    | 5 => 73
    | 7 => 13
    | 8 => 3
    | 10 => 11
    | 11 => 79
    | 13 => 541
    | 14 => 13
    | 16 => 3
    | 17 => 504073
    | 19 => 104551
    | 20 => 3
    | 23 => 43
    | 26 => 227
    | 28 => 3
    | 29 => 881
    | 31 => 67
    | _ => 1
  | 44 => fun j => match j with
    | 2 => 5
    | 4 => 199
    | 5 => 7
    | 7 => 13
    | 8 => 5
    | 10 => 18127
    | 11 => 5
    | 13 => 7
    | 14 => 13
    | 16 => 1249
    | 17 => 117307
    | 19 => 5
    | 22 => 5
    | 23 => 79
    | 25 => 53
    | 26 => 43
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 46 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 71
    | 7 => 19
    | 8 => 3
    | 10 => 607
    | 11 => 5
    | 13 => 29
    | 14 => 127
    | 16 => 3
    | 17 => 1091
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 43
    | 25 => 19
    | 26 => 29
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 47 => fun j => match j with
    | 2 => 3
    | 4 => 41
    | 5 => 3
    | 7 => 3
    | 8 => 5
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
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 49 => fun j => match j with
    | 2 => 3
    | 4 => 1549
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
    | 28 => 11
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 50 => fun j => match j with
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
    | 20 => 43
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 17
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 52 => fun j => match j with
    | 2 => 11
    | 4 => 23
    | 5 => 5
    | 8 => 11
    | 10 => 5
    | 11 => 11
    | 13 => 23
    | 14 => 457
    | 16 => 17
    | 17 => 17
    | 19 => 11
    | 20 => 5
    | 22 => 11
    | 23 => 2963
    | 25 => 5
    | 26 => 47
    | 28 => 11
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 53 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 389
    | 7 => 160091
    | 8 => 3
    | 10 => 11
    | 11 => 5
    | 13 => 5261
    | 14 => 223
    | 16 => 3
    | 17 => 421
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 499
    | 25 => 109
    | 26 => 109
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 55 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 139
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 5
    | 17 => 3
    | 19 => 3
    | 20 => 7
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 56 => fun j => match j with
    | 2 => 7
    | 4 => 107
    | 5 => 13
    | 7 => 7
    | 8 => 13
    | 10 => 7
    | 11 => 29
    | 13 => 7993
    | 14 => 7
    | 16 => 199
    | 17 => 7
    | 19 => 13
    | 20 => 13
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 109
    | 29 => 109
    | 31 => 7
    | _ => 1
  | 58 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 137
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 73
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 59 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 3709
    | 7 => 47251
    | 8 => 3
    | 10 => 1051
    | 11 => 11
    | 13 => 67
    | 14 => 41
    | 16 => 3
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 547
    | 25 => 1153
    | 26 => 41
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 61 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 5 => 281
    | 7 => 1697
    | 8 => 3
    | 10 => 479
    | 11 => 11
    | 13 => 23
    | 14 => 41
    | 16 => 3
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 281
    | 25 => 107
    | 26 => 41
    | 28 => 3
    | 29 => 11
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000003587099,[3000003587093,3000003587089,3000002491537,3000001036601,2999883772183,2999689907573,2999256413141,2999182345739,2994374829709,2993941342037,2967052306831,2898999755357,2735572122653,2043279010649,495270254729],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000003587099 p) : p∈[3000003587093,3000003587089,3000002491537,3000001036601,2999883772183,2999689907573,2999256413141,2999182345739,2994374829709,2993941342037,2967052306831,2898999755357,2735572122653,2043279010649,495270254729] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000003587093 : RepresentsWith 3000003587099 3000003587093 := by
  refine ⟨prime_3000003587093,by decide +kernel,5,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000003587093+(fibPair 5).1+(fibPair 2).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000003587089 : RepresentsWith 3000003587099 3000003587089 := by
  refine ⟨prime_3000003587089,by decide +kernel,2,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000003587089+(fibPair 2).1+(fibPair 4).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002491537 : RepresentsWith 3000003587099 3000002491537 := by
  refine ⟨prime_3000002491537,by decide +kernel,26,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002491537+(fibPair 26).1+(fibPair 16).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000001036601 : RepresentsWith 3000003587099 3000001036601 := by
  refine ⟨prime_3000001036601,by decide +kernel,11,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000001036601+(fibPair 11).1+(fibPair 17).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999883772183 : RepresentsWith 3000003587099 2999883772183 := by
  refine ⟨prime_2999883772183,by decide +kernel,40,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 40).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999883772183+(fibPair 40).1+(fibPair 19).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999689907573 : RepresentsWith 3000003587099 2999689907573 := by
  refine ⟨prime_2999689907573,by decide +kernel,5,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999689907573+(fibPair 5).1+(fibPair 22).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999256413141 : RepresentsWith 3000003587099 2999256413141 := by
  refine ⟨prime_2999256413141,by decide +kernel,44,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 44).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999256413141+(fibPair 44).1+(fibPair 20).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999182345739 : RepresentsWith 3000003587099 2999182345739 := by
  refine ⟨prime_2999182345739,by decide +kernel,22,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999182345739+(fibPair 22).1+(fibPair 23).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994374829709 : RepresentsWith 3000003587099 2994374829709 := by
  refine ⟨prime_2994374829709,by decide +kernel,20,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 20).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994374829709+(fibPair 20).1+(fibPair 25).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2993941342037 : RepresentsWith 3000003587099 2993941342037 := by
  refine ⟨prime_2993941342037,by decide +kernel,43,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2993941342037+(fibPair 43).1+(fibPair 25).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2967052306831 : RepresentsWith 3000003587099 2967052306831 := by
  refine ⟨prime_2967052306831,by decide +kernel,52,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 52).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2967052306831+(fibPair 52).1+(fibPair 7).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898999755357 : RepresentsWith 3000003587099 2898999755357 := by
  refine ⟨prime_2898999755357,by decide +kernel,8,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 8).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898999755357+(fibPair 8).1+(fibPair 28).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735572122653 : RepresentsWith 3000003587099 2735572122653 := by
  refine ⟨prime_2735572122653,by decide +kernel,5,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735572122653+(fibPair 5).1+(fibPair 29).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043279010649 : RepresentsWith 3000003587099 2043279010649 := by
  refine ⟨prime_2043279010649,by decide +kernel,59,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043279010649+(fibPair 59).1+(fibPair 17).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495270254729 : RepresentsWith 3000003587099 495270254729 := by
  refine ⟨prime_495270254729,by decide +kernel,61,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495270254729+(fibPair 61).1+(fibPair 17).1^2=3000003587099 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000003587099 p ↔ p∈[3000003587093,3000003587089,3000002491537,3000001036601,2999883772183,2999689907573,2999256413141,2999182345739,2994374829709,2993941342037,2967052306831,2898999755357,2735572122653,2043279010649,495270254729] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000003587093
    · exact witness_3000003587089
    · exact witness_3000002491537
    · exact witness_3000001036601
    · exact witness_2999883772183
    · exact witness_2999689907573
    · exact witness_2999256413141
    · exact witness_2999182345739
    · exact witness_2994374829709
    · exact witness_2993941342037
    · exact witness_2967052306831
    · exact witness_2898999755357
    · exact witness_2735572122653
    · exact witness_2043279010649
    · exact witness_495270254729

theorem count_distinct : ([3000003587093,3000003587089,3000002491537,3000001036601,2999883772183,2999689907573,2999256413141,2999182345739,2994374829709,2993941342037,2967052306831,2898999755357,2735572122653,2043279010649,495270254729] : List ℕ).Nodup ∧ ([3000003587093,3000003587089,3000002491537,3000001036601,2999883772183,2999689907573,2999256413141,2999182345739,2994374829709,2993941342037,2967052306831,2898999755357,2735572122653,2043279010649,495270254729] : List ℕ).length=15 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000003587099
