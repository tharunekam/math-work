import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000000063215
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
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
    | 20 => 11
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 88903
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 4 => fun j => match j with
    | 2 => 19
    | 4 => 11
    | 5 => 1123601
    | 7 => 541
    | 8 => 6373
    | 10 => 13
    | 11 => 149
    | 13 => 409
    | 14 => 11
    | 16 => 11
    | 17 => 19
    | 19 => 19
    | 20 => 19
    | 22 => 23
    | 23 => 23
    | 25 => 23
    | 26 => 11
    | 28 => 79
    | 29 => 283
    | _ => 1
  | 5 => fun j => match j with
    | 2 => 41
    | 4 => 3
    | 5 => 5
    | 7 => 239
    | 8 => 3
    | 10 => 5
    | 11 => 2441
    | 13 => 193
    | 14 => 17
    | 16 => 3
    | 17 => 83
    | 19 => 41
    | 20 => 3
    | 22 => 17
    | 23 => 1213451
    | 25 => 5
    | 26 => 181
    | 28 => 3
    | 29 => 173
    | 31 => 3109
    | _ => 1
  | 7 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 13
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 17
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
  | 8 => fun j => match j with
    | 2 => 7
    | 4 => 5
    | 5 => 163
    | 7 => 5
    | 8 => 439
    | 10 => 7
    | 11 => 13
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 97
    | 20 => 337
    | 22 => 7
    | 23 => 5
    | 25 => 7
    | 26 => 5
    | 28 => 43
    | 29 => 149
    | 31 => 7
    | _ => 1
  | 10 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 11
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 31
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
  | 11 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 1213
    | 7 => 29
    | 8 => 3
    | 10 => 11
    | 11 => 5
    | 13 => 13
    | 14 => 454253
    | 16 => 3
    | 17 => 103349
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 65203
    | 25 => 444287
    | 26 => 13
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 13 => fun j => match j with
    | 2 => 23
    | 4 => 3
    | 5 => 29
    | 7 => 13
    | 8 => 3
    | 10 => 173
    | 11 => 191
    | 13 => 47
    | 14 => 13
    | 16 => 3
    | 17 => 870367
    | 19 => 29
    | 20 => 3
    | 22 => 23
    | 23 => 23
    | 25 => 23
    | 26 => 23
    | 28 => 3
    | 29 => 47
    | 31 => 307
    | _ => 1
  | 14 => fun j => match j with
    | 2 => 47
    | 4 => 3
    | 5 => 13
    | 8 => 3
    | 10 => 1303
    | 11 => 3109
    | 13 => 61
    | 14 => 11
    | 16 => 3
    | 17 => 47
    | 19 => 13
    | 20 => 3
    | 22 => 13
    | 23 => 13
    | 25 => 167
    | 26 => 11
    | 28 => 3
    | 29 => 2693
    | 31 => 47
    | _ => 1
  | 16 => fun j => match j with
    | 2 => 7
    | 4 => 125141
    | 5 => 29
    | 7 => 7
    | 8 => 37
    | 10 => 7
    | 13 => 11
    | 14 => 7
    | 16 => 61
    | 17 => 7
    | 19 => 29
    | 20 => 439
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 13
    | 29 => 1493
    | 31 => 7
    | _ => 1
  | 17 => fun j => match j with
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
    | 20 => 157
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 13789
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 19 => fun j => match j with
    | 4 => 3
    | 7 => 5
    | 8 => 3
    | 10 => 11
    | 11 => 13
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 47
    | 20 => 3
    | 22 => 4373
    | 23 => 5
    | 25 => 13
    | 26 => 5
    | 28 => 3
    | 29 => 47
    | 31 => 13
    | _ => 1
  | 20 => fun j => match j with
    | 2 => 11
    | 4 => 139
    | 5 => 5
    | 7 => 67
    | 8 => 11
    | 10 => 5
    | 11 => 11
    | 13 => 8609
    | 14 => 3049
    | 16 => 25121
    | 17 => 233
    | 19 => 11
    | 20 => 5
    | 22 => 11
    | 23 => 23
    | 25 => 5
    | 26 => 23
    | 28 => 11
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 22 => fun j => match j with
    | 2 => 19
    | 4 => 3
    | 5 => 53
    | 7 => 5
    | 8 => 3
    | 10 => 11
    | 11 => 97
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 19
    | 20 => 3
    | 22 => 7499
    | 23 => 5
    | 25 => 5081
    | 26 => 5
    | 28 => 3
    | 29 => 32887
    | 31 => 1471
    | _ => 1
  | 23 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 271
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 71861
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
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 2393
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 37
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
  | 26 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 83
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 17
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
  | 28 => fun j => match j with
    | 2 => 17
    | 4 => 5
    | 5 => 7
    | 7 => 5
    | 8 => 13
    | 10 => 823
    | 11 => 7
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 7
    | 20 => 13
    | 22 => 13
    | 23 => 5
    | 25 => 181
    | 26 => 5
    | 28 => 619
    | 29 => 7
    | 31 => 19
    | _ => 1
  | 29 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 29
    | 7 => 157
    | 8 => 3
    | 10 => 11
    | 11 => 5
    | 13 => 23
    | 16 => 3
    | 17 => 17
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 29
    | 25 => 199
    | 26 => 1721
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 31 => fun j => match j with
    | 2 => 3
    | 4 => 17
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
  | 32 => fun j => match j with
    | 2 => 5
    | 4 => 13
    | 5 => 23
    | 7 => 7
    | 8 => 5
    | 10 => 7
    | 11 => 5
    | 13 => 199
    | 14 => 7
    | 16 => 3571
    | 17 => 7
    | 19 => 5
    | 20 => 11
    | 22 => 5
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 34 => fun j => match j with
    | 2 => 3
    | 4 => 11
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
    | 20 => 12157
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 113
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 35 => fun j => match j with
    | 2 => 23
    | 4 => 3
    | 5 => 5
    | 7 => 79
    | 8 => 3
    | 10 => 5
    | 11 => 134437
    | 13 => 107
    | 14 => 71
    | 16 => 3
    | 17 => 809
    | 19 => 13
    | 20 => 3
    | 22 => 13
    | 23 => 13
    | 25 => 5
    | 26 => 23
    | 28 => 3
    | 29 => 569
    | 31 => 1481
    | _ => 1
  | 37 => fun j => match j with
    | 4 => 3
    | 5 => 161309
    | 7 => 257
    | 8 => 3
    | 10 => 127
    | 11 => 13
    | 13 => 107
    | 14 => 7919
    | 16 => 3
    | 17 => 13
    | 19 => 199
    | 20 => 3
    | 23 => 41
    | 25 => 13
    | 28 => 3
    | 29 => 1559
    | 31 => 13
    | _ => 1
  | 38 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 199
    | 7 => 262957
    | 8 => 3
    | 10 => 13
    | 11 => 5
    | 13 => 83
    | 14 => 29
    | 16 => 3
    | 17 => 199
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 43
    | 25 => 29669
    | 26 => 409
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 40 => fun j => match j with
    | 2 => 7
    | 4 => 152231
    | 5 => 5
    | 7 => 7
    | 8 => 11
    | 10 => 5
    | 11 => 11
    | 13 => 897553
    | 14 => 7
    | 16 => 19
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
  | 41 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 367033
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
  | 43 => fun j => match j with
    | 2 => 17
    | 4 => 3
    | 5 => 29
    | 7 => 13
    | 8 => 3
    | 10 => 281
    | 11 => 11317
    | 13 => 53
    | 14 => 13
    | 16 => 3
    | 17 => 17
    | 19 => 17
    | 20 => 3
    | 22 => 83
    | 23 => 29
    | 25 => 3023
    | 26 => 283
    | 28 => 3
    | 29 => 73
    | 31 => 8101
    | _ => 1
  | 44 => fun j => match j with
    | 2 => 227
    | 4 => 11
    | 5 => 7
    | 7 => 13
    | 10 => 2129
    | 11 => 7
    | 13 => 7
    | 14 => 11
    | 16 => 11
    | 17 => 73
    | 19 => 7
    | 20 => 83
    | 22 => 43
    | 23 => 29
    | 25 => 3511
    | 26 => 11
    | 28 => 13
    | 29 => 7
    | 31 => 41387
    | _ => 1
  | 46 => fun j => match j with
    | 2 => 47
    | 4 => 3
    | 5 => 19
    | 7 => 11
    | 8 => 3
    | 10 => 67
    | 11 => 14669
    | 13 => 11
    | 14 => 47
    | 16 => 3
    | 17 => 11
    | 20 => 3
    | 22 => 1667
    | 23 => 11
    | 25 => 358417
    | 26 => 137
    | 28 => 3
    | 29 => 6781
    | 31 => 19
    | _ => 1
  | 47 => fun j => match j with
    | 2 => 3
    | 4 => 79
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
    | 20 => 20593
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 137
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 49 => fun j => match j with
    | 2 => 3
    | 4 => 228829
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
  | 50 => fun j => match j with
    | 2 => 3
    | 4 => 199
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
  | 52 => fun j => match j with
    | 2 => 5
    | 4 => 79
    | 5 => 28387
    | 7 => 401
    | 8 => 5
    | 10 => 11
    | 11 => 5
    | 13 => 31
    | 14 => 29
    | 16 => 6029
    | 17 => 31
    | 19 => 5
    | 20 => 11
    | 22 => 5
    | 23 => 23
    | 25 => 23
    | 26 => 23
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 53 => fun j => match j with
    | 2 => 5297
    | 4 => 3
    | 7 => 29
    | 8 => 3
    | 10 => 6977
    | 11 => 37
    | 13 => 82813
    | 16 => 3
    | 17 => 359
    | 19 => 160621
    | 20 => 3
    | 22 => 385403
    | 25 => 1697
    | 26 => 43
    | 28 => 3
    | 29 => 486397
    | _ => 1
  | 55 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 168457
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 14173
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
  | 56 => fun j => match j with
    | 2 => 7
    | 5 => 13
    | 7 => 7
    | 8 => 13
    | 10 => 7
    | 11 => 52583
    | 13 => 11
    | 14 => 7
    | 16 => 131
    | 17 => 7
    | 19 => 13
    | 20 => 13
    | 22 => 7
    | 23 => 7
    | 25 => 7
    | 26 => 7
    | 28 => 3541
    | 29 => 1429
    | 31 => 7
    | _ => 1
  | 58 => fun j => match j with
    | 2 => 3
    | 4 => 7
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 19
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
  | 59 => fun j => match j with
    | 2 => 311
    | 4 => 3
    | 5 => 3889
    | 7 => 5
    | 8 => 3
    | 10 => 11
    | 11 => 827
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
    | 29 => 25423
    | 31 => 2267
    | _ => 1
  | 61 => fun j => match j with
    | 2 => 23
    | 4 => 3
    | 7 => 5
    | 8 => 3
    | 10 => 11
    | 11 => 2243
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 251
    | 20 => 3
    | 22 => 23
    | 23 => 5
    | 25 => 23
    | 26 => 5
    | 28 => 3
    | 29 => 2267
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000000063215,[3000000062669,3000000061609,3000000059033,3000000059009,3000000054307,2999999406857,2999975905397,2999662225877,2999298654041,2998146270551,2985239644949,2946683772017,2946683629913,2945862548393,2774148629489,2042964357653,1187559842851,1134243551681,495269281229],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000000063215 p) : p∈[3000000062669,3000000061609,3000000059033,3000000059009,3000000054307,2999999406857,2999975905397,2999662225877,2999298654041,2998146270551,2985239644949,2946683772017,2946683629913,2945862548393,2774148629489,2042964357653,1187559842851,1134243551681,495269281229] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000000062669 : RepresentsWith 3000000063215 3000000062669 := by
  refine ⟨prime_3000000062669,by decide +kernel,14,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000062669+(fibPair 14).1+(fibPair 7).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000061609 : RepresentsWith 3000000063215 3000000061609 := by
  refine ⟨prime_3000000061609,by decide +kernel,17,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000061609+(fibPair 17).1+(fibPair 4).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000059033 : RepresentsWith 3000000063215 3000000059033 := by
  refine ⟨prime_3000000059033,by decide +kernel,19,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000059033+(fibPair 19).1+(fibPair 2).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000059009 : RepresentsWith 3000000063215 3000000059009 := by
  refine ⟨prime_3000000059009,by decide +kernel,19,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000059009+(fibPair 19).1+(fibPair 5).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000054307 : RepresentsWith 3000000063215 3000000054307 := by
  refine ⟨prime_3000000054307,by decide +kernel,16,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000054307+(fibPair 16).1+(fibPair 11).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999406857 : RepresentsWith 3000000063215 2999999406857 := by
  refine ⟨prime_2999999406857,by decide +kernel,29,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999406857+(fibPair 29).1+(fibPair 14).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999975905397 : RepresentsWith 3000000063215 2999975905397 := by
  refine ⟨prime_2999975905397,by decide +kernel,37,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999975905397+(fibPair 37).1+(fibPair 2).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999662225877 : RepresentsWith 3000000063215 2999662225877 := by
  refine ⟨prime_2999662225877,by decide +kernel,37,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999662225877+(fibPair 37).1+(fibPair 22).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999298654041 : RepresentsWith 3000000063215 2999298654041 := by
  refine ⟨prime_2999298654041,by decide +kernel,44,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 44).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999298654041+(fibPair 44).1+(fibPair 8).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998146270551 : RepresentsWith 3000000063215 2998146270551 := by
  refine ⟨prime_2998146270551,by decide +kernel,46,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998146270551+(fibPair 46).1+(fibPair 19).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985239644949 : RepresentsWith 3000000063215 2985239644949 := by
  refine ⟨prime_2985239644949,by decide +kernel,37,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985239644949+(fibPair 37).1+(fibPair 26).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683772017 : RepresentsWith 3000000063215 2946683772017 := by
  refine ⟨prime_2946683772017,by decide +kernel,53,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683772017+(fibPair 53).1+(fibPair 5).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683629913 : RepresentsWith 3000000063215 2946683629913 := by
  refine ⟨prime_2946683629913,by decide +kernel,53,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683629913+(fibPair 53).1+(fibPair 14).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2945862548393 : RepresentsWith 3000000063215 2945862548393 := by
  refine ⟨prime_2945862548393,by decide +kernel,53,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2945862548393+(fibPair 53).1+(fibPair 23).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2774148629489 : RepresentsWith 3000000063215 2774148629489 := by
  refine ⟨prime_2774148629489,by decide +kernel,56,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 56).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2774148629489+(fibPair 56).1+(fibPair 4).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2042964357653 : RepresentsWith 3000000063215 2042964357653 := by
  refine ⟨prime_2042964357653,by decide +kernel,59,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2042964357653+(fibPair 59).1+(fibPair 22).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187559842851 : RepresentsWith 3000000063215 1187559842851 := by
  refine ⟨prime_1187559842851,by decide +kernel,4,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 4).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187559842851+(fibPair 4).1+(fibPair 31).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1134243551681 : RepresentsWith 3000000063215 1134243551681 := by
  refine ⟨prime_1134243551681,by decide +kernel,53,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1134243551681+(fibPair 53).1+(fibPair 31).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495269281229 : RepresentsWith 3000000063215 495269281229 := by
  refine ⟨prime_495269281229,by decide +kernel,61,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495269281229+(fibPair 61).1+(fibPair 5).1^2=3000000063215 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000000063215 p ↔ p∈[3000000062669,3000000061609,3000000059033,3000000059009,3000000054307,2999999406857,2999975905397,2999662225877,2999298654041,2998146270551,2985239644949,2946683772017,2946683629913,2945862548393,2774148629489,2042964357653,1187559842851,1134243551681,495269281229] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000000062669
    · exact witness_3000000061609
    · exact witness_3000000059033
    · exact witness_3000000059009
    · exact witness_3000000054307
    · exact witness_2999999406857
    · exact witness_2999975905397
    · exact witness_2999662225877
    · exact witness_2999298654041
    · exact witness_2998146270551
    · exact witness_2985239644949
    · exact witness_2946683772017
    · exact witness_2946683629913
    · exact witness_2945862548393
    · exact witness_2774148629489
    · exact witness_2042964357653
    · exact witness_1187559842851
    · exact witness_1134243551681
    · exact witness_495269281229

theorem count_distinct : ([3000000062669,3000000061609,3000000059033,3000000059009,3000000054307,2999999406857,2999975905397,2999662225877,2999298654041,2998146270551,2985239644949,2946683772017,2946683629913,2945862548393,2774148629489,2042964357653,1187559842851,1134243551681,495269281229] : List ℕ).Nodup ∧ ([3000000062669,3000000061609,3000000059033,3000000059009,3000000054307,2999999406857,2999975905397,2999662225877,2999298654041,2998146270551,2985239644949,2946683772017,2946683629913,2945862548393,2774148629489,2042964357653,1187559842851,1134243551681,495269281229] : List ℕ).length=19 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000000063215
