import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000000131209
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 4 => 3
    | 5 => 11
    | 8 => 3
    | 11 => 23
    | 13 => 23
    | 14 => 128327
    | 16 => 3
    | 17 => 1021
    | 20 => 3
    | 22 => 53
    | 23 => 967
    | 25 => 11
    | 26 => 113
    | 28 => 3
    | 29 => 37
    | 31 => 2129
    | _ => 1
  | 4 => fun j => match j with
    | 2 => 3
    | 4 => 1171
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 145031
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
  | 5 => fun j => match j with
    | 2 => 4337
    | 4 => 5
    | 5 => 127
    | 7 => 5
    | 10 => 223
    | 11 => 53
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 56087
    | 22 => 4969
    | 23 => 5
    | 26 => 5
    | 31 => 2579
    | _ => 1
  | 7 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 7 => 2141
    | 8 => 3
    | 11 => 5
    | 13 => 43
    | 14 => 1339693
    | 16 => 3
    | 17 => 239
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 139
    | 25 => 673
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 8 => fun j => match j with
    | 2 => 3
    | 4 => 127
    | 5 => 3
    | 7 => 3
    | 8 => 12373
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 193
    | 17 => 3
    | 19 => 3
    | 20 => 58441
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 217201
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 10 => fun j => match j with
    | 2 => 23
    | 4 => 3
    | 7 => 5
    | 8 => 3
    | 10 => 1543
    | 11 => 41
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 644701
    | 20 => 3
    | 22 => 23
    | 23 => 5
    | 25 => 23
    | 26 => 5
    | 28 => 3
    | 29 => 41
    | 31 => 41
    | _ => 1
  | 11 => fun j => match j with
    | 2 => 83
    | 4 => 73
    | 5 => 5
    | 8 => 3083
    | 10 => 5
    | 11 => 449
    | 16 => 449
    | 19 => 383
    | 20 => 5
    | 22 => 103
    | 23 => 3331
    | 25 => 5
    | 26 => 8681
    | 31 => 73
    | _ => 1
  | 13 => fun j => match j with
    | 2 => 5
    | 4 => 7
    | 7 => 244547
    | 8 => 5
    | 10 => 241
    | 11 => 5
    | 14 => 8353
    | 17 => 13
    | 19 => 5
    | 20 => 7
    | 22 => 5
    | 23 => 599
    | 25 => 13
    | 26 => 97
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 14 => fun j => match j with
    | 2 => 11
    | 4 => 7523
    | 5 => 244547
    | 8 => 11
    | 11 => 11
    | 13 => 821
    | 19 => 11
    | 20 => 25667
    | 22 => 11
    | 23 => 23
    | 25 => 23
    | 26 => 23
    | 28 => 11
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 16 => fun j => match j with
    | 2 => 3
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 449
    | 17 => 3
    | 19 => 3
    | 20 => 69239
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 83
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 17 => fun j => match j with
    | 2 => 28123
    | 4 => 3
    | 5 => 2207
    | 8 => 3
    | 10 => 90379
    | 13 => 311
    | 14 => 17
    | 16 => 3
    | 17 => 233
    | 20 => 3
    | 22 => 17
    | 23 => 109
    | 26 => 1579
    | 28 => 3
    | 31 => 109
    | _ => 1
  | 19 => fun j => match j with
    | 4 => 7
    | 5 => 11
    | 7 => 151
    | 8 => 90379
    | 13 => 37
    | 14 => 17
    | 16 => 79
    | 19 => 787
    | 20 => 7
    | 22 => 17
    | 25 => 11
    | 26 => 41
    | 28 => 7
    | 29 => 10613
    | 31 => 271
    | _ => 1
  | 20 => fun j => match j with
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
    | 20 => 6869
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 2557
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 22 => fun j => match j with
    | 4 => 23
    | 5 => 11
    | 8 => 6733
    | 10 => 173
    | 11 => 23
    | 13 => 23
    | 14 => 41
    | 17 => 997
    | 20 => 23
    | 23 => 11987
    | 25 => 11
    | 26 => 41
    | 28 => 23
    | 29 => 59
    | 31 => 9103
    | _ => 1
  | 23 => fun j => match j with
    | 2 => 2281
    | 4 => 3
    | 8 => 3
    | 10 => 37
    | 11 => 31
    | 13 => 7187
    | 14 => 910369
    | 16 => 3
    | 17 => 83
    | 19 => 31
    | 20 => 3
    | 22 => 519587
    | 23 => 37
    | 26 => 929
    | 28 => 3
    | 29 => 19121
    | 31 => 65899
    | _ => 1
  | 25 => fun j => match j with
    | 2 => 13
    | 4 => 3
    | 5 => 5281
    | 7 => 5
    | 8 => 3
    | 10 => 137
    | 11 => 7187
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 20 => 3
    | 22 => 127
    | 23 => 5
    | 25 => 53
    | 26 => 5
    | 28 => 3
    | 29 => 13
    | 31 => 37
    | _ => 1
  | 26 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 653659
    | 7 => 61
    | 8 => 3
    | 11 => 5
    | 13 => 139
    | 14 => 101
    | 16 => 3
    | 17 => 13
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 23 => 61
    | 25 => 13
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 28 => fun j => match j with
    | 2 => 3
    | 4 => 449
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
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 29 => fun j => match j with
    | 2 => 43
    | 4 => 7
    | 5 => 5
    | 8 => 281
    | 10 => 5
    | 11 => 59
    | 14 => 4241
    | 16 => 139
    | 17 => 73
    | 19 => 83639
    | 20 => 5
    | 23 => 427517
    | 25 => 5
    | 26 => 59
    | 28 => 7
    | 29 => 71
    | _ => 1
  | 31 => fun j => match j with
    | 2 => 13
    | 4 => 3
    | 5 => 5
    | 7 => 151
    | 8 => 3
    | 10 => 5
    | 11 => 13381
    | 13 => 13
    | 14 => 139
    | 16 => 3
    | 17 => 17489
    | 20 => 3
    | 22 => 7703
    | 25 => 5
    | 26 => 13
    | 28 => 3
    | 29 => 13
    | 31 => 83
    | _ => 1
  | 32 => fun j => match j with
    | 2 => 3
    | 4 => 109
    | 5 => 3
    | 7 => 3
    | 8 => 151
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 1277
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 13
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 34 => fun j => match j with
    | 2 => 11
    | 4 => 3
    | 7 => 19
    | 8 => 3
    | 10 => 5623
    | 11 => 11
    | 13 => 421
    | 14 => 17
    | 16 => 3
    | 17 => 3931
    | 19 => 11
    | 20 => 3
    | 22 => 11
    | 23 => 59
    | 25 => 19
    | 28 => 3
    | 29 => 11
    | 31 => 11
    | _ => 1
  | 35 => fun j => match j with
    | 2 => 327337
    | 4 => 5
    | 5 => 593
    | 7 => 5
    | 8 => 51721
    | 10 => 587
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 7
    | 23 => 5
    | 26 => 5
    | 28 => 7
    | _ => 1
  | 37 => fun j => match j with
    | 4 => 157
    | 5 => 73
    | 7 => 6827
    | 8 => 59
    | 11 => 31
    | 13 => 21419
    | 14 => 53
    | 16 => 1033
    | 19 => 31
    | 22 => 67
    | 23 => 587
    | 25 => 859
    | 26 => 26177
    | 29 => 97
    | 31 => 60317
    | _ => 1
  | 38 => fun j => match j with
    | 2 => 1747
    | 4 => 383
    | 5 => 5
    | 7 => 13
    | 8 => 163
    | 10 => 5
    | 11 => 199
    | 13 => 31
    | 14 => 13
    | 16 => 131
    | 17 => 31
    | 20 => 5
    | 22 => 4951
    | 25 => 5
    | 26 => 41
    | 28 => 13
    | _ => 1
  | 40 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 454409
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
    | 28 => 167
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 41 => fun j => match j with
    | 4 => 3
    | 5 => 11
    | 8 => 3
    | 10 => 1447
    | 11 => 13
    | 14 => 37
    | 16 => 3
    | 17 => 13
    | 19 => 1319
    | 20 => 3
    | 22 => 137
    | 25 => 11
    | 26 => 349
    | 28 => 3
    | 29 => 71
    | 31 => 13
    | _ => 1
  | 43 => fun j => match j with
    | 2 => 247099
    | 5 => 186301
    | 11 => 13
    | 13 => 2671
    | 14 => 2083
    | 17 => 13
    | 19 => 1019
    | 20 => 137
    | 22 => 108677
    | 23 => 122611
    | 25 => 13
    | 31 => 13
    | _ => 1
  | 44 => fun j => match j with
    | 2 => 3
    | 4 => 123239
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
    | 20 => 108677
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 46 => fun j => match j with
    | 2 => 5
    | 4 => 8431
    | 5 => 534311
    | 7 => 7603
    | 8 => 5
    | 10 => 60923
    | 11 => 5
    | 13 => 191
    | 14 => 317
    | 16 => 3571
    | 19 => 5
    | 20 => 1160491
    | 22 => 5
    | 23 => 5413
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 47 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 307
    | 7 => 263
    | 8 => 3
    | 10 => 3119
    | 11 => 5
    | 13 => 23
    | 16 => 3
    | 17 => 127
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 26 => 6277
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 49 => fun j => match j with
    | 4 => 3
    | 5 => 5
    | 7 => 103
    | 8 => 3
    | 10 => 5
    | 11 => 23
    | 13 => 23
    | 14 => 439
    | 16 => 3
    | 20 => 3
    | 25 => 5
    | 26 => 127
    | 28 => 3
    | 29 => 149
    | 31 => 167
    | _ => 1
  | 50 => fun j => match j with
    | 2 => 43
    | 4 => 3
    | 5 => 4157
    | 7 => 5
    | 8 => 3
    | 10 => 1637
    | 11 => 23
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 20 => 3
    | 22 => 491
    | 23 => 5
    | 26 => 5
    | 28 => 3
    | 29 => 41
    | 31 => 41
    | _ => 1
  | 52 => fun j => match j with
    | 2 => 3
    | 4 => 131
    | 5 => 3
    | 7 => 3
    | 8 => 947
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 35081
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 71
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 53 => fun j => match j with
    | 2 => 5
    | 4 => 17
    | 8 => 5
    | 10 => 37
    | 11 => 5
    | 13 => 13
    | 14 => 17
    | 16 => 13
    | 17 => 22549
    | 19 => 5
    | 20 => 2239
    | 22 => 5
    | 23 => 37
    | 26 => 13
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 55 => fun j => match j with
    | 2 => 193703
    | 4 => 3
    | 5 => 55147
    | 7 => 5
    | 8 => 3
    | 10 => 1590917
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 19 => 97
    | 20 => 3
    | 22 => 17
    | 23 => 5
    | 25 => 59
    | 26 => 5
    | 28 => 3
    | 29 => 71161
    | 31 => 607
    | _ => 1
  | 56 => fun j => match j with
    | 2 => 3
    | 4 => 17
    | 5 => 3
    | 7 => 3
    | 8 => 347
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 401
    | 17 => 3
    | 19 => 3
    | 20 => 317
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 31
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 58 => fun j => match j with
    | 2 => 23
    | 4 => 3
    | 5 => 5
    | 7 => 734429
    | 8 => 3
    | 10 => 5
    | 11 => 1381
    | 14 => 1949
    | 16 => 3
    | 17 => 16487
    | 20 => 3
    | 22 => 23
    | 23 => 23
    | 25 => 5
    | 26 => 23
    | 28 => 3
    | _ => 1
  | 59 => fun j => match j with
    | 2 => 13
    | 4 => 4799
    | 5 => 11
    | 7 => 526297
    | 8 => 11003
    | 10 => 14389
    | 13 => 13
    | 14 => 41
    | 16 => 13
    | 19 => 269
    | 20 => 139
    | 22 => 124919
    | 23 => 277
    | 25 => 11
    | 26 => 13
    | 28 => 751
    | 29 => 13
    | _ => 1
  | 61 => fun j => match j with
    | 2 => 33083
    | 4 => 7
    | 5 => 11
    | 7 => 67
    | 10 => 14341
    | 13 => 244747
    | 14 => 41
    | 17 => 97
    | 20 => 7
    | 22 => 601
    | 23 => 367
    | 25 => 11
    | 26 => 41
    | 28 => 7
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000000131209,[3000000131207,3000000131171,3000000131129,3000000131039,3000000130951,3000000130763,3000000130663,3000000130213,3000000129781,3000000129443,3000000128183,3000000128171,3000000127807,3000000127027,3000000124003,3000000121691,3000000119107,3000000113497,3000000113329,3000000102527,3000000102383,3000000076831,3000000076687,3000000006791,2999999988991,2999999988703,2999999616811,2999999562691,2999999156807,2999999156663,2999999139329,2999997580711,2999997580423,2999997576619,2999994428297,2999990895823,2999982650447,2999982650443,2999982648851,2999982632737,2999982575423,2999981304179,2999975973391,2999975970367,2999973422983,2999954365981,2999954048173,2999943562279,2999930208167,2999852031829,2999834551067,2999834550899,2999834496779,2999686433977,2999685937459,2999677224223,2999566636763,2999566636603,2999566636331,2999566633747,2999565662603,2999178903379,2999177561291,2999139819391,2999013327419,2998161268897,2997028774007,2996207692487,2994371380579,2994371378987,2994371351927,2994362153119,2992535068681,2992221389159,2992218838751,2992203908399,2991907709639,2991400165511,2987396381423,2985263870747,2985263749367,2985258167873,2984830376323,2983427558857,2981785111559,2946683840011,2946683839867,2941055089411,2898996299483,2898996299399,2898995981677,2898972141671,2898562805051,2860416260843,2735568666763,2735568666679,2735568665171,2735559439303,2735529578599,2735135172331,2408713347041,2408695920569,2144281936889,2043278097247,2043275554759,1187559396619,1187550683383,1187520822679,596273180969,495269348807,495269341327,495268375079,495251868487,230837884807],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000000131209 p) : p∈[3000000131207,3000000131171,3000000131129,3000000131039,3000000130951,3000000130763,3000000130663,3000000130213,3000000129781,3000000129443,3000000128183,3000000128171,3000000127807,3000000127027,3000000124003,3000000121691,3000000119107,3000000113497,3000000113329,3000000102527,3000000102383,3000000076831,3000000076687,3000000006791,2999999988991,2999999988703,2999999616811,2999999562691,2999999156807,2999999156663,2999999139329,2999997580711,2999997580423,2999997576619,2999994428297,2999990895823,2999982650447,2999982650443,2999982648851,2999982632737,2999982575423,2999981304179,2999975973391,2999975970367,2999973422983,2999954365981,2999954048173,2999943562279,2999930208167,2999852031829,2999834551067,2999834550899,2999834496779,2999686433977,2999685937459,2999677224223,2999566636763,2999566636603,2999566636331,2999566633747,2999565662603,2999178903379,2999177561291,2999139819391,2999013327419,2998161268897,2997028774007,2996207692487,2994371380579,2994371378987,2994371351927,2994362153119,2992535068681,2992221389159,2992218838751,2992203908399,2991907709639,2991400165511,2987396381423,2985263870747,2985263749367,2985258167873,2984830376323,2983427558857,2981785111559,2946683840011,2946683839867,2941055089411,2898996299483,2898996299399,2898995981677,2898972141671,2898562805051,2860416260843,2735568666763,2735568666679,2735568665171,2735559439303,2735529578599,2735135172331,2408713347041,2408695920569,2144281936889,2043278097247,2043275554759,1187559396619,1187550683383,1187520822679,596273180969,495269348807,495269341327,495268375079,495251868487,230837884807] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000000131207 : RepresentsWith 3000000131209 3000000131207 := by
  refine ⟨prime_3000000131207,by decide +kernel,2,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000131207+(fibPair 2).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000131171 : RepresentsWith 3000000131209 3000000131171 := by
  refine ⟨prime_3000000131171,by decide +kernel,7,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000131171+(fibPair 7).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000131129 : RepresentsWith 3000000131209 3000000131129 := by
  refine ⟨prime_3000000131129,by decide +kernel,10,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000131129+(fibPair 10).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000131039 : RepresentsWith 3000000131209 3000000131039 := by
  refine ⟨prime_3000000131039,by decide +kernel,2,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000131039+(fibPair 2).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000130951 : RepresentsWith 3000000131209 3000000130951 := by
  refine ⟨prime_3000000130951,by decide +kernel,13,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000130951+(fibPair 13).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000130763 : RepresentsWith 3000000131209 3000000130763 := by
  refine ⟨prime_3000000130763,by decide +kernel,5,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000130763+(fibPair 5).1+(fibPair 8).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000130663 : RepresentsWith 3000000131209 3000000130663 := by
  refine ⟨prime_3000000130663,by decide +kernel,14,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000130663+(fibPair 14).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000130213 : RepresentsWith 3000000131209 3000000130213 := by
  refine ⟨prime_3000000130213,by decide +kernel,16,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000130213+(fibPair 16).1+(fibPair 4).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000129781 : RepresentsWith 3000000131209 3000000129781 := by
  refine ⟨prime_3000000129781,by decide +kernel,16,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000129781+(fibPair 16).1+(fibPair 8).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000129443 : RepresentsWith 3000000131209 3000000129443 := by
  refine ⟨prime_3000000129443,by decide +kernel,17,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000129443+(fibPair 17).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000128183 : RepresentsWith 3000000131209 3000000128183 := by
  refine ⟨prime_3000000128183,by decide +kernel,2,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000128183+(fibPair 2).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000128171 : RepresentsWith 3000000131209 3000000128171 := by
  refine ⟨prime_3000000128171,by decide +kernel,7,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000128171+(fibPair 7).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000127807 : RepresentsWith 3000000131209 3000000127807 := by
  refine ⟨prime_3000000127807,by decide +kernel,14,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000127807+(fibPair 14).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000127027 : RepresentsWith 3000000131209 3000000127027 := by
  refine ⟨prime_3000000127027,by decide +kernel,19,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000127027+(fibPair 19).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000124003 : RepresentsWith 3000000131209 3000000124003 := by
  refine ⟨prime_3000000124003,by decide +kernel,20,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 20).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000124003+(fibPair 20).1+(fibPair 8).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000121691 : RepresentsWith 3000000131209 3000000121691 := by
  refine ⟨prime_3000000121691,by decide +kernel,17,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000121691+(fibPair 17).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000119107 : RepresentsWith 3000000131209 3000000119107 := by
  refine ⟨prime_3000000119107,by decide +kernel,19,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000119107+(fibPair 19).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000113497 : RepresentsWith 3000000131209 3000000113497 := by
  refine ⟨prime_3000000113497,by decide +kernel,22,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000113497+(fibPair 22).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000113329 : RepresentsWith 3000000131209 3000000113329 := by
  refine ⟨prime_3000000113329,by decide +kernel,22,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000113329+(fibPair 22).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000102527 : RepresentsWith 3000000131209 3000000102527 := by
  refine ⟨prime_3000000102527,by decide +kernel,23,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000102527+(fibPair 23).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000102383 : RepresentsWith 3000000131209 3000000102383 := by
  refine ⟨prime_3000000102383,by decide +kernel,23,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000102383+(fibPair 23).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000076831 : RepresentsWith 3000000131209 3000000076831 := by
  refine ⟨prime_3000000076831,by decide +kernel,11,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000076831+(fibPair 11).1+(fibPair 13).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000076687 : RepresentsWith 3000000131209 3000000076687 := by
  refine ⟨prime_3000000076687,by decide +kernel,13,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000076687+(fibPair 13).1+(fibPair 13).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000006791 : RepresentsWith 3000000131209 3000000006791 := by
  refine ⟨prime_3000000006791,by decide +kernel,26,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000006791+(fibPair 26).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999988991 : RepresentsWith 3000000131209 2999999988991 := by
  refine ⟨prime_2999999988991,by decide +kernel,11,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999988991+(fibPair 11).1+(fibPair 14).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999988703 : RepresentsWith 3000000131209 2999999988703 := by
  refine ⟨prime_2999999988703,by decide +kernel,14,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999988703+(fibPair 14).1+(fibPair 14).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999616811 : RepresentsWith 3000000131209 2999999616811 := by
  refine ⟨prime_2999999616811,by decide +kernel,29,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999616811+(fibPair 29).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999562691 : RepresentsWith 3000000131209 2999999562691 := by
  refine ⟨prime_2999999562691,by decide +kernel,29,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999562691+(fibPair 29).1+(fibPair 13).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999156807 : RepresentsWith 3000000131209 2999999156807 := by
  refine ⟨prime_2999999156807,by decide +kernel,13,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999156807+(fibPair 13).1+(fibPair 16).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999156663 : RepresentsWith 3000000131209 2999999156663 := by
  refine ⟨prime_2999999156663,by decide +kernel,14,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999156663+(fibPair 14).1+(fibPair 16).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999139329 : RepresentsWith 3000000131209 2999999139329 := by
  refine ⟨prime_2999999139329,by decide +kernel,22,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999139329+(fibPair 22).1+(fibPair 16).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999997580711 : RepresentsWith 3000000131209 2999997580711 := by
  refine ⟨prime_2999997580711,by decide +kernel,11,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999997580711+(fibPair 11).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999997580423 : RepresentsWith 3000000131209 2999997580423 := by
  refine ⟨prime_2999997580423,by decide +kernel,14,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999997580423+(fibPair 14).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999997576619 : RepresentsWith 3000000131209 2999997576619 := by
  refine ⟨prime_2999997576619,by decide +kernel,19,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999997576619+(fibPair 19).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999994428297 : RepresentsWith 3000000131209 2999994428297 := by
  refine ⟨prime_2999994428297,by decide +kernel,34,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999994428297+(fibPair 34).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999990895823 : RepresentsWith 3000000131209 2999990895823 := by
  refine ⟨prime_2999990895823,by decide +kernel,35,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999990895823+(fibPair 35).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982650447 : RepresentsWith 3000000131209 2999982650447 := by
  refine ⟨prime_2999982650447,by decide +kernel,2,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982650447+(fibPair 2).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982650443 : RepresentsWith 3000000131209 2999982650443 := by
  refine ⟨prime_2999982650443,by decide +kernel,5,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982650443+(fibPair 5).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982648851 : RepresentsWith 3000000131209 2999982648851 := by
  refine ⟨prime_2999982648851,by decide +kernel,17,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982648851+(fibPair 17).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982632737 : RepresentsWith 3000000131209 2999982632737 := by
  refine ⟨prime_2999982632737,by decide +kernel,22,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982632737+(fibPair 22).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999982575423 : RepresentsWith 3000000131209 2999982575423 := by
  refine ⟨prime_2999982575423,by decide +kernel,25,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 25).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999982575423+(fibPair 25).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999981304179 : RepresentsWith 3000000131209 2999981304179 := by
  refine ⟨prime_2999981304179,by decide +kernel,31,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999981304179+(fibPair 31).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999975973391 : RepresentsWith 3000000131209 2999975973391 := by
  refine ⟨prime_2999975973391,by decide +kernel,37,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999975973391+(fibPair 37).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999975970367 : RepresentsWith 3000000131209 2999975970367 := by
  refine ⟨prime_2999975970367,by decide +kernel,37,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999975970367+(fibPair 37).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999973422983 : RepresentsWith 3000000131209 2999973422983 := by
  refine ⟨prime_2999973422983,by decide +kernel,37,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999973422983+(fibPair 37).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999954365981 : RepresentsWith 3000000131209 2999954365981 := by
  refine ⟨prime_2999954365981,by decide +kernel,4,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 4).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999954365981+(fibPair 4).1+(fibPair 20).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999954048173 : RepresentsWith 3000000131209 2999954048173 := by
  refine ⟨prime_2999954048173,by decide +kernel,28,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 28).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999954048173+(fibPair 28).1+(fibPair 20).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999943562279 : RepresentsWith 3000000131209 2999943562279 := by
  refine ⟨prime_2999943562279,by decide +kernel,38,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999943562279+(fibPair 38).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999930208167 : RepresentsWith 3000000131209 2999930208167 := by
  refine ⟨prime_2999930208167,by decide +kernel,37,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999930208167+(fibPair 37).1+(fibPair 20).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999852031829 : RepresentsWith 3000000131209 2999852031829 := by
  refine ⟨prime_2999852031829,by decide +kernel,40,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 40).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999852031829+(fibPair 40).1+(fibPair 20).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999834551067 : RepresentsWith 3000000131209 2999834551067 := by
  refine ⟨prime_2999834551067,by decide +kernel,41,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999834551067+(fibPair 41).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999834550899 : RepresentsWith 3000000131209 2999834550899 := by
  refine ⟨prime_2999834550899,by decide +kernel,41,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999834550899+(fibPair 41).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999834496779 : RepresentsWith 3000000131209 2999834496779 := by
  refine ⟨prime_2999834496779,by decide +kernel,41,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999834496779+(fibPair 41).1+(fibPair 13).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999686433977 : RepresentsWith 3000000131209 2999686433977 := by
  refine ⟨prime_2999686433977,by decide +kernel,22,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999686433977+(fibPair 22).1+(fibPair 22).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999685937459 : RepresentsWith 3000000131209 2999685937459 := by
  refine ⟨prime_2999685937459,by decide +kernel,29,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999685937459+(fibPair 29).1+(fibPair 22).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999677224223 : RepresentsWith 3000000131209 2999677224223 := by
  refine ⟨prime_2999677224223,by decide +kernel,35,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999677224223+(fibPair 35).1+(fibPair 22).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566636763 : RepresentsWith 3000000131209 2999566636763 := by
  refine ⟨prime_2999566636763,by decide +kernel,43,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566636763+(fibPair 43).1+(fibPair 4).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566636603 : RepresentsWith 3000000131209 2999566636603 := by
  refine ⟨prime_2999566636603,by decide +kernel,43,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566636603+(fibPair 43).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566636331 : RepresentsWith 3000000131209 2999566636331 := by
  refine ⟨prime_2999566636331,by decide +kernel,43,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566636331+(fibPair 43).1+(fibPair 8).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999566633747 : RepresentsWith 3000000131209 2999566633747 := by
  refine ⟨prime_2999566633747,by decide +kernel,43,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999566633747+(fibPair 43).1+(fibPair 10).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999565662603 : RepresentsWith 3000000131209 2999565662603 := by
  refine ⟨prime_2999565662603,by decide +kernel,43,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999565662603+(fibPair 43).1+(fibPair 16).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999178903379 : RepresentsWith 3000000131209 2999178903379 := by
  refine ⟨prime_2999178903379,by decide +kernel,19,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 19).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999178903379+(fibPair 19).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999177561291 : RepresentsWith 3000000131209 2999177561291 := by
  refine ⟨prime_2999177561291,by decide +kernel,31,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 31).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999177561291+(fibPair 31).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999139819391 : RepresentsWith 3000000131209 2999139819391 := by
  refine ⟨prime_2999139819391,by decide +kernel,38,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999139819391+(fibPair 38).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999013327419 : RepresentsWith 3000000131209 2999013327419 := by
  refine ⟨prime_2999013327419,by decide +kernel,41,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999013327419+(fibPair 41).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998161268897 : RepresentsWith 3000000131209 2998161268897 := by
  refine ⟨prime_2998161268897,by decide +kernel,46,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998161268897+(fibPair 46).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997028774007 : RepresentsWith 3000000131209 2997028774007 := by
  refine ⟨prime_2997028774007,by decide +kernel,47,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997028774007+(fibPair 47).1+(fibPair 14).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2996207692487 : RepresentsWith 3000000131209 2996207692487 := by
  refine ⟨prime_2996207692487,by decide +kernel,47,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2996207692487+(fibPair 47).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994371380579 : RepresentsWith 3000000131209 2994371380579 := by
  refine ⟨prime_2994371380579,by decide +kernel,5,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994371380579+(fibPair 5).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994371378987 : RepresentsWith 3000000131209 2994371378987 := by
  refine ⟨prime_2994371378987,by decide +kernel,17,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994371378987+(fibPair 17).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994371351927 : RepresentsWith 3000000131209 2994371351927 := by
  refine ⟨prime_2994371351927,by decide +kernel,23,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994371351927+(fibPair 23).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994362153119 : RepresentsWith 3000000131209 2994362153119 := by
  refine ⟨prime_2994362153119,by decide +kernel,35,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994362153119+(fibPair 35).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992535068681 : RepresentsWith 3000000131209 2992535068681 := by
  refine ⟨prime_2992535068681,by decide +kernel,46,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992535068681+(fibPair 46).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992221389159 : RepresentsWith 3000000131209 2992221389159 := by
  refine ⟨prime_2992221389159,by decide +kernel,49,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992221389159+(fibPair 49).1+(fibPair 2).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992218838751 : RepresentsWith 3000000131209 2992218838751 := by
  refine ⟨prime_2992218838751,by decide +kernel,49,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992218838751+(fibPair 49).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992203908399 : RepresentsWith 3000000131209 2992203908399 := by
  refine ⟨prime_2992203908399,by decide +kernel,49,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992203908399+(fibPair 49).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2991907709639 : RepresentsWith 3000000131209 2991907709639 := by
  refine ⟨prime_2991907709639,by decide +kernel,49,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2991907709639+(fibPair 49).1+(fibPair 22).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2991400165511 : RepresentsWith 3000000131209 2991400165511 := by
  refine ⟨prime_2991400165511,by decide +kernel,49,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2991400165511+(fibPair 49).1+(fibPair 23).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2987396381423 : RepresentsWith 3000000131209 2987396381423 := by
  refine ⟨prime_2987396381423,by decide +kernel,50,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2987396381423+(fibPair 50).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985263870747 : RepresentsWith 3000000131209 2985263870747 := by
  refine ⟨prime_2985263870747,by decide +kernel,7,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985263870747+(fibPair 7).1+(fibPair 26).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985263749367 : RepresentsWith 3000000131209 2985263749367 := by
  refine ⟨prime_2985263749367,by decide +kernel,26,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985263749367+(fibPair 26).1+(fibPair 26).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985258167873 : RepresentsWith 3000000131209 2985258167873 := by
  refine ⟨prime_2985258167873,by decide +kernel,34,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985258167873+(fibPair 34).1+(fibPair 26).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2984830376323 : RepresentsWith 3000000131209 2984830376323 := by
  refine ⟨prime_2984830376323,by decide +kernel,43,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2984830376323+(fibPair 43).1+(fibPair 26).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2983427558857 : RepresentsWith 3000000131209 2983427558857 := by
  refine ⟨prime_2983427558857,by decide +kernel,46,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2983427558857+(fibPair 46).1+(fibPair 26).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2981785111559 : RepresentsWith 3000000131209 2981785111559 := by
  refine ⟨prime_2981785111559,by decide +kernel,50,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2981785111559+(fibPair 50).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683840011 : RepresentsWith 3000000131209 2946683840011 := by
  refine ⟨prime_2946683840011,by decide +kernel,53,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683840011+(fibPair 53).1+(fibPair 5).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946683839867 : RepresentsWith 3000000131209 2946683839867 := by
  refine ⟨prime_2946683839867,by decide +kernel,53,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946683839867+(fibPair 53).1+(fibPair 7).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2941055089411 : RepresentsWith 3000000131209 2941055089411 := by
  refine ⟨prime_2941055089411,by decide +kernel,53,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2941055089411+(fibPair 53).1+(fibPair 25).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898996299483 : RepresentsWith 3000000131209 2898996299483 := by
  refine ⟨prime_2898996299483,by decide +kernel,5,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898996299483+(fibPair 5).1+(fibPair 28).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898996299399 : RepresentsWith 3000000131209 2898996299399 := by
  refine ⟨prime_2898996299399,by decide +kernel,11,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898996299399+(fibPair 11).1+(fibPair 28).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898995981677 : RepresentsWith 3000000131209 2898995981677 := by
  refine ⟨prime_2898995981677,by decide +kernel,28,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 28).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898995981677+(fibPair 28).1+(fibPair 28).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898972141671 : RepresentsWith 3000000131209 2898972141671 := by
  refine ⟨prime_2898972141671,by decide +kernel,37,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898972141671+(fibPair 37).1+(fibPair 28).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898562805051 : RepresentsWith 3000000131209 2898562805051 := by
  refine ⟨prime_2898562805051,by decide +kernel,43,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898562805051+(fibPair 43).1+(fibPair 28).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2860416260843 : RepresentsWith 3000000131209 2860416260843 := by
  refine ⟨prime_2860416260843,by decide +kernel,55,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 55).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2860416260843+(fibPair 55).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735568666763 : RepresentsWith 3000000131209 2735568666763 := by
  refine ⟨prime_2735568666763,by decide +kernel,5,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 5).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735568666763+(fibPair 5).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735568666679 : RepresentsWith 3000000131209 2735568666679 := by
  refine ⟨prime_2735568666679,by decide +kernel,11,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735568666679+(fibPair 11).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735568665171 : RepresentsWith 3000000131209 2735568665171 := by
  refine ⟨prime_2735568665171,by decide +kernel,17,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 17).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735568665171+(fibPair 17).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735559439303 : RepresentsWith 3000000131209 2735559439303 := by
  refine ⟨prime_2735559439303,by decide +kernel,35,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735559439303+(fibPair 35).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735529578599 : RepresentsWith 3000000131209 2735529578599 := by
  refine ⟨prime_2735529578599,by decide +kernel,38,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735529578599+(fibPair 38).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735135172331 : RepresentsWith 3000000131209 2735135172331 := by
  refine ⟨prime_2735135172331,by decide +kernel,43,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735135172331+(fibPair 43).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408713347041 : RepresentsWith 3000000131209 2408713347041 := by
  refine ⟨prime_2408713347041,by decide +kernel,58,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408713347041+(fibPair 58).1+(fibPair 13).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408695920569 : RepresentsWith 3000000131209 2408695920569 := by
  refine ⟨prime_2408695920569,by decide +kernel,58,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408695920569+(fibPair 58).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2144281936889 : RepresentsWith 3000000131209 2144281936889 := by
  refine ⟨prime_2144281936889,by decide +kernel,58,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2144281936889+(fibPair 58).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043278097247 : RepresentsWith 3000000131209 2043278097247 := by
  refine ⟨prime_2043278097247,by decide +kernel,59,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043278097247+(fibPair 59).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043275554759 : RepresentsWith 3000000131209 2043275554759 := by
  refine ⟨prime_2043275554759,by decide +kernel,59,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043275554759+(fibPair 59).1+(fibPair 17).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187559396619 : RepresentsWith 3000000131209 1187559396619 := by
  refine ⟨prime_1187559396619,by decide +kernel,29,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187559396619+(fibPair 29).1+(fibPair 31).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187550683383 : RepresentsWith 3000000131209 1187550683383 := by
  refine ⟨prime_1187550683383,by decide +kernel,35,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 35).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187550683383+(fibPair 35).1+(fibPair 31).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187520822679 : RepresentsWith 3000000131209 1187520822679 := by
  refine ⟨prime_1187520822679,by decide +kernel,38,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187520822679+(fibPair 38).1+(fibPair 31).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_596273180969 : RepresentsWith 3000000131209 596273180969 := by
  refine ⟨prime_596273180969,by decide +kernel,58,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 596273180969+(fibPair 58).1+(fibPair 31).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495269348807 : RepresentsWith 3000000131209 495269348807 := by
  refine ⟨prime_495269348807,by decide +kernel,61,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495269348807+(fibPair 61).1+(fibPair 8).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495269341327 : RepresentsWith 3000000131209 495269341327 := by
  refine ⟨prime_495269341327,by decide +kernel,61,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495269341327+(fibPair 61).1+(fibPair 11).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495268375079 : RepresentsWith 3000000131209 495268375079 := by
  refine ⟨prime_495268375079,by decide +kernel,61,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495268375079+(fibPair 61).1+(fibPair 16).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495251868487 : RepresentsWith 3000000131209 495251868487 := by
  refine ⟨prime_495251868487,by decide +kernel,61,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495251868487+(fibPair 61).1+(fibPair 19).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_230837884807 : RepresentsWith 3000000131209 230837884807 := by
  refine ⟨prime_230837884807,by decide +kernel,61,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 230837884807+(fibPair 61).1+(fibPair 29).1^2=3000000131209 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000000131209 p ↔ p∈[3000000131207,3000000131171,3000000131129,3000000131039,3000000130951,3000000130763,3000000130663,3000000130213,3000000129781,3000000129443,3000000128183,3000000128171,3000000127807,3000000127027,3000000124003,3000000121691,3000000119107,3000000113497,3000000113329,3000000102527,3000000102383,3000000076831,3000000076687,3000000006791,2999999988991,2999999988703,2999999616811,2999999562691,2999999156807,2999999156663,2999999139329,2999997580711,2999997580423,2999997576619,2999994428297,2999990895823,2999982650447,2999982650443,2999982648851,2999982632737,2999982575423,2999981304179,2999975973391,2999975970367,2999973422983,2999954365981,2999954048173,2999943562279,2999930208167,2999852031829,2999834551067,2999834550899,2999834496779,2999686433977,2999685937459,2999677224223,2999566636763,2999566636603,2999566636331,2999566633747,2999565662603,2999178903379,2999177561291,2999139819391,2999013327419,2998161268897,2997028774007,2996207692487,2994371380579,2994371378987,2994371351927,2994362153119,2992535068681,2992221389159,2992218838751,2992203908399,2991907709639,2991400165511,2987396381423,2985263870747,2985263749367,2985258167873,2984830376323,2983427558857,2981785111559,2946683840011,2946683839867,2941055089411,2898996299483,2898996299399,2898995981677,2898972141671,2898562805051,2860416260843,2735568666763,2735568666679,2735568665171,2735559439303,2735529578599,2735135172331,2408713347041,2408695920569,2144281936889,2043278097247,2043275554759,1187559396619,1187550683383,1187520822679,596273180969,495269348807,495269341327,495268375079,495251868487,230837884807] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000000131207
    · exact witness_3000000131171
    · exact witness_3000000131129
    · exact witness_3000000131039
    · exact witness_3000000130951
    · exact witness_3000000130763
    · exact witness_3000000130663
    · exact witness_3000000130213
    · exact witness_3000000129781
    · exact witness_3000000129443
    · exact witness_3000000128183
    · exact witness_3000000128171
    · exact witness_3000000127807
    · exact witness_3000000127027
    · exact witness_3000000124003
    · exact witness_3000000121691
    · exact witness_3000000119107
    · exact witness_3000000113497
    · exact witness_3000000113329
    · exact witness_3000000102527
    · exact witness_3000000102383
    · exact witness_3000000076831
    · exact witness_3000000076687
    · exact witness_3000000006791
    · exact witness_2999999988991
    · exact witness_2999999988703
    · exact witness_2999999616811
    · exact witness_2999999562691
    · exact witness_2999999156807
    · exact witness_2999999156663
    · exact witness_2999999139329
    · exact witness_2999997580711
    · exact witness_2999997580423
    · exact witness_2999997576619
    · exact witness_2999994428297
    · exact witness_2999990895823
    · exact witness_2999982650447
    · exact witness_2999982650443
    · exact witness_2999982648851
    · exact witness_2999982632737
    · exact witness_2999982575423
    · exact witness_2999981304179
    · exact witness_2999975973391
    · exact witness_2999975970367
    · exact witness_2999973422983
    · exact witness_2999954365981
    · exact witness_2999954048173
    · exact witness_2999943562279
    · exact witness_2999930208167
    · exact witness_2999852031829
    · exact witness_2999834551067
    · exact witness_2999834550899
    · exact witness_2999834496779
    · exact witness_2999686433977
    · exact witness_2999685937459
    · exact witness_2999677224223
    · exact witness_2999566636763
    · exact witness_2999566636603
    · exact witness_2999566636331
    · exact witness_2999566633747
    · exact witness_2999565662603
    · exact witness_2999178903379
    · exact witness_2999177561291
    · exact witness_2999139819391
    · exact witness_2999013327419
    · exact witness_2998161268897
    · exact witness_2997028774007
    · exact witness_2996207692487
    · exact witness_2994371380579
    · exact witness_2994371378987
    · exact witness_2994371351927
    · exact witness_2994362153119
    · exact witness_2992535068681
    · exact witness_2992221389159
    · exact witness_2992218838751
    · exact witness_2992203908399
    · exact witness_2991907709639
    · exact witness_2991400165511
    · exact witness_2987396381423
    · exact witness_2985263870747
    · exact witness_2985263749367
    · exact witness_2985258167873
    · exact witness_2984830376323
    · exact witness_2983427558857
    · exact witness_2981785111559
    · exact witness_2946683840011
    · exact witness_2946683839867
    · exact witness_2941055089411
    · exact witness_2898996299483
    · exact witness_2898996299399
    · exact witness_2898995981677
    · exact witness_2898972141671
    · exact witness_2898562805051
    · exact witness_2860416260843
    · exact witness_2735568666763
    · exact witness_2735568666679
    · exact witness_2735568665171
    · exact witness_2735559439303
    · exact witness_2735529578599
    · exact witness_2735135172331
    · exact witness_2408713347041
    · exact witness_2408695920569
    · exact witness_2144281936889
    · exact witness_2043278097247
    · exact witness_2043275554759
    · exact witness_1187559396619
    · exact witness_1187550683383
    · exact witness_1187520822679
    · exact witness_596273180969
    · exact witness_495269348807
    · exact witness_495269341327
    · exact witness_495268375079
    · exact witness_495251868487
    · exact witness_230837884807

theorem count_distinct : ([3000000131207,3000000131171,3000000131129,3000000131039,3000000130951,3000000130763,3000000130663,3000000130213,3000000129781,3000000129443,3000000128183,3000000128171,3000000127807,3000000127027,3000000124003,3000000121691,3000000119107,3000000113497,3000000113329,3000000102527,3000000102383,3000000076831,3000000076687,3000000006791,2999999988991,2999999988703,2999999616811,2999999562691,2999999156807,2999999156663,2999999139329,2999997580711,2999997580423,2999997576619,2999994428297,2999990895823,2999982650447,2999982650443,2999982648851,2999982632737,2999982575423,2999981304179,2999975973391,2999975970367,2999973422983,2999954365981,2999954048173,2999943562279,2999930208167,2999852031829,2999834551067,2999834550899,2999834496779,2999686433977,2999685937459,2999677224223,2999566636763,2999566636603,2999566636331,2999566633747,2999565662603,2999178903379,2999177561291,2999139819391,2999013327419,2998161268897,2997028774007,2996207692487,2994371380579,2994371378987,2994371351927,2994362153119,2992535068681,2992221389159,2992218838751,2992203908399,2991907709639,2991400165511,2987396381423,2985263870747,2985263749367,2985258167873,2984830376323,2983427558857,2981785111559,2946683840011,2946683839867,2941055089411,2898996299483,2898996299399,2898995981677,2898972141671,2898562805051,2860416260843,2735568666763,2735568666679,2735568665171,2735559439303,2735529578599,2735135172331,2408713347041,2408695920569,2144281936889,2043278097247,2043275554759,1187559396619,1187550683383,1187520822679,596273180969,495269348807,495269341327,495268375079,495251868487,230837884807] : List ℕ).Nodup ∧ ([3000000131207,3000000131171,3000000131129,3000000131039,3000000130951,3000000130763,3000000130663,3000000130213,3000000129781,3000000129443,3000000128183,3000000128171,3000000127807,3000000127027,3000000124003,3000000121691,3000000119107,3000000113497,3000000113329,3000000102527,3000000102383,3000000076831,3000000076687,3000000006791,2999999988991,2999999988703,2999999616811,2999999562691,2999999156807,2999999156663,2999999139329,2999997580711,2999997580423,2999997576619,2999994428297,2999990895823,2999982650447,2999982650443,2999982648851,2999982632737,2999982575423,2999981304179,2999975973391,2999975970367,2999973422983,2999954365981,2999954048173,2999943562279,2999930208167,2999852031829,2999834551067,2999834550899,2999834496779,2999686433977,2999685937459,2999677224223,2999566636763,2999566636603,2999566636331,2999566633747,2999565662603,2999178903379,2999177561291,2999139819391,2999013327419,2998161268897,2997028774007,2996207692487,2994371380579,2994371378987,2994371351927,2994362153119,2992535068681,2992221389159,2992218838751,2992203908399,2991907709639,2991400165511,2987396381423,2985263870747,2985263749367,2985258167873,2984830376323,2983427558857,2981785111559,2946683840011,2946683839867,2941055089411,2898996299483,2898996299399,2898995981677,2898972141671,2898562805051,2860416260843,2735568666763,2735568666679,2735568665171,2735559439303,2735529578599,2735135172331,2408713347041,2408695920569,2144281936889,2043278097247,2043275554759,1187559396619,1187550683383,1187520822679,596273180969,495269348807,495269341327,495268375079,495251868487,230837884807] : List ℕ).length=114 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000000131209
