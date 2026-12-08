import FourthWindowKernel
import FourthWindowPrimes

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindow.FourthWindow3000002643646
open A154258.FourthWindowPrimes

private def cert : ℕ → ℕ → ℕ
  | 2 => fun j => match j with
    | 3 => 9767
    | 6 => 23
    | 12 => 3
    | 15 => 5
    | 18 => 23
    | 24 => 3
    | 27 => 53
    | 30 => 5
    | _ => 1
  | 3 => fun j => match j with
    | 2 => 334751
    | 4 => 5
    | 5 => 223
    | 7 => 5
    | 8 => 29
    | 10 => 337
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 19 => 257
    | 20 => 29
    | 22 => 29
    | 23 => 5
    | 25 => 53
    | 26 => 5
    | 28 => 53
    | 29 => 53
    | _ => 1
  | 4 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 761
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 887
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 5 => fun j => match j with
    | 3 => 31
    | 6 => 43
    | 9 => 5
    | 12 => 5
    | 15 => 11
    | 18 => 5
    | 21 => 5
    | 24 => 53
    | 27 => 31
    | 30 => 53
    | _ => 1
  | 6 => fun j => match j with
    | 2 => 31
    | 4 => 317
    | 5 => 541
    | 7 => 13
    | 8 => 7
    | 10 => 11
    | 11 => 271
    | 13 => 2719
    | 14 => 13
    | 16 => 7
    | 20 => 11
    | 22 => 190537
    | 23 => 37
    | 28 => 13
    | 29 => 31
    | 31 => 31
    | _ => 1
  | 7 => fun j => match j with
    | 3 => 317
    | 6 => 8663
    | 9 => 23
    | 12 => 3
    | 15 => 23
    | 18 => 602743
    | 21 => 29
    | 24 => 3
    | 27 => 89
    | _ => 1
  | 8 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 151
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 11
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 9 => fun j => match j with
    | 4 => 3
    | 7 => 13
    | 8 => 3
    | 10 => 103
    | 13 => 13907
    | 14 => 13
    | 16 => 3
    | 17 => 23
    | 19 => 67
    | 20 => 3
    | 22 => 173
    | 23 => 409
    | 25 => 89
    | 26 => 601
    | 28 => 3
    | 31 => 23
    | _ => 1
  | 10 => fun j => match j with
    | 9 => 5
    | 12 => 3
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 30 => 43
    | _ => 1
  | 11 => fun j => match j with
    | 3 => 67
    | 6 => 29
    | 18 => 24551
    | 30 => 1019
    | _ => 1
  | 12 => fun j => match j with
    | 2 => 3
    | 4 => 29
    | 5 => 3
    | 7 => 3
    | 8 => 43
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 17 => 3
    | 19 => 3
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 7639
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 13 => fun j => match j with
    | 3 => 1559
    | 6 => 639011
    | 9 => 20731
    | 12 => 281
    | 15 => 967
    | 18 => 13
    | 24 => 13
    | 30 => 227
    | _ => 1
  | 14 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 12 => 7
    | 15 => 491
    | 18 => 2897
    | 21 => 59
    | 24 => 5
    | 27 => 5
    | 30 => 62597
    | _ => 1
  | 15 => fun j => match j with
    | 2 => 5
    | 4 => 3
    | 5 => 11
    | 8 => 3
    | 10 => 13
    | 11 => 5
    | 13 => 67
    | 14 => 131059
    | 16 => 3
    | 17 => 100913
    | 19 => 5
    | 20 => 3
    | 22 => 5
    | 25 => 11
    | 26 => 8969
    | 28 => 3
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 16 => fun j => match j with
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
  | 17 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 176809
    | 12 => 3
    | 15 => 2213
    | 18 => 67
    | 21 => 977
    | 24 => 3
    | 27 => 5
    | 30 => 6977
    | _ => 1
  | 18 => fun j => match j with
    | 4 => 3
    | 5 => 149
    | 7 => 176809
    | 8 => 3
    | 10 => 6037
    | 14 => 11
    | 16 => 3
    | 19 => 2113
    | 20 => 3
    | 22 => 457
    | 25 => 71
    | 26 => 11
    | 28 => 3
    | 29 => 3943
    | 31 => 15809
    | _ => 1
  | 19 => fun j => match j with
    | 3 => 239
    | 6 => 12041
    | 9 => 14939
    | 12 => 1511
    | 15 => 5
    | 18 => 37
    | 21 => 13
    | 24 => 239
    | 27 => 347
    | 30 => 5
    | _ => 1
  | 20 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 31
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 21 => fun j => match j with
    | 2 => 67
    | 4 => 59
    | 5 => 5
    | 7 => 29
    | 8 => 101
    | 10 => 5
    | 13 => 59
    | 14 => 739
    | 16 => 149
    | 17 => 491
    | 20 => 5
    | 22 => 953
    | 23 => 17659
    | 25 => 5
    | 26 => 1801
    | 28 => 929
    | 29 => 9013
    | _ => 1
  | 22 => fun j => match j with
    | 3 => 19
    | 6 => 23
    | 12 => 121507
    | 15 => 5
    | 18 => 23
    | 21 => 19
    | 24 => 7
    | 30 => 5
    | _ => 1
  | 23 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 3299
    | 12 => 3
    | 15 => 38567
    | 18 => 181
    | 24 => 3
    | 27 => 5
    | _ => 1
  | 24 => fun j => match j with
    | 2 => 3
    | 4 => 1239247
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 2557
    | 17 => 3
    | 19 => 3
    | 20 => 59
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 2657
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 25 => fun j => match j with
    | 3 => 31
    | 6 => 29
    | 9 => 5
    | 12 => 3
    | 15 => 11
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 31
    | 30 => 131
    | _ => 1
  | 26 => fun j => match j with
    | 3 => 457339
    | 9 => 211
    | 12 => 3
    | 18 => 13
    | 21 => 379
    | 24 => 3
    | 27 => 37
    | 30 => 11
    | _ => 1
  | 27 => fun j => match j with
    | 2 => 53
    | 4 => 24953
    | 7 => 643927
    | 8 => 31
    | 13 => 346529
    | 14 => 1753
    | 16 => 167
    | 20 => 109
    | 22 => 31
    | 23 => 1097
    | 26 => 241919
    | 31 => 577
    | _ => 1
  | 28 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 1753
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 11
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 29 => fun j => match j with
    | 3 => 73
    | 9 => 277
    | 12 => 73
    | 18 => 571
    | 21 => 67
    | 27 => 2081
    | 30 => 18587
    | _ => 1
  | 30 => fun j => match j with
    | 2 => 5
    | 4 => 7
    | 7 => 103
    | 8 => 5
    | 10 => 521
    | 11 => 5
    | 14 => 179
    | 16 => 23
    | 17 => 43
    | 19 => 5
    | 20 => 7
    | 22 => 5
    | 23 => 83
    | 25 => 1753
    | 26 => 31
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 31 => fun j => match j with
    | 3 => 503
    | 6 => 29
    | 9 => 15289
    | 12 => 3
    | 15 => 487
    | 18 => 300323
    | 21 => 1013
    | 24 => 3
    | 27 => 9239
    | 30 => 8273
    | _ => 1
  | 32 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 109
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 33 => fun j => match j with
    | 2 => 125731
    | 4 => 3
    | 7 => 81197
    | 8 => 3
    | 10 => 802121
    | 11 => 79
    | 16 => 3
    | 20 => 3
    | 22 => 31
    | 23 => 71
    | 25 => 643
    | 26 => 83
    | 28 => 3
    | 31 => 10193
    | _ => 1
  | 34 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 83
    | 12 => 3
    | 21 => 13
    | 24 => 3
    | 27 => 5
    | 30 => 43
    | _ => 1
  | 35 => fun j => match j with
    | 3 => 31
    | 6 => 151
    | 9 => 5
    | 12 => 5
    | 15 => 11
    | 18 => 5
    | 21 => 5
    | 24 => 83
    | 27 => 31
    | 30 => 79
    | _ => 1
  | 36 => fun j => match j with
    | 2 => 3
    | 4 => 5
    | 5 => 3
    | 7 => 3
    | 8 => 383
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
    | 28 => 13
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 37 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 12 => 5531
    | 18 => 103
    | 21 => 13
    | 24 => 5
    | 27 => 5
    | 30 => 97
    | _ => 1
  | 38 => fun j => match j with
    | 6 => 11
    | 18 => 37
    | 21 => 37
    | 24 => 7
    | _ => 1
  | 39 => fun j => match j with
    | 2 => 8623
    | 4 => 3
    | 5 => 5
    | 7 => 23
    | 8 => 3
    | 10 => 5
    | 16 => 3
    | 17 => 23
    | 19 => 37
    | 20 => 3
    | 22 => 29
    | 23 => 1657
    | 25 => 5
    | 26 => 1002739
    | 28 => 3
    | 29 => 59
    | 31 => 23
    | _ => 1
  | 40 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 5
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 29
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 41 => fun j => match j with
    | 3 => 2099
    | 6 => 109
    | 9 => 23
    | 12 => 3
    | 15 => 5
    | 18 => 13
    | 21 => 17597
    | 24 => 3
    | 30 => 5
    | _ => 1
  | 42 => fun j => match j with
    | 2 => 139
    | 4 => 3
    | 5 => 5
    | 7 => 113
    | 8 => 3
    | 10 => 5
    | 11 => 39139
    | 16 => 3
    | 17 => 181
    | 19 => 17597
    | 20 => 3
    | 22 => 43
    | 25 => 5
    | 28 => 3
    | 29 => 83
    | 31 => 67
    | _ => 1
  | 43 => fun j => match j with
    | 3 => 5
    | 6 => 5
    | 9 => 709
    | 12 => 281
    | 18 => 13
    | 21 => 563
    | 24 => 5
    | 27 => 5
    | 30 => 79
    | _ => 1
  | 44 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 13
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 45 => fun j => match j with
    | 2 => 5
    | 5 => 11
    | 8 => 5
    | 11 => 5
    | 13 => 701
    | 14 => 37
    | 16 => 2347
    | 17 => 5021
    | 19 => 5
    | 20 => 29
    | 22 => 5
    | 25 => 11
    | 28 => 5
    | 29 => 5
    | 31 => 5
    | _ => 1
  | 46 => fun j => match j with
    | 3 => 20731
    | 9 => 71
    | 12 => 7
    | 15 => 97
    | 18 => 13729
    | 24 => 1061
    | 30 => 11
    | _ => 1
  | 47 => fun j => match j with
    | 6 => 23
    | 12 => 3
    | 15 => 139
    | 18 => 23
    | 21 => 13
    | 24 => 3
    | 27 => 1847
    | 30 => 23
    | _ => 1
  | 48 => fun j => match j with
    | 2 => 3
    | 4 => 11
    | 5 => 3
    | 7 => 3
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 16 => 11
    | 17 => 3
    | 19 => 3
    | 20 => 5
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 29
    | 29 => 3
    | 31 => 3
    | _ => 1
  | 49 => fun j => match j with
    | 6 => 23
    | 9 => 10139
    | 12 => 3
    | 15 => 67783
    | 18 => 23
    | 21 => 29
    | 24 => 3
    | 30 => 23
    | _ => 1
  | 50 => fun j => match j with
    | 3 => 239
    | 6 => 23
    | 9 => 5
    | 12 => 3
    | 15 => 149
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 30 => 23
    | _ => 1
  | 51 => fun j => match j with
    | 4 => 1265233
    | 5 => 89
    | 10 => 692779
    | 11 => 67
    | 13 => 37
    | 14 => 331
    | 16 => 1709
    | 17 => 89
    | 19 => 137
    | 20 => 643
    | 22 => 6619
    | 25 => 37
    | 26 => 149
    | 29 => 15809
    | 31 => 631
    | _ => 1
  | 52 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 2659
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 149
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 53 => fun j => match j with
    | 3 => 89
    | 6 => 29
    | 9 => 59
    | 12 => 67
    | 15 => 463
    | 21 => 43
    | 24 => 1213
    | 30 => 137
    | _ => 1
  | 54 => fun j => match j with
    | 2 => 53
    | 4 => 5
    | 5 => 211
    | 7 => 5
    | 8 => 7
    | 10 => 13
    | 13 => 5
    | 14 => 5
    | 16 => 5
    | 17 => 5
    | 20 => 109
    | 23 => 5
    | 26 => 5
    | 28 => 431
    | 29 => 71
    | _ => 1
  | 55 => fun j => match j with
    | 3 => 31
    | 6 => 112759
    | 9 => 5
    | 12 => 3
    | 15 => 11
    | 18 => 5
    | 21 => 5
    | 24 => 3
    | 27 => 31
    | 30 => 55171
    | _ => 1
  | 56 => fun j => match j with
    | 3 => 3
    | 6 => 3
    | 9 => 3
    | 12 => 149
    | 15 => 3
    | 18 => 3
    | 21 => 3
    | 24 => 5
    | 27 => 3
    | 30 => 3
    | _ => 1
  | 57 => fun j => match j with
    | 2 => 43
    | 4 => 3
    | 5 => 3719
    | 7 => 5
    | 8 => 3
    | 10 => 179
    | 11 => 276833
    | 13 => 5
    | 14 => 5
    | 16 => 3
    | 17 => 5
    | 20 => 3
    | 22 => 31
    | 23 => 5
    | 25 => 140191
    | 26 => 5
    | 28 => 3
    | 31 => 23
    | _ => 1
  | 58 => fun j => match j with
    | 3 => 19
    | 6 => 11
    | 12 => 3
    | 15 => 19
    | 18 => 43
    | 21 => 19
    | 24 => 3
    | 30 => 558431
    | _ => 1
  | 59 => fun j => match j with
    | 6 => 29
    | 15 => 5
    | 27 => 191
    | 30 => 5
    | _ => 1
  | 60 => fun j => match j with
    | 2 => 3
    | 4 => 31
    | 5 => 3
    | 7 => 3
    | 8 => 5
    | 10 => 3
    | 11 => 3
    | 13 => 3
    | 14 => 3
    | 17 => 3
    | 19 => 3
    | 20 => 43
    | 22 => 3
    | 23 => 3
    | 25 => 3
    | 26 => 3
    | 28 => 5
    | 29 => 3
    | _ => 1
  | 61 => fun j => match j with
    | 6 => 523
    | 9 => 53171
    | 15 => 5
    | 18 => 193
    | 27 => 159839
    | _ => 1
  | _ => fun _ => 1
private def data : Case := ⟨3000002643646,[3000002643611,3000002643587,3000002643527,3000002642867,3000002642489,3000002642401,3000002642113,3000002641061,3000002635723,3000002635691,3000002633141,3000002624779,3000002622821,3000002621923,3000002596837,3000002586773,3000002522189,3000002447203,3000002444203,3000002439307,3000002271491,3000002271457,3000002150153,3000002129353,3000001811581,3000001757317,3000001669333,3000000444601,3000000093229,3000000090653,2999999896819,2999999119043,2999999064779,2999998976939,2999996568659,2999990263703,2999985162877,2999985151939,2999984966467,2999981638307,2999978484673,2999978113729,2999963555473,2999963554321,2999963534741,2999963183377,2999956878277,2999939389739,2999939343371,2999939255531,2999882828729,2999882828641,2999882828497,2999882800073,2999734675061,2999734587221,2999568777109,2999301214177,2999181419387,2999181417413,2998913505701,2998867740467,2998867740307,2998867737451,2998166331679,2998046516827,2997852652133,2997852137993,2997031428569,2997031427417,2995195116229,2994373893013,2994373696603,2992223901593,2985266383189,2984998468901,2984131480027,2979637632571,2979637632403,2979637632131,2978816408923,2961422612867,2961422612833,2961422612689,2961422595211,2961383524753,2961257032781,2959586301019,2953643870873,2948836343897,2946679675417,2913735064453,2913717591613,2913421392853,2908106321749,2898998615507,2878633800851,2735571179171,2735570982787,2735567654627,2634549866723,2408715912611,2370135883043,2307712082033,2307712053389,2307672993877,2043280617601,2043280616449,2043280596869,2043273940549,2043160802689,2041130626181,1451992913557,1187562423283,1187562412339,1101294852013,495271861681,495271840949,495152046769,493121870261],cert⟩

private theorem checked : Checked data := by decide +kernel

theorem only_these {p : ℕ} (h : RepresentsWith 3000002643646 p) : p∈[3000002643611,3000002643587,3000002643527,3000002642867,3000002642489,3000002642401,3000002642113,3000002641061,3000002635723,3000002635691,3000002633141,3000002624779,3000002622821,3000002621923,3000002596837,3000002586773,3000002522189,3000002447203,3000002444203,3000002439307,3000002271491,3000002271457,3000002150153,3000002129353,3000001811581,3000001757317,3000001669333,3000000444601,3000000093229,3000000090653,2999999896819,2999999119043,2999999064779,2999998976939,2999996568659,2999990263703,2999985162877,2999985151939,2999984966467,2999981638307,2999978484673,2999978113729,2999963555473,2999963554321,2999963534741,2999963183377,2999956878277,2999939389739,2999939343371,2999939255531,2999882828729,2999882828641,2999882828497,2999882800073,2999734675061,2999734587221,2999568777109,2999301214177,2999181419387,2999181417413,2998913505701,2998867740467,2998867740307,2998867737451,2998166331679,2998046516827,2997852652133,2997852137993,2997031428569,2997031427417,2995195116229,2994373893013,2994373696603,2992223901593,2985266383189,2984998468901,2984131480027,2979637632571,2979637632403,2979637632131,2978816408923,2961422612867,2961422612833,2961422612689,2961422595211,2961383524753,2961257032781,2959586301019,2953643870873,2948836343897,2946679675417,2913735064453,2913717591613,2913421392853,2908106321749,2898998615507,2878633800851,2735571179171,2735570982787,2735567654627,2634549866723,2408715912611,2370135883043,2307712082033,2307712053389,2307672993877,2043280617601,2043280616449,2043280596869,2043273940549,2043160802689,2041130626181,1451992913557,1187562423283,1187562412339,1101294852013,495271861681,495271840949,495152046769,493121870261] :=
  complete (c:=data) checked (by decide +kernel) h

private theorem witness_3000002643611 : RepresentsWith 3000002643646 3000002643611 := by
  refine ⟨prime_3000002643611,by decide +kernel,9,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 9).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002643611+(fibPair 9).1+(fibPair 2).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002643587 : RepresentsWith 3000002643646 3000002643587 := by
  refine ⟨prime_3000002643587,by decide +kernel,10,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002643587+(fibPair 10).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002643527 : RepresentsWith 3000002643646 3000002643527 := by
  refine ⟨prime_3000002643527,by decide +kernel,10,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002643527+(fibPair 10).1+(fibPair 6).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002642867 : RepresentsWith 3000002643646 3000002642867 := by
  refine ⟨prime_3000002642867,by decide +kernel,15,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 15).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002642867+(fibPair 15).1+(fibPair 7).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002642489 : RepresentsWith 3000002643646 3000002642489 := by
  refine ⟨prime_3000002642489,by decide +kernel,2,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002642489+(fibPair 2).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002642401 : RepresentsWith 3000002643646 3000002642401 := by
  refine ⟨prime_3000002642401,by decide +kernel,11,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002642401+(fibPair 11).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002642113 : RepresentsWith 3000002643646 3000002642113 := by
  refine ⟨prime_3000002642113,by decide +kernel,14,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 14).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002642113+(fibPair 14).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002641061 : RepresentsWith 3000002643646 3000002641061 := by
  refine ⟨prime_3000002641061,by decide +kernel,18,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002641061+(fibPair 18).1+(fibPair 2).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002635723 : RepresentsWith 3000002643646 3000002635723 := by
  refine ⟨prime_3000002635723,by decide +kernel,3,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002635723+(fibPair 3).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002635691 : RepresentsWith 3000002643646 3000002635691 := by
  refine ⟨prime_3000002635691,by decide +kernel,9,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 9).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002635691+(fibPair 9).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002633141 : RepresentsWith 3000002643646 3000002633141 := by
  refine ⟨prime_3000002633141,by decide +kernel,18,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002633141+(fibPair 18).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002624779 : RepresentsWith 3000002643646 3000002624779 := by
  refine ⟨prime_3000002624779,by decide +kernel,22,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002624779+(fibPair 22).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002622821 : RepresentsWith 3000002643646 3000002622821 := by
  refine ⟨prime_3000002622821,by decide +kernel,11,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002622821+(fibPair 11).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002621923 : RepresentsWith 3000002643646 3000002621923 := by
  refine ⟨prime_3000002621923,by decide +kernel,16,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 16).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002621923+(fibPair 16).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002596837 : RepresentsWith 3000002643646 3000002596837 := by
  refine ⟨prime_3000002596837,by decide +kernel,24,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 24).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002596837+(fibPair 24).1+(fibPair 8).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002586773 : RepresentsWith 3000002643646 3000002586773 := by
  refine ⟨prime_3000002586773,by decide +kernel,18,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002586773+(fibPair 18).1+(fibPair 13).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002522189 : RepresentsWith 3000002643646 3000002522189 := by
  refine ⟨prime_3000002522189,by decide +kernel,26,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002522189+(fibPair 26).1+(fibPair 6).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002447203 : RepresentsWith 3000002643646 3000002447203 := by
  refine ⟨prime_3000002447203,by decide +kernel,27,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002447203+(fibPair 27).1+(fibPair 5).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002444203 : RepresentsWith 3000002643646 3000002444203 := by
  refine ⟨prime_3000002444203,by decide +kernel,27,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002444203+(fibPair 27).1+(fibPair 10).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002439307 : RepresentsWith 3000002643646 3000002439307 := by
  refine ⟨prime_3000002439307,by decide +kernel,27,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002439307+(fibPair 27).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002271491 : RepresentsWith 3000002643646 3000002271491 := by
  refine ⟨prime_3000002271491,by decide +kernel,10,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002271491+(fibPair 10).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002271457 : RepresentsWith 3000002643646 3000002271457 := by
  refine ⟨prime_3000002271457,by decide +kernel,11,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002271457+(fibPair 11).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002150153 : RepresentsWith 3000002643646 3000002150153 := by
  refine ⟨prime_3000002150153,by decide +kernel,26,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 26).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002150153+(fibPair 26).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000002129353 : RepresentsWith 3000002643646 3000002129353 := by
  refine ⟨prime_3000002129353,by decide +kernel,29,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000002129353+(fibPair 29).1+(fibPair 6).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000001811581 : RepresentsWith 3000002643646 3000001811581 := by
  refine ⟨prime_3000001811581,by decide +kernel,30,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000001811581+(fibPair 30).1+(fibPair 5).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000001757317 : RepresentsWith 3000002643646 3000001757317 := by
  refine ⟨prime_3000001757317,by decide +kernel,30,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 30).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000001757317+(fibPair 30).1+(fibPair 13).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000001669333 : RepresentsWith 3000002643646 3000001669333 := by
  refine ⟨prime_3000001669333,by decide +kernel,12,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 12).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000001669333+(fibPair 12).1+(fibPair 16).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000444601 : RepresentsWith 3000002643646 3000000444601 := by
  refine ⟨prime_3000000444601,by decide +kernel,32,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 32).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000444601+(fibPair 32).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000093229 : RepresentsWith 3000002643646 3000000093229 := by
  refine ⟨prime_3000000093229,by decide +kernel,6,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000093229+(fibPair 6).1+(fibPair 17).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_3000000090653 : RepresentsWith 3000002643646 3000000090653 := by
  refine ⟨prime_3000000090653,by decide +kernel,18,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 3000000090653+(fibPair 18).1+(fibPair 17).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999896819 : RepresentsWith 3000002643646 2999999896819 := by
  refine ⟨prime_2999999896819,by decide +kernel,27,17,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999896819+(fibPair 27).1+(fibPair 17).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999119043 : RepresentsWith 3000002643646 2999999119043 := by
  refine ⟨prime_2999999119043,by decide +kernel,33,5,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 5).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999119043+(fibPair 33).1+(fibPair 5).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999999064779 : RepresentsWith 3000002643646 2999999064779 := by
  refine ⟨prime_2999999064779,by decide +kernel,33,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999999064779+(fibPair 33).1+(fibPair 13).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999998976939 : RepresentsWith 3000002643646 2999998976939 := by
  refine ⟨prime_2999998976939,by decide +kernel,33,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999998976939+(fibPair 33).1+(fibPair 14).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999996568659 : RepresentsWith 3000002643646 2999996568659 := by
  refine ⟨prime_2999996568659,by decide +kernel,34,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999996568659+(fibPair 34).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999990263703 : RepresentsWith 3000002643646 2999990263703 := by
  refine ⟨prime_2999990263703,by decide +kernel,34,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 34).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999990263703+(fibPair 34).1+(fibPair 18).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999985162877 : RepresentsWith 3000002643646 2999985162877 := by
  refine ⟨prime_2999985162877,by decide +kernel,6,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999985162877+(fibPair 6).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999985151939 : RepresentsWith 3000002643646 2999985151939 := by
  refine ⟨prime_2999985151939,by decide +kernel,21,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999985151939+(fibPair 21).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999984966467 : RepresentsWith 3000002643646 2999984966467 := by
  refine ⟨prime_2999984966467,by decide +kernel,27,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999984966467+(fibPair 27).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999981638307 : RepresentsWith 3000002643646 2999981638307 := by
  refine ⟨prime_2999981638307,by decide +kernel,33,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999981638307+(fibPair 33).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999978484673 : RepresentsWith 3000002643646 2999978484673 := by
  refine ⟨prime_2999978484673,by decide +kernel,37,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999978484673+(fibPair 37).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999978113729 : RepresentsWith 3000002643646 2999978113729 := by
  refine ⟨prime_2999978113729,by decide +kernel,37,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 37).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999978113729+(fibPair 37).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999963555473 : RepresentsWith 3000002643646 2999963555473 := by
  refine ⟨prime_2999963555473,by decide +kernel,38,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999963555473+(fibPair 38).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999963554321 : RepresentsWith 3000002643646 2999963554321 := by
  refine ⟨prime_2999963554321,by decide +kernel,38,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999963554321+(fibPair 38).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999963534741 : RepresentsWith 3000002643646 2999963534741 := by
  refine ⟨prime_2999963534741,by decide +kernel,38,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999963534741+(fibPair 38).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999963183377 : RepresentsWith 3000002643646 2999963183377 := by
  refine ⟨prime_2999963183377,by decide +kernel,38,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999963183377+(fibPair 38).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999956878277 : RepresentsWith 3000002643646 2999956878277 := by
  refine ⟨prime_2999956878277,by decide +kernel,12,20,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 12).1 ∨ Odd (fibPair 20).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999956878277+(fibPair 12).1+(fibPair 20).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999939389739 : RepresentsWith 3000002643646 2999939389739 := by
  refine ⟨prime_2999939389739,by decide +kernel,39,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999939389739+(fibPair 39).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999939343371 : RepresentsWith 3000002643646 2999939343371 := by
  refine ⟨prime_2999939343371,by decide +kernel,39,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999939343371+(fibPair 39).1+(fibPair 13).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999939255531 : RepresentsWith 3000002643646 2999939255531 := by
  refine ⟨prime_2999939255531,by decide +kernel,39,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 39).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999939255531+(fibPair 39).1+(fibPair 14).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999882828729 : RepresentsWith 3000002643646 2999882828729 := by
  refine ⟨prime_2999882828729,by decide +kernel,2,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 2).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999882828729+(fibPair 2).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999882828641 : RepresentsWith 3000002643646 2999882828641 := by
  refine ⟨prime_2999882828641,by decide +kernel,11,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999882828641+(fibPair 11).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999882828497 : RepresentsWith 3000002643646 2999882828497 := by
  refine ⟨prime_2999882828497,by decide +kernel,13,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999882828497+(fibPair 13).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999882800073 : RepresentsWith 3000002643646 2999882800073 := by
  refine ⟨prime_2999882800073,by decide +kernel,23,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999882800073+(fibPair 23).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999734675061 : RepresentsWith 3000002643646 2999734675061 := by
  refine ⟨prime_2999734675061,by decide +kernel,42,13,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999734675061+(fibPair 42).1+(fibPair 13).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999734587221 : RepresentsWith 3000002643646 2999734587221 := by
  refine ⟨prime_2999734587221,by decide +kernel,42,14,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999734587221+(fibPair 42).1+(fibPair 14).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999568777109 : RepresentsWith 3000002643646 2999568777109 := by
  refine ⟨prime_2999568777109,by decide +kernel,43,15,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 43).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999568777109+(fibPair 43).1+(fibPair 15).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999301214177 : RepresentsWith 3000002643646 2999301214177 := by
  refine ⟨prime_2999301214177,by decide +kernel,44,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 44).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999301214177+(fibPair 44).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181419387 : RepresentsWith 3000002643646 2999181419387 := by
  refine ⟨prime_2999181419387,by decide +kernel,15,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 15).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181419387+(fibPair 15).1+(fibPair 23).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2999181417413 : RepresentsWith 3000002643646 2999181417413 := by
  refine ⟨prime_2999181417413,by decide +kernel,18,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 18).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2999181417413+(fibPair 18).1+(fibPair 23).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998913505701 : RepresentsWith 3000002643646 2998913505701 := by
  refine ⟨prime_2998913505701,by decide +kernel,42,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998913505701+(fibPair 42).1+(fibPair 23).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998867740467 : RepresentsWith 3000002643646 2998867740467 := by
  refine ⟨prime_2998867740467,by decide +kernel,45,4,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998867740467+(fibPair 45).1+(fibPair 4).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998867740307 : RepresentsWith 3000002643646 2998867740307 := by
  refine ⟨prime_2998867740307,by decide +kernel,45,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998867740307+(fibPair 45).1+(fibPair 7).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998867737451 : RepresentsWith 3000002643646 2998867737451 := by
  refine ⟨prime_2998867737451,by decide +kernel,45,10,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998867737451+(fibPair 45).1+(fibPair 10).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998166331679 : RepresentsWith 3000002643646 2998166331679 := by
  refine ⟨prime_2998166331679,by decide +kernel,46,6,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998166331679+(fibPair 46).1+(fibPair 6).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2998046516827 : RepresentsWith 3000002643646 2998046516827 := by
  refine ⟨prime_2998046516827,by decide +kernel,46,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2998046516827+(fibPair 46).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997852652133 : RepresentsWith 3000002643646 2997852652133 := by
  refine ⟨prime_2997852652133,by decide +kernel,11,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997852652133+(fibPair 11).1+(fibPair 24).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997852137993 : RepresentsWith 3000002643646 2997852137993 := by
  refine ⟨prime_2997852137993,by decide +kernel,29,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 29).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997852137993+(fibPair 29).1+(fibPair 24).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997031428569 : RepresentsWith 3000002643646 2997031428569 := by
  refine ⟨prime_2997031428569,by decide +kernel,47,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997031428569+(fibPair 47).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2997031427417 : RepresentsWith 3000002643646 2997031427417 := by
  refine ⟨prime_2997031427417,by decide +kernel,47,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 47).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2997031427417+(fibPair 47).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2995195116229 : RepresentsWith 3000002643646 2995195116229 := by
  refine ⟨prime_2995195116229,by decide +kernel,48,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 48).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2995195116229+(fibPair 48).1+(fibPair 8).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373893013 : RepresentsWith 3000002643646 2994373893013 := by
  refine ⟨prime_2994373893013,by decide +kernel,6,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373893013+(fibPair 6).1+(fibPair 25).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2994373696603 : RepresentsWith 3000002643646 2994373696603 := by
  refine ⟨prime_2994373696603,by decide +kernel,27,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2994373696603+(fibPair 27).1+(fibPair 25).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2992223901593 : RepresentsWith 3000002643646 2992223901593 := by
  refine ⟨prime_2992223901593,by decide +kernel,49,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2992223901593+(fibPair 49).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2985266383189 : RepresentsWith 3000002643646 2985266383189 := by
  refine ⟨prime_2985266383189,by decide +kernel,6,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 6).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2985266383189+(fibPair 6).1+(fibPair 26).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2984998468901 : RepresentsWith 3000002643646 2984998468901 := by
  refine ⟨prime_2984998468901,by decide +kernel,42,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 42).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2984998468901+(fibPair 42).1+(fibPair 26).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2984131480027 : RepresentsWith 3000002643646 2984131480027 := by
  refine ⟨prime_2984131480027,by decide +kernel,45,26,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 45).1 ∨ Odd (fibPair 26).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2984131480027+(fibPair 45).1+(fibPair 26).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2979637632571 : RepresentsWith 3000002643646 2979637632571 := by
  refine ⟨prime_2979637632571,by decide +kernel,51,2,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 2).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2979637632571+(fibPair 51).1+(fibPair 2).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2979637632403 : RepresentsWith 3000002643646 2979637632403 := by
  refine ⟨prime_2979637632403,by decide +kernel,51,7,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2979637632403+(fibPair 51).1+(fibPair 7).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2979637632131 : RepresentsWith 3000002643646 2979637632131 := by
  refine ⟨prime_2979637632131,by decide +kernel,51,8,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2979637632131+(fibPair 51).1+(fibPair 8).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2978816408923 : RepresentsWith 3000002643646 2978816408923 := by
  refine ⟨prime_2978816408923,by decide +kernel,51,23,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 23).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2978816408923+(fibPair 51).1+(fibPair 23).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961422612867 : RepresentsWith 3000002643646 2961422612867 := by
  refine ⟨prime_2961422612867,by decide +kernel,10,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 10).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961422612867+(fibPair 10).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961422612833 : RepresentsWith 3000002643646 2961422612833 := by
  refine ⟨prime_2961422612833,by decide +kernel,11,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 11).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961422612833+(fibPair 11).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961422612689 : RepresentsWith 3000002643646 2961422612689 := by
  refine ⟨prime_2961422612689,by decide +kernel,13,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 13).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961422612689+(fibPair 13).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961422595211 : RepresentsWith 3000002643646 2961422595211 := by
  refine ⟨prime_2961422595211,by decide +kernel,22,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 22).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961422595211+(fibPair 22).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961383524753 : RepresentsWith 3000002643646 2961383524753 := by
  refine ⟨prime_2961383524753,by decide +kernel,38,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961383524753+(fibPair 38).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2961257032781 : RepresentsWith 3000002643646 2961257032781 := by
  refine ⟨prime_2961257032781,by decide +kernel,41,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 41).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2961257032781+(fibPair 41).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2959586301019 : RepresentsWith 3000002643646 2959586301019 := by
  refine ⟨prime_2959586301019,by decide +kernel,46,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 46).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2959586301019+(fibPair 46).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2953643870873 : RepresentsWith 3000002643646 2953643870873 := by
  refine ⟨prime_2953643870873,by decide +kernel,49,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 49).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2953643870873+(fibPair 49).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2948836343897 : RepresentsWith 3000002643646 2948836343897 := by
  refine ⟨prime_2948836343897,by decide +kernel,50,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 50).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2948836343897+(fibPair 50).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2946679675417 : RepresentsWith 3000002643646 2946679675417 := by
  refine ⟨prime_2946679675417,by decide +kernel,53,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 53).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2946679675417+(fibPair 53).1+(fibPair 18).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913735064453 : RepresentsWith 3000002643646 2913735064453 := by
  refine ⟨prime_2913735064453,by decide +kernel,54,11,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913735064453+(fibPair 54).1+(fibPair 11).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913717591613 : RepresentsWith 3000002643646 2913717591613 := by
  refine ⟨prime_2913717591613,by decide +kernel,54,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913717591613+(fibPair 54).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2913421392853 : RepresentsWith 3000002643646 2913421392853 := by
  refine ⟨prime_2913421392853,by decide +kernel,54,22,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 22).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2913421392853+(fibPair 54).1+(fibPair 22).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2908106321749 : RepresentsWith 3000002643646 2908106321749 := by
  refine ⟨prime_2908106321749,by decide +kernel,54,25,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 25).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2908106321749+(fibPair 54).1+(fibPair 25).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2898998615507 : RepresentsWith 3000002643646 2898998615507 := by
  refine ⟨prime_2898998615507,by decide +kernel,27,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2898998615507+(fibPair 27).1+(fibPair 28).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2878633800851 : RepresentsWith 3000002643646 2878633800851 := by
  refine ⟨prime_2878633800851,by decide +kernel,51,28,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 51).1 ∨ Odd (fibPair 28).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2878633800851+(fibPair 51).1+(fibPair 28).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735571179171 : RepresentsWith 3000002643646 2735571179171 := by
  refine ⟨prime_2735571179171,by decide +kernel,9,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 9).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735571179171+(fibPair 9).1+(fibPair 29).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735570982787 : RepresentsWith 3000002643646 2735570982787 := by
  refine ⟨prime_2735570982787,by decide +kernel,27,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 27).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735570982787+(fibPair 27).1+(fibPair 29).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2735567654627 : RepresentsWith 3000002643646 2735567654627 := by
  refine ⟨prime_2735567654627,by decide +kernel,33,29,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 33).1 ∨ Odd (fibPair 29).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2735567654627+(fibPair 33).1+(fibPair 29).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2634549866723 : RepresentsWith 3000002643646 2634549866723 := by
  refine ⟨prime_2634549866723,by decide +kernel,57,19,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 57).1 ∨ Odd (fibPair 19).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2634549866723+(fibPair 57).1+(fibPair 19).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2408715912611 : RepresentsWith 3000002643646 2408715912611 := by
  refine ⟨prime_2408715912611,by decide +kernel,58,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2408715912611+(fibPair 58).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2370135883043 : RepresentsWith 3000002643646 2370135883043 := by
  refine ⟨prime_2370135883043,by decide +kernel,58,27,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 58).1 ∨ Odd (fibPair 27).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2370135883043+(fibPair 58).1+(fibPair 27).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307712082033 : RepresentsWith 3000002643646 2307712082033 := by
  refine ⟨prime_2307712082033,by decide +kernel,7,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 7).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307712082033+(fibPair 7).1+(fibPair 30).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307712053389 : RepresentsWith 3000002643646 2307712053389 := by
  refine ⟨prime_2307712053389,by decide +kernel,23,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 23).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307712053389+(fibPair 23).1+(fibPair 30).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2307672993877 : RepresentsWith 3000002643646 2307672993877 := by
  refine ⟨prime_2307672993877,by decide +kernel,38,30,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 38).1 ∨ Odd (fibPair 30).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2307672993877+(fibPair 38).1+(fibPair 30).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043280617601 : RepresentsWith 3000002643646 2043280617601 := by
  refine ⟨prime_2043280617601,by decide +kernel,59,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043280617601+(fibPair 59).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043280616449 : RepresentsWith 3000002643646 2043280616449 := by
  refine ⟨prime_2043280616449,by decide +kernel,59,9,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 9).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043280616449+(fibPair 59).1+(fibPair 9).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043280596869 : RepresentsWith 3000002643646 2043280596869 := by
  refine ⟨prime_2043280596869,by decide +kernel,59,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043280596869+(fibPair 59).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043273940549 : RepresentsWith 3000002643646 2043273940549 := by
  refine ⟨prime_2043273940549,by decide +kernel,59,18,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043273940549+(fibPair 59).1+(fibPair 18).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2043160802689 : RepresentsWith 3000002643646 2043160802689 := by
  refine ⟨prime_2043160802689,by decide +kernel,59,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2043160802689+(fibPair 59).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_2041130626181 : RepresentsWith 3000002643646 2041130626181 := by
  refine ⟨prime_2041130626181,by decide +kernel,59,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 59).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 2041130626181+(fibPair 59).1+(fibPair 24).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1451992913557 : RepresentsWith 3000002643646 1451992913557 := by
  refine ⟨prime_1451992913557,by decide +kernel,60,16,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 60).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1451992913557+(fibPair 60).1+(fibPair 16).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562423283 : RepresentsWith 3000002643646 1187562423283 := by
  refine ⟨prime_1187562423283,by decide +kernel,3,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 3).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562423283+(fibPair 3).1+(fibPair 31).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1187562412339 : RepresentsWith 3000002643646 1187562412339 := by
  refine ⟨prime_1187562412339,by decide +kernel,21,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 21).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1187562412339+(fibPair 21).1+(fibPair 31).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_1101294852013 : RepresentsWith 3000002643646 1101294852013 := by
  refine ⟨prime_1101294852013,by decide +kernel,54,31,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 54).1 ∨ Odd (fibPair 31).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 1101294852013+(fibPair 54).1+(fibPair 31).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495271861681 : RepresentsWith 3000002643646 495271861681 := by
  refine ⟨prime_495271861681,by decide +kernel,61,3,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495271861681+(fibPair 61).1+(fibPair 3).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495271840949 : RepresentsWith 3000002643646 495271840949 := by
  refine ⟨prime_495271840949,by decide +kernel,61,12,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495271840949+(fibPair 61).1+(fibPair 12).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_495152046769 : RepresentsWith 3000002643646 495152046769 := by
  refine ⟨prime_495152046769,by decide +kernel,61,21,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 21).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 495152046769+(fibPair 61).1+(fibPair 21).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

private theorem witness_493121870261 : RepresentsWith 3000002643646 493121870261 := by
  refine ⟨prime_493121870261,by decide +kernel,61,24,by decide,by decide,?_,?_⟩
  · have z : Odd (fibPair 61).1 ∨ Odd (fibPair 24).1 := by decide +kernel
    simpa only [fibPair_eq] using z
  · have z : 493121870261+(fibPair 61).1+(fibPair 24).1^2=3000002643646 := by decide +kernel
    simpa only [fibPair_eq] using z

theorem exact_profile (p : ℕ) : RepresentsWith 3000002643646 p ↔ p∈[3000002643611,3000002643587,3000002643527,3000002642867,3000002642489,3000002642401,3000002642113,3000002641061,3000002635723,3000002635691,3000002633141,3000002624779,3000002622821,3000002621923,3000002596837,3000002586773,3000002522189,3000002447203,3000002444203,3000002439307,3000002271491,3000002271457,3000002150153,3000002129353,3000001811581,3000001757317,3000001669333,3000000444601,3000000093229,3000000090653,2999999896819,2999999119043,2999999064779,2999998976939,2999996568659,2999990263703,2999985162877,2999985151939,2999984966467,2999981638307,2999978484673,2999978113729,2999963555473,2999963554321,2999963534741,2999963183377,2999956878277,2999939389739,2999939343371,2999939255531,2999882828729,2999882828641,2999882828497,2999882800073,2999734675061,2999734587221,2999568777109,2999301214177,2999181419387,2999181417413,2998913505701,2998867740467,2998867740307,2998867737451,2998166331679,2998046516827,2997852652133,2997852137993,2997031428569,2997031427417,2995195116229,2994373893013,2994373696603,2992223901593,2985266383189,2984998468901,2984131480027,2979637632571,2979637632403,2979637632131,2978816408923,2961422612867,2961422612833,2961422612689,2961422595211,2961383524753,2961257032781,2959586301019,2953643870873,2948836343897,2946679675417,2913735064453,2913717591613,2913421392853,2908106321749,2898998615507,2878633800851,2735571179171,2735570982787,2735567654627,2634549866723,2408715912611,2370135883043,2307712082033,2307712053389,2307672993877,2043280617601,2043280616449,2043280596869,2043273940549,2043160802689,2041130626181,1451992913557,1187562423283,1187562412339,1101294852013,495271861681,495271840949,495152046769,493121870261] := by
  constructor
  · exact only_these
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact witness_3000002643611
    · exact witness_3000002643587
    · exact witness_3000002643527
    · exact witness_3000002642867
    · exact witness_3000002642489
    · exact witness_3000002642401
    · exact witness_3000002642113
    · exact witness_3000002641061
    · exact witness_3000002635723
    · exact witness_3000002635691
    · exact witness_3000002633141
    · exact witness_3000002624779
    · exact witness_3000002622821
    · exact witness_3000002621923
    · exact witness_3000002596837
    · exact witness_3000002586773
    · exact witness_3000002522189
    · exact witness_3000002447203
    · exact witness_3000002444203
    · exact witness_3000002439307
    · exact witness_3000002271491
    · exact witness_3000002271457
    · exact witness_3000002150153
    · exact witness_3000002129353
    · exact witness_3000001811581
    · exact witness_3000001757317
    · exact witness_3000001669333
    · exact witness_3000000444601
    · exact witness_3000000093229
    · exact witness_3000000090653
    · exact witness_2999999896819
    · exact witness_2999999119043
    · exact witness_2999999064779
    · exact witness_2999998976939
    · exact witness_2999996568659
    · exact witness_2999990263703
    · exact witness_2999985162877
    · exact witness_2999985151939
    · exact witness_2999984966467
    · exact witness_2999981638307
    · exact witness_2999978484673
    · exact witness_2999978113729
    · exact witness_2999963555473
    · exact witness_2999963554321
    · exact witness_2999963534741
    · exact witness_2999963183377
    · exact witness_2999956878277
    · exact witness_2999939389739
    · exact witness_2999939343371
    · exact witness_2999939255531
    · exact witness_2999882828729
    · exact witness_2999882828641
    · exact witness_2999882828497
    · exact witness_2999882800073
    · exact witness_2999734675061
    · exact witness_2999734587221
    · exact witness_2999568777109
    · exact witness_2999301214177
    · exact witness_2999181419387
    · exact witness_2999181417413
    · exact witness_2998913505701
    · exact witness_2998867740467
    · exact witness_2998867740307
    · exact witness_2998867737451
    · exact witness_2998166331679
    · exact witness_2998046516827
    · exact witness_2997852652133
    · exact witness_2997852137993
    · exact witness_2997031428569
    · exact witness_2997031427417
    · exact witness_2995195116229
    · exact witness_2994373893013
    · exact witness_2994373696603
    · exact witness_2992223901593
    · exact witness_2985266383189
    · exact witness_2984998468901
    · exact witness_2984131480027
    · exact witness_2979637632571
    · exact witness_2979637632403
    · exact witness_2979637632131
    · exact witness_2978816408923
    · exact witness_2961422612867
    · exact witness_2961422612833
    · exact witness_2961422612689
    · exact witness_2961422595211
    · exact witness_2961383524753
    · exact witness_2961257032781
    · exact witness_2959586301019
    · exact witness_2953643870873
    · exact witness_2948836343897
    · exact witness_2946679675417
    · exact witness_2913735064453
    · exact witness_2913717591613
    · exact witness_2913421392853
    · exact witness_2908106321749
    · exact witness_2898998615507
    · exact witness_2878633800851
    · exact witness_2735571179171
    · exact witness_2735570982787
    · exact witness_2735567654627
    · exact witness_2634549866723
    · exact witness_2408715912611
    · exact witness_2370135883043
    · exact witness_2307712082033
    · exact witness_2307712053389
    · exact witness_2307672993877
    · exact witness_2043280617601
    · exact witness_2043280616449
    · exact witness_2043280596869
    · exact witness_2043273940549
    · exact witness_2043160802689
    · exact witness_2041130626181
    · exact witness_1451992913557
    · exact witness_1187562423283
    · exact witness_1187562412339
    · exact witness_1101294852013
    · exact witness_495271861681
    · exact witness_495271840949
    · exact witness_495152046769
    · exact witness_493121870261

theorem count_distinct : ([3000002643611,3000002643587,3000002643527,3000002642867,3000002642489,3000002642401,3000002642113,3000002641061,3000002635723,3000002635691,3000002633141,3000002624779,3000002622821,3000002621923,3000002596837,3000002586773,3000002522189,3000002447203,3000002444203,3000002439307,3000002271491,3000002271457,3000002150153,3000002129353,3000001811581,3000001757317,3000001669333,3000000444601,3000000093229,3000000090653,2999999896819,2999999119043,2999999064779,2999998976939,2999996568659,2999990263703,2999985162877,2999985151939,2999984966467,2999981638307,2999978484673,2999978113729,2999963555473,2999963554321,2999963534741,2999963183377,2999956878277,2999939389739,2999939343371,2999939255531,2999882828729,2999882828641,2999882828497,2999882800073,2999734675061,2999734587221,2999568777109,2999301214177,2999181419387,2999181417413,2998913505701,2998867740467,2998867740307,2998867737451,2998166331679,2998046516827,2997852652133,2997852137993,2997031428569,2997031427417,2995195116229,2994373893013,2994373696603,2992223901593,2985266383189,2984998468901,2984131480027,2979637632571,2979637632403,2979637632131,2978816408923,2961422612867,2961422612833,2961422612689,2961422595211,2961383524753,2961257032781,2959586301019,2953643870873,2948836343897,2946679675417,2913735064453,2913717591613,2913421392853,2908106321749,2898998615507,2878633800851,2735571179171,2735570982787,2735567654627,2634549866723,2408715912611,2370135883043,2307712082033,2307712053389,2307672993877,2043280617601,2043280616449,2043280596869,2043273940549,2043160802689,2041130626181,1451992913557,1187562423283,1187562412339,1101294852013,495271861681,495271840949,495152046769,493121870261] : List ℕ).Nodup ∧ ([3000002643611,3000002643587,3000002643527,3000002642867,3000002642489,3000002642401,3000002642113,3000002641061,3000002635723,3000002635691,3000002633141,3000002624779,3000002622821,3000002621923,3000002596837,3000002586773,3000002522189,3000002447203,3000002444203,3000002439307,3000002271491,3000002271457,3000002150153,3000002129353,3000001811581,3000001757317,3000001669333,3000000444601,3000000093229,3000000090653,2999999896819,2999999119043,2999999064779,2999998976939,2999996568659,2999990263703,2999985162877,2999985151939,2999984966467,2999981638307,2999978484673,2999978113729,2999963555473,2999963554321,2999963534741,2999963183377,2999956878277,2999939389739,2999939343371,2999939255531,2999882828729,2999882828641,2999882828497,2999882800073,2999734675061,2999734587221,2999568777109,2999301214177,2999181419387,2999181417413,2998913505701,2998867740467,2998867740307,2998867737451,2998166331679,2998046516827,2997852652133,2997852137993,2997031428569,2997031427417,2995195116229,2994373893013,2994373696603,2992223901593,2985266383189,2984998468901,2984131480027,2979637632571,2979637632403,2979637632131,2978816408923,2961422612867,2961422612833,2961422612689,2961422595211,2961383524753,2961257032781,2959586301019,2953643870873,2948836343897,2946679675417,2913735064453,2913717591613,2913421392853,2908106321749,2898998615507,2878633800851,2735571179171,2735570982787,2735567654627,2634549866723,2408715912611,2370135883043,2307712082033,2307712053389,2307672993877,2043280617601,2043280616449,2043280596869,2043273940549,2043160802689,2041130626181,1451992913557,1187562423283,1187562412339,1101294852013,495271861681,495271840949,495152046769,493121870261] : List ℕ).length=120 := by decide +kernel

#print axioms exact_profile
#print axioms count_distinct
end A154258.FourthWindow.FourthWindow3000002643646
