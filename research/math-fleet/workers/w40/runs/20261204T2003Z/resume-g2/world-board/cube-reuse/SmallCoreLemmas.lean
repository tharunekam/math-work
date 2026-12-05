import Common
namespace W40SmallCore
open W40PackedBoard W40Joint
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem numeric67 : read 66 = [(105,false),(107,true),(197,false)] := by decide +kernel
private theorem fact67 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = false ∨ v 107 = true ∨ v 197 = false := by
  have h := rows 66
  rw [numeric67] at h
  simpa [modelsClause] using h

private theorem numeric73 : read 72 = [(106,false),(107,true),(208,false)] := by decide +kernel
private theorem fact73 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 106 = false ∨ v 107 = true ∨ v 208 = false := by
  have h := rows 72
  rw [numeric73] at h
  simpa [modelsClause] using h

private theorem numeric176 : read 175 = [(196,true),(198,false),(275,true)] := by decide +kernel
private theorem fact176 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 196 = true ∨ v 198 = false ∨ v 275 = true := by
  have h := rows 175
  rw [numeric176] at h
  simpa [modelsClause] using h

private theorem numeric196 : read 195 = [(197,true),(219,false),(285,true)] := by decide +kernel
private theorem fact196 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 197 = true ∨ v 219 = false ∨ v 285 = true := by
  have h := rows 195
  rw [numeric196] at h
  simpa [modelsClause] using h

private theorem numeric253 : read 252 = [(208,true),(219,false),(340,true)] := by decide +kernel
private theorem fact253 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 208 = true ∨ v 219 = false ∨ v 340 = true := by
  have h := rows 252
  rw [numeric253] at h
  simpa [modelsClause] using h

private theorem numeric255 : read 254 = [(209,false),(219,true),(340,false)] := by decide +kernel
private theorem fact255 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 209 = false ∨ v 219 = true ∨ v 340 = false := by
  have h := rows 254
  rw [numeric255] at h
  simpa [modelsClause] using h

private theorem numeric383 : read 382 = [(274,true),(275,false),(285,true)] := by decide +kernel
private theorem fact383 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 274 = true ∨ v 275 = false ∨ v 285 = true := by
  have h := rows 382
  rw [numeric383] at h
  simpa [modelsClause] using h

private theorem numeric384 : read 383 = [(274,true),(285,false),(340,true)] := by decide +kernel
private theorem fact384 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 274 = true ∨ v 285 = false ∨ v 340 = true := by
  have h := rows 383
  rw [numeric384] at h
  simpa [modelsClause] using h

private theorem numeric385 : read 384 = [(274,true),(276,false),(341,true)] := by decide +kernel
private theorem fact385 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 274 = true ∨ v 276 = false ∨ v 341 = true := by
  have h := rows 384
  rw [numeric385] at h
  simpa [modelsClause] using h

private theorem numeric538 : read 537 = [(340,false),(341,true),(350,false)] := by decide +kernel
private theorem fact538 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 340 = false ∨ v 341 = true ∨ v 350 = false := by
  have h := rows 537
  rw [numeric538] at h
  simpa [modelsClause] using h

private theorem numeric539 : read 538 = [(340,false),(350,true),(395,false)] := by decide +kernel
private theorem fact539 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 340 = false ∨ v 350 = true ∨ v 395 = false := by
  have h := rows 538
  rw [numeric539] at h
  simpa [modelsClause] using h

private theorem numeric545 : read 544 = [(340,true),(352,false),(397,true)] := by decide +kernel
private theorem fact545 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 340 = true ∨ v 352 = false ∨ v 397 = true := by
  have h := rows 544
  rw [numeric545] at h
  simpa [modelsClause] using h

private theorem numeric558 : read 557 = [(341,false),(359,true),(404,false)] := by decide +kernel
private theorem fact558 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 341 = false ∨ v 359 = true ∨ v 404 = false := by
  have h := rows 557
  rw [numeric558] at h
  simpa [modelsClause] using h

private theorem numeric587 : read 586 = [(350,true),(359,false),(440,true)] := by decide +kernel
private theorem fact587 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 350 = true ∨ v 359 = false ∨ v 440 = true := by
  have h := rows 586
  rw [numeric587] at h
  simpa [modelsClause] using h

private theorem numeric751 : read 750 = [(404,false),(406,true),(477,false)] := by decide +kernel
private theorem fact751 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 404 = false ∨ v 406 = true ∨ v 477 = false := by
  have h := rows 750
  rw [numeric751] at h
  simpa [modelsClause] using h

private theorem numeric753 : read 752 = [(404,false),(413,true),(477,false)] := by decide +kernel
private theorem fact753 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 404 = false ∨ v 413 = true ∨ v 477 = false := by
  have h := rows 752
  rw [numeric753] at h
  simpa [modelsClause] using h

private theorem numeric901 : read 900 = [(455,true),(456,false),(525,true)] := by decide +kernel
private theorem fact901 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 455 = true ∨ v 456 = false ∨ v 525 = true := by
  have h := rows 900
  rw [numeric901] at h
  simpa [modelsClause] using h

private theorem numeric962 : read 961 = [(477,false),(478,true),(489,false)] := by decide +kernel
private theorem fact962 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 477 = false ∨ v 478 = true ∨ v 489 = false := by
  have h := rows 961
  rw [numeric962] at h
  simpa [modelsClause] using h

private theorem numeric964 : read 963 = [(477,false),(489,true),(510,false)] := by decide +kernel
private theorem fact964 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 477 = false ∨ v 489 = true ∨ v 510 = false := by
  have h := rows 963
  rw [numeric964] at h
  simpa [modelsClause] using h

private theorem numeric1039 : read 1038 = [(510,true),(515,false),(540,true)] := by decide +kernel
private theorem fact1039 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 510 = true ∨ v 515 = false ∨ v 540 = true := by
  have h := rows 1038
  rw [numeric1039] at h
  simpa [modelsClause] using h

private theorem numeric1130 : read 1129 = [(556,false),(558,true),(559,false)] := by decide +kernel
private theorem fact1130 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 556 = false ∨ v 558 = true ∨ v 559 = false := by
  have h := rows 1129
  rw [numeric1130] at h
  simpa [modelsClause] using h

private theorem numeric1131 : read 1130 = [(0,false),(105,false),(196,false)] := by decide +kernel
private theorem fact1131 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 0 = false ∨ v 105 = false ∨ v 196 = false := by
  have h := rows 1130
  rw [numeric1131] at h
  simpa [modelsClause] using h

private theorem numeric1292 : read 1291 = [(39,false),(340,false),(395,false)] := by decide +kernel
private theorem fact1292 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 39 = false ∨ v 340 = false ∨ v 395 = false := by
  have h := rows 1291
  rw [numeric1292] at h
  simpa [modelsClause] using h

private theorem numeric1325 : read 1324 = [(105,false),(196,false),(274,false)] := by decide +kernel
private theorem fact1325 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = false ∨ v 196 = false ∨ v 274 = false := by
  have h := rows 1324
  rw [numeric1325] at h
  simpa [modelsClause] using h

private theorem numeric1326 : read 1325 = [(105,false),(196,false),(276,false)] := by decide +kernel
private theorem fact1326 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = false ∨ v 196 = false ∨ v 276 = false := by
  have h := rows 1325
  rw [numeric1326] at h
  simpa [modelsClause] using h

private theorem numeric1337 : read 1336 = [(105,false),(198,false),(295,false)] := by decide +kernel
private theorem fact1337 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = false ∨ v 198 = false ∨ v 295 = false := by
  have h := rows 1336
  rw [numeric1337] at h
  simpa [modelsClause] using h

private theorem numeric1373 : read 1372 = [(107,false),(219,false),(395,false)] := by decide +kernel
private theorem fact1373 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 107 = false ∨ v 219 = false ∨ v 395 = false := by
  have h := rows 1372
  rw [numeric1373] at h
  simpa [modelsClause] using h

private theorem numeric1570 : read 1569 = [(196,false),(275,false),(350,false)] := by decide +kernel
private theorem fact1570 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 196 = false ∨ v 275 = false ∨ v 350 = false := by
  have h := rows 1569
  rw [numeric1570] at h
  simpa [modelsClause] using h

private theorem numeric1876 : read 1875 = [(274,false),(340,false),(395,false)] := by decide +kernel
private theorem fact1876 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 274 = false ∨ v 340 = false ∨ v 395 = false := by
  have h := rows 1875
  rw [numeric1876] at h
  simpa [modelsClause] using h

private theorem numeric1987 : read 1986 = [(286,false),(404,false),(477,false)] := by decide +kernel
private theorem fact1987 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 286 = false ∨ v 404 = false ∨ v 477 = false := by
  have h := rows 1986
  rw [numeric1987] at h
  simpa [modelsClause] using h

private theorem numeric2144 : read 2143 = [(340,false),(397,false),(456,false)] := by decide +kernel
private theorem fact2144 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 340 = false ∨ v 397 = false ∨ v 456 = false := by
  have h := rows 2143
  rw [numeric2144] at h
  simpa [modelsClause] using h

private theorem numeric2157 : read 2156 = [(341,false),(404,false),(477,false)] := by decide +kernel
private theorem fact2157 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 341 = false ∨ v 404 = false ∨ v 477 = false := by
  have h := rows 2156
  rw [numeric2157] at h
  simpa [modelsClause] using h

private theorem numeric2352 : read 2351 = [(397,false),(455,false),(525,false)] := by decide +kernel
private theorem fact2352 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 397 = false ∨ v 455 = false ∨ v 525 = false := by
  have h := rows 2351
  rw [numeric2352] at h
  simpa [modelsClause] using h

private theorem numeric2377 : read 2376 = [(404,false),(477,false),(510,false)] := by decide +kernel
private theorem fact2377 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 404 = false ∨ v 477 = false ∨ v 510 = false := by
  have h := rows 2376
  rw [numeric2377] at h
  simpa [modelsClause] using h

private theorem numeric2378 : read 2377 = [(404,false),(477,false),(511,false)] := by decide +kernel
private theorem fact2378 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 404 = false ∨ v 477 = false ∨ v 511 = false := by
  have h := rows 2377
  rw [numeric2378] at h
  simpa [modelsClause] using h

private theorem numeric2513 : read 2512 = [(504,false),(525,false),(540,false)] := by decide +kernel
private theorem fact2513 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 504 = false ∨ v 525 = false ∨ v 540 = false := by
  have h := rows 2512
  rw [numeric2513] at h
  simpa [modelsClause] using h

private theorem numeric2523 : read 2522 = [(505,false),(530,false),(550,false)] := by decide +kernel
private theorem fact2523 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 505 = false ∨ v 530 = false ∨ v 550 = false := by
  have h := rows 2522
  rw [numeric2523] at h
  simpa [modelsClause] using h

private theorem numeric2548 : read 2547 = [(540,false),(550,false),(556,false)] := by decide +kernel
private theorem fact2548 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 540 = false ∨ v 550 = false ∨ v 556 = false := by
  have h := rows 2547
  rw [numeric2548] at h
  simpa [modelsClause] using h

private theorem numeric2553 : read 2552 = [(550,false),(556,false),(559,false)] := by decide +kernel
private theorem fact2553 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 550 = false ∨ v 556 = false ∨ v 559 = false := by
  have h := rows 2552
  rw [numeric2553] at h
  simpa [modelsClause] using h

private theorem numeric2563 : read 2562 = [(0,true),(105,true),(197,true),(285,true)] := by decide +kernel
private theorem fact2563 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 0 = true ∨ v 105 = true ∨ v 197 = true ∨ v 285 = true := by
  have h := rows 2562
  rw [numeric2563] at h
  simpa [modelsClause] using h

private theorem numeric2609 : read 2608 = [(0,true),(106,true),(209,true),(352,true)] := by decide +kernel
private theorem fact2609 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 0 = true ∨ v 106 = true ∨ v 209 = true ∨ v 352 = true := by
  have h := rows 2608
  rw [numeric2609] at h
  simpa [modelsClause] using h

private theorem numeric2638 : read 2637 = [(0,true),(107,true),(219,true),(397,true)] := by decide +kernel
private theorem fact2638 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 0 = true ∨ v 107 = true ∨ v 219 = true ∨ v 397 = true := by
  have h := rows 2637
  rw [numeric2638] at h
  simpa [modelsClause] using h

private theorem numeric3412 : read 3411 = [(105,true),(196,true),(274,true),(340,true)] := by decide +kernel
private theorem fact3412 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = true ∨ v 196 = true ∨ v 274 = true ∨ v 340 = true := by
  have h := rows 3411
  rw [numeric3412] at h
  simpa [modelsClause] using h

private theorem numeric3413 : read 3412 = [(105,true),(196,true),(274,true),(343,true)] := by decide +kernel
private theorem fact3413 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 105 = true ∨ v 196 = true ∨ v 274 = true ∨ v 343 = true := by
  have h := rows 3412
  rw [numeric3413] at h
  simpa [modelsClause] using h

private theorem numeric4139 : read 4138 = [(196,true),(274,true),(340,true),(397,true)] := by decide +kernel
private theorem fact4139 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 196 = true ∨ v 274 = true ∨ v 340 = true ∨ v 397 = true := by
  have h := rows 4138
  rw [numeric4139] at h
  simpa [modelsClause] using h

private theorem numeric4183 : read 4182 = [(196,true),(276,true),(359,true),(476,true)] := by decide +kernel
private theorem fact4183 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 196 = true ∨ v 276 = true ∨ v 359 = true ∨ v 476 = true := by
  have h := rows 4182
  rw [numeric4183] at h
  simpa [modelsClause] using h

private theorem numeric4385 : read 4384 = [(209,true),(352,true),(456,true),(531,true)] := by decide +kernel
private theorem fact4385 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 209 = true ∨ v 352 = true ∨ v 456 = true ∨ v 531 = true := by
  have h := rows 4384
  rw [numeric4385] at h
  simpa [modelsClause] using h

private theorem numeric4712 : read 4711 = [(275,true),(352,true),(456,true),(530,true)] := by decide +kernel
private theorem fact4712 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 275 = true ∨ v 352 = true ∨ v 456 = true ∨ v 530 = true := by
  have h := rows 4711
  rw [numeric4712] at h
  simpa [modelsClause] using h

private theorem numeric4740 : read 4739 = [(276,true),(359,true),(476,true),(505,true)] := by decide +kernel
private theorem fact4740 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 276 = true ∨ v 359 = true ∨ v 476 = true ∨ v 505 = true := by
  have h := rows 4739
  rw [numeric4740] at h
  simpa [modelsClause] using h

private theorem numeric4980 : read 4979 = [(340,true),(397,true),(455,true),(525,true)] := by decide +kernel
private theorem fact4980 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 340 = true ∨ v 397 = true ∨ v 455 = true ∨ v 525 = true := by
  have h := rows 4979
  rw [numeric4980] at h
  simpa [modelsClause] using h

private theorem numeric5063 : read 5062 = [(350,true),(440,true),(476,true),(505,true)] := by decide +kernel
private theorem fact5063 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 350 = true ∨ v 440 = true ∨ v 476 = true ∨ v 505 = true := by
  have h := rows 5062
  rw [numeric5063] at h
  simpa [modelsClause] using h

private theorem numeric5193 : read 5192 = [(440,true),(476,true),(505,true),(531,true)] := by decide +kernel
private theorem fact5193 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 440 = true ∨ v 476 = true ∨ v 505 = true ∨ v 531 = true := by
  have h := rows 5192
  rw [numeric5193] at h
  simpa [modelsClause] using h

private theorem numeric5267 : read 5266 = [(455,true),(527,true),(547,true),(559,true)] := by decide +kernel
private theorem fact5267 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 455 = true ∨ v 527 = true ∨ v 547 = true ∨ v 559 = true := by
  have h := rows 5266
  rw [numeric5267] at h
  simpa [modelsClause] using h

private theorem numeric7557 : read 7556 = [(800,false),(801,false)] := by decide +kernel
private theorem fact7557 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 800 = false ∨ v 801 = false := by
  have h := rows 7556
  rw [numeric7557] at h
  simpa [modelsClause] using h

private theorem numeric7573 : read 7572 = [(352,false),(456,false),(800,true)] := by decide +kernel
private theorem fact7573 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 352 = false ∨ v 456 = false ∨ v 800 = true := by
  have h := rows 7572
  rw [numeric7573] at h
  simpa [modelsClause] using h

private theorem numeric7578 : read 7577 = [(359,true),(478,true),(801,true)] := by decide +kernel
private theorem fact7578 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 359 = true ∨ v 478 = true ∨ v 801 = true := by
  have h := rows 7577
  rw [numeric7578] at h
  simpa [modelsClause] using h

private theorem numeric7994 : read 7993 = [(836,false),(837,false)] := by decide +kernel
private theorem fact7994 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 836 = false ∨ v 837 = false := by
  have h := rows 7993
  rw [numeric7994] at h
  simpa [modelsClause] using h

private theorem numeric7995 : read 7994 = [(397,false),(455,false),(836,true)] := by decide +kernel
private theorem fact7995 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 397 = false ∨ v 455 = false ∨ v 836 = true := by
  have h := rows 7994
  rw [numeric7995] at h
  simpa [modelsClause] using h

private theorem numeric7996 : read 7995 = [(404,true),(477,true),(837,true)] := by decide +kernel
private theorem fact7996 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 404 = true ∨ v 477 = true ∨ v 837 = true := by
  have h := rows 7995
  rw [numeric7996] at h
  simpa [modelsClause] using h

private theorem numeric8320 : read 8319 = [(876,false),(877,false)] := by decide +kernel
private theorem fact8320 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 876 = false ∨ v 877 = false := by
  have h := rows 8319
  rw [numeric8320] at h
  simpa [modelsClause] using h

private theorem numeric8322 : read 8321 = [(440,true),(478,true),(877,true)] := by decide +kernel
private theorem fact8322 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 440 = true ∨ v 478 = true ∨ v 877 = true := by
  have h := rows 8321
  rw [numeric8322] at h
  simpa [modelsClause] using h

private theorem numeric8323 : read 8322 = [(455,false),(525,false),(876,true)] := by decide +kernel
private theorem fact8323 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 455 = false ∨ v 525 = false ∨ v 876 = true := by
  have h := rows 8322
  rw [numeric8323] at h
  simpa [modelsClause] using h

private theorem numeric8776 : read 8775 = [(440,false)] := by decide +kernel
private theorem fact8776 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 440 = false := by
  have h := rows 8775
  rw [numeric8776] at h
  simpa [modelsClause] using h

private theorem numeric8777 : read 8776 = [(476,false)] := by decide +kernel
private theorem fact8777 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 476 = false := by
  have h := rows 8776
  rw [numeric8777] at h
  simpa [modelsClause] using h

private theorem numeric8778 : read 8777 = [(395,true)] := by decide +kernel
private theorem fact8778 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 395 = true := by
  have h := rows 8777
  rw [numeric8778] at h
  simpa [modelsClause] using h

private theorem numeric8779 : read 8778 = [(504,true)] := by decide +kernel
private theorem fact8779 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) : v 504 = true := by
  have h := rows 8778
  rw [numeric8779] at h
  simpa [modelsClause] using h

theorem core48 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 550 = true)
    (h1 : v 556 = true)
    (h2 : v 559 = true)
    : False := by
  have row2553 := fact2553 v rows
  grind

theorem core53 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 343 = false)
    (h1 : v 274 = false)
    (h2 : v 196 = false)
    (h3 : v 105 = false)
    : False := by
  have row3413 := fact3413 v rows
  grind

theorem core55 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 455 = false)
    (h1 : v 397 = false)
    (h2 : v 274 = true)
    (h3 : v 540 = true)
    : False := by
  have row1876 := fact1876 v rows
  have row2513 := fact2513 v rows
  have row4980 := fact4980 v rows
  have row8778 := fact8778 v rows
  have row8779 := fact8779 v rows
  grind

theorem core61 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 0 = true)
    (h1 : v 105 = true)
    (h2 : v 196 = true)
    : False := by
  have row1131 := fact1131 v rows
  grind

theorem core66 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 530 = false)
    (h1 : v 456 = false)
    (h2 : v 352 = false)
    (h3 : v 275 = false)
    : False := by
  have row4712 := fact4712 v rows
  grind

theorem core67 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 559 = false)
    (h1 : v 547 = false)
    (h2 : v 527 = false)
    (h3 : v 455 = false)
    : False := by
  have row5267 := fact5267 v rows
  grind

theorem core68 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 531 = false)
    (h1 : v 505 = false)
    : False := by
  have row5193 := fact5193 v rows
  have row8776 := fact8776 v rows
  have row8777 := fact8777 v rows
  grind

theorem core70 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 404 = true)
    (h1 : v 477 = true)
    (h2 : v 510 = true)
    : False := by
  have row2377 := fact2377 v rows
  grind

theorem core72 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 525 = false)
    (h1 : v 477 = false)
    (h2 : v 404 = false)
    (h3 : v 340 = false)
    (h4 : v 352 = true)
    (h5 : v 456 = true)
    : False := by
  have row545 := fact545 v rows
  have row901 := fact901 v rows
  have row7994 := fact7994 v rows
  have row7995 := fact7995 v rows
  have row7996 := fact7996 v rows
  grind

theorem core74 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 105 = true)
    (h1 : v 196 = true)
    (h2 : v 276 = true)
    : False := by
  have row1326 := fact1326 v rows
  grind

theorem core75 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 505 = false)
    (h1 : v 359 = false)
    (h2 : v 274 = false)
    (h3 : v 404 = true)
    : False := by
  have row385 := fact385 v rows
  have row558 := fact558 v rows
  have row4740 := fact4740 v rows
  have row8777 := fact8777 v rows
  grind

theorem core82 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 558 = false)
    (h1 : v 556 = true)
    (h2 : v 559 = true)
    : False := by
  have row1130 := fact1130 v rows
  grind

theorem core83 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 196 = true)
    (h1 : v 275 = true)
    (h2 : v 350 = true)
    : False := by
  have row1570 := fact1570 v rows
  grind

theorem core84 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 525 = true)
    (h1 : v 540 = true)
    : False := by
  have row2513 := fact2513 v rows
  have row8779 := fact8779 v rows
  grind

theorem core89 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 505 = false)
    (h1 : v 350 = false)
    : False := by
  have row5063 := fact5063 v rows
  have row8776 := fact8776 v rows
  have row8777 := fact8777 v rows
  grind

theorem core91 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 505 = true)
    (h1 : v 530 = true)
    (h2 : v 550 = true)
    : False := by
  have row2523 := fact2523 v rows
  grind

theorem core96 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 105 = true)
    (h1 : v 196 = true)
    (h2 : v 274 = true)
    : False := by
  have row1325 := fact1325 v rows
  grind

theorem core105 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 107 = true)
    (h1 : v 209 = true)
    (h2 : v 340 = true)
    : False := by
  have row255 := fact255 v rows
  have row1373 := fact1373 v rows
  have row8778 := fact8778 v rows
  grind

theorem core116 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 105 = true)
    (h1 : v 198 = true)
    (h2 : v 295 = true)
    : False := by
  have row1337 := fact1337 v rows
  grind

theorem core119 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 404 = true)
    (h1 : v 477 = true)
    (h2 : v 511 = true)
    : False := by
  have row2378 := fact2378 v rows
  grind

theorem core125 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 285 = false)
    (h1 : v 197 = false)
    (h2 : v 105 = false)
    (h3 : v 0 = false)
    : False := by
  have row2563 := fact2563 v rows
  grind

theorem core130 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 413 = false)
    (h1 : v 404 = true)
    (h2 : v 477 = true)
    : False := by
  have row753 := fact753 v rows
  grind

theorem core132 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 340 = true)
    (h1 : v 404 = true)
    (h2 : v 477 = true)
    : False := by
  have row538 := fact538 v rows
  have row539 := fact539 v rows
  have row2157 := fact2157 v rows
  have row8778 := fact8778 v rows
  grind

theorem core133 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 340 = true)
    (h1 : v 397 = true)
    (h2 : v 456 = true)
    : False := by
  have row2144 := fact2144 v rows
  grind

theorem core135 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 540 = false)
    (h1 : v 478 = false)
    (h2 : v 477 = true)
    (h3 : v 515 = true)
    : False := by
  have row962 := fact962 v rows
  have row964 := fact964 v rows
  have row1039 := fact1039 v rows
  grind

theorem core136 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 275 = false)
    (h1 : v 105 = true)
    (h2 : v 198 = true)
    (h3 : v 274 = true)
    : False := by
  have row176 := fact176 v rows
  have row1325 := fact1325 v rows
  grind

theorem core162 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 478 = false)
    (h1 : v 455 = true)
    (h2 : v 525 = true)
    : False := by
  have row8320 := fact8320 v rows
  have row8322 := fact8322 v rows
  have row8323 := fact8323 v rows
  have row8776 := fact8776 v rows
  grind

theorem core177 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 406 = false)
    (h1 : v 404 = true)
    (h2 : v 477 = true)
    : False := by
  have row751 := fact751 v rows
  grind

theorem core182 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 341 = false)
    (h1 : v 274 = false)
    (h2 : v 196 = false)
    (h3 : v 105 = false)
    : False := by
  have row385 := fact385 v rows
  have row538 := fact538 v rows
  have row587 := fact587 v rows
  have row3412 := fact3412 v rows
  have row4183 := fact4183 v rows
  have row8776 := fact8776 v rows
  have row8777 := fact8777 v rows
  grind

theorem core185 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 478 = false)
    (h1 : v 359 = false)
    (h2 : v 352 = true)
    (h3 : v 456 = true)
    : False := by
  have row7557 := fact7557 v rows
  have row7573 := fact7573 v rows
  have row7578 := fact7578 v rows
  grind

theorem core188 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 397 = true)
    (h1 : v 455 = true)
    (h2 : v 525 = true)
    : False := by
  have row2352 := fact2352 v rows
  grind

theorem core189 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 343 = false)
    (h1 : v 274 = false)
    (h2 : v 105 = false)
    (h3 : v 275 = true)
    : False := by
  have row383 := fact383 v rows
  have row384 := fact384 v rows
  have row539 := fact539 v rows
  have row1570 := fact1570 v rows
  have row3413 := fact3413 v rows
  have row8778 := fact8778 v rows
  grind

theorem core192 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 397 = false)
    (h1 : v 107 = false)
    (h2 : v 0 = false)
    (h3 : v 106 = true)
    (h4 : v 274 = true)
    : False := by
  have row73 := fact73 v rows
  have row253 := fact253 v rows
  have row1876 := fact1876 v rows
  have row2638 := fact2638 v rows
  have row8778 := fact8778 v rows
  grind

theorem core195 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 39 = true)
    (h1 : v 340 = true)
    : False := by
  have row1292 := fact1292 v rows
  have row8778 := fact8778 v rows
  grind

theorem core199 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 540 = true)
    (h1 : v 550 = true)
    (h2 : v 556 = true)
    : False := by
  have row2548 := fact2548 v rows
  grind

theorem core200 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 286 = true)
    (h1 : v 404 = true)
    (h2 : v 477 = true)
    : False := by
  have row1987 := fact1987 v rows
  grind

theorem core203 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 352 = false)
    (h1 : v 209 = false)
    (h2 : v 106 = false)
    (h3 : v 0 = false)
    : False := by
  have row2609 := fact2609 v rows
  grind

theorem core206 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 531 = false)
    (h1 : v 456 = false)
    (h2 : v 352 = false)
    (h3 : v 209 = false)
    : False := by
  have row4385 := fact4385 v rows
  grind

theorem core218 (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j))
    (h0 : v 397 = false)
    (h1 : v 340 = false)
    (h2 : v 274 = false)
    (h3 : v 107 = false)
    (h4 : v 105 = true)
    : False := by
  have row67 := fact67 v rows
  have row196 := fact196 v rows
  have row384 := fact384 v rows
  have row1131 := fact1131 v rows
  have row2638 := fact2638 v rows
  have row4139 := fact4139 v rows
  grind

end W40SmallCore
#print axioms W40SmallCore.core48
#print axioms W40SmallCore.core53
#print axioms W40SmallCore.core55
#print axioms W40SmallCore.core61
#print axioms W40SmallCore.core66
#print axioms W40SmallCore.core67
#print axioms W40SmallCore.core68
#print axioms W40SmallCore.core70
#print axioms W40SmallCore.core72
#print axioms W40SmallCore.core74
#print axioms W40SmallCore.core75
#print axioms W40SmallCore.core82
#print axioms W40SmallCore.core83
#print axioms W40SmallCore.core84
#print axioms W40SmallCore.core89
#print axioms W40SmallCore.core91
#print axioms W40SmallCore.core96
#print axioms W40SmallCore.core105
#print axioms W40SmallCore.core116
#print axioms W40SmallCore.core119
#print axioms W40SmallCore.core125
#print axioms W40SmallCore.core130
#print axioms W40SmallCore.core132
#print axioms W40SmallCore.core133
#print axioms W40SmallCore.core135
#print axioms W40SmallCore.core136
#print axioms W40SmallCore.core162
#print axioms W40SmallCore.core177
#print axioms W40SmallCore.core182
#print axioms W40SmallCore.core185
#print axioms W40SmallCore.core188
#print axioms W40SmallCore.core189
#print axioms W40SmallCore.core192
#print axioms W40SmallCore.core195
#print axioms W40SmallCore.core199
#print axioms W40SmallCore.core200
#print axioms W40SmallCore.core203
#print axioms W40SmallCore.core206
#print axioms W40SmallCore.core218
