import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily.Ambient112

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Initial physical incidences and original signed labels used by this certificate. -/
structure Initial {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  i_20_0 : I.member (P 20) 0
  i_20_4 : I.member (P 20) 4
  o_20_10 : ¬ I.member (P 20) 10
  i_20_68 : I.member (P 20) 68
  o_20_339 : ¬ I.member (P 20) 339
  i_20_730 : I.member (P 20) 730
  i_20_784 : I.member (P 20) 784
  i_20_786 : I.member (P 20) 786
  i_20_1833 : I.member (P 20) 1833
  i_33_0 : I.member (P 33) 0
  o_33_1 : ¬ I.member (P 33) 1
  o_33_2 : ¬ I.member (P 33) 2
  o_33_3 : ¬ I.member (P 33) 3
  o_33_7 : ¬ I.member (P 33) 7
  o_33_11 : ¬ I.member (P 33) 11
  o_33_15 : ¬ I.member (P 33) 15
  o_33_23 : ¬ I.member (P 33) 23
  o_33_28 : ¬ I.member (P 33) 28
  o_33_29 : ¬ I.member (P 33) 29
  o_33_30 : ¬ I.member (P 33) 30
  o_33_34 : ¬ I.member (P 33) 34
  o_33_35 : ¬ I.member (P 33) 35
  o_33_39 : ¬ I.member (P 33) 39
  o_33_40 : ¬ I.member (P 33) 40
  i_33_41 : I.member (P 33) 41
  o_33_42 : ¬ I.member (P 33) 42
  o_33_43 : ¬ I.member (P 33) 43
  o_33_44 : ¬ I.member (P 33) 44
  o_33_45 : ¬ I.member (P 33) 45
  o_33_48 : ¬ I.member (P 33) 48
  i_33_49 : I.member (P 33) 49
  o_33_50 : ¬ I.member (P 33) 50
  o_33_51 : ¬ I.member (P 33) 51
  o_33_57 : ¬ I.member (P 33) 57
  o_33_64 : ¬ I.member (P 33) 64
  o_33_66 : ¬ I.member (P 33) 66
  o_33_67 : ¬ I.member (P 33) 67
  o_33_68 : ¬ I.member (P 33) 68
  o_33_76 : ¬ I.member (P 33) 76
  o_33_78 : ¬ I.member (P 33) 78
  o_33_79 : ¬ I.member (P 33) 79
  o_33_80 : ¬ I.member (P 33) 80
  o_33_83 : ¬ I.member (P 33) 83
  o_33_84 : ¬ I.member (P 33) 84
  o_33_89 : ¬ I.member (P 33) 89
  o_33_95 : ¬ I.member (P 33) 95
  o_33_101 : ¬ I.member (P 33) 101
  o_33_118 : ¬ I.member (P 33) 118
  o_33_119 : ¬ I.member (P 33) 119
  o_33_120 : ¬ I.member (P 33) 120
  o_33_121 : ¬ I.member (P 33) 121
  o_33_122 : ¬ I.member (P 33) 122
  o_33_142 : ¬ I.member (P 33) 142
  o_33_143 : ¬ I.member (P 33) 143
  o_33_150 : ¬ I.member (P 33) 150
  o_33_165 : ¬ I.member (P 33) 165
  o_33_166 : ¬ I.member (P 33) 166
  o_33_167 : ¬ I.member (P 33) 167
  o_33_171 : ¬ I.member (P 33) 171
  i_33_172 : I.member (P 33) 172
  o_33_173 : ¬ I.member (P 33) 173
  o_33_179 : ¬ I.member (P 33) 179
  o_33_182 : ¬ I.member (P 33) 182
  o_33_189 : ¬ I.member (P 33) 189
  o_33_190 : ¬ I.member (P 33) 190
  o_33_191 : ¬ I.member (P 33) 191
  o_33_198 : ¬ I.member (P 33) 198
  o_33_204 : ¬ I.member (P 33) 204
  o_33_205 : ¬ I.member (P 33) 205
  o_33_206 : ¬ I.member (P 33) 206
  o_33_211 : ¬ I.member (P 33) 211
  o_33_226 : ¬ I.member (P 33) 226
  o_33_228 : ¬ I.member (P 33) 228
  o_33_230 : ¬ I.member (P 33) 230
  o_33_243 : ¬ I.member (P 33) 243
  o_33_249 : ¬ I.member (P 33) 249
  o_33_252 : ¬ I.member (P 33) 252
  o_33_256 : ¬ I.member (P 33) 256
  o_33_263 : ¬ I.member (P 33) 263
  o_33_269 : ¬ I.member (P 33) 269
  o_33_273 : ¬ I.member (P 33) 273
  o_33_275 : ¬ I.member (P 33) 275
  o_33_282 : ¬ I.member (P 33) 282
  o_33_283 : ¬ I.member (P 33) 283
  i_33_284 : I.member (P 33) 284
  o_33_289 : ¬ I.member (P 33) 289
  o_33_291 : ¬ I.member (P 33) 291
  o_33_292 : ¬ I.member (P 33) 292
  o_33_305 : ¬ I.member (P 33) 305
  o_33_308 : ¬ I.member (P 33) 308
  o_33_323 : ¬ I.member (P 33) 323
  o_33_336 : ¬ I.member (P 33) 336
  o_33_343 : ¬ I.member (P 33) 343
  o_33_354 : ¬ I.member (P 33) 354
  o_33_355 : ¬ I.member (P 33) 355
  o_33_359 : ¬ I.member (P 33) 359
  o_33_363 : ¬ I.member (P 33) 363
  o_33_379 : ¬ I.member (P 33) 379
  o_33_381 : ¬ I.member (P 33) 381
  o_33_383 : ¬ I.member (P 33) 383
  o_33_384 : ¬ I.member (P 33) 384
  o_33_395 : ¬ I.member (P 33) 395
  o_33_399 : ¬ I.member (P 33) 399
  o_33_400 : ¬ I.member (P 33) 400
  o_33_402 : ¬ I.member (P 33) 402
  o_33_403 : ¬ I.member (P 33) 403
  o_33_404 : ¬ I.member (P 33) 404
  o_33_405 : ¬ I.member (P 33) 405
  o_33_406 : ¬ I.member (P 33) 406
  o_33_407 : ¬ I.member (P 33) 407
  o_33_410 : ¬ I.member (P 33) 410
  o_33_414 : ¬ I.member (P 33) 414
  o_33_430 : ¬ I.member (P 33) 430
  o_33_444 : ¬ I.member (P 33) 444
  o_33_453 : ¬ I.member (P 33) 453
  o_33_454 : ¬ I.member (P 33) 454
  o_33_472 : ¬ I.member (P 33) 472
  o_33_486 : ¬ I.member (P 33) 486
  o_33_487 : ¬ I.member (P 33) 487
  o_33_488 : ¬ I.member (P 33) 488
  o_33_489 : ¬ I.member (P 33) 489
  o_33_491 : ¬ I.member (P 33) 491
  o_33_495 : ¬ I.member (P 33) 495
  o_33_496 : ¬ I.member (P 33) 496
  o_33_497 : ¬ I.member (P 33) 497
  o_33_507 : ¬ I.member (P 33) 507
  o_33_513 : ¬ I.member (P 33) 513
  o_33_514 : ¬ I.member (P 33) 514
  o_33_516 : ¬ I.member (P 33) 516
  o_33_527 : ¬ I.member (P 33) 527
  o_33_529 : ¬ I.member (P 33) 529
  o_33_530 : ¬ I.member (P 33) 530
  o_33_535 : ¬ I.member (P 33) 535
  o_33_536 : ¬ I.member (P 33) 536
  o_33_543 : ¬ I.member (P 33) 543
  o_33_544 : ¬ I.member (P 33) 544
  o_33_565 : ¬ I.member (P 33) 565
  o_33_568 : ¬ I.member (P 33) 568
  o_33_581 : ¬ I.member (P 33) 581
  o_33_585 : ¬ I.member (P 33) 585
  o_33_599 : ¬ I.member (P 33) 599
  o_33_608 : ¬ I.member (P 33) 608
  o_33_629 : ¬ I.member (P 33) 629
  o_33_636 : ¬ I.member (P 33) 636
  o_33_644 : ¬ I.member (P 33) 644
  o_33_648 : ¬ I.member (P 33) 648
  o_33_649 : ¬ I.member (P 33) 649
  o_33_650 : ¬ I.member (P 33) 650
  o_33_651 : ¬ I.member (P 33) 651
  i_33_652 : I.member (P 33) 652
  o_33_653 : ¬ I.member (P 33) 653
  o_33_655 : ¬ I.member (P 33) 655
  o_33_657 : ¬ I.member (P 33) 657
  o_33_658 : ¬ I.member (P 33) 658
  i_33_659 : I.member (P 33) 659
  o_33_660 : ¬ I.member (P 33) 660
  o_33_661 : ¬ I.member (P 33) 661
  o_33_662 : ¬ I.member (P 33) 662
  o_33_666 : ¬ I.member (P 33) 666
  o_33_667 : ¬ I.member (P 33) 667
  o_33_668 : ¬ I.member (P 33) 668
  o_33_672 : ¬ I.member (P 33) 672
  o_33_674 : ¬ I.member (P 33) 674
  o_33_675 : ¬ I.member (P 33) 675
  o_33_676 : ¬ I.member (P 33) 676
  o_33_677 : ¬ I.member (P 33) 677
  o_33_678 : ¬ I.member (P 33) 678
  o_33_680 : ¬ I.member (P 33) 680
  o_33_684 : ¬ I.member (P 33) 684
  o_33_685 : ¬ I.member (P 33) 685
  o_33_686 : ¬ I.member (P 33) 686
  o_33_706 : ¬ I.member (P 33) 706
  o_33_708 : ¬ I.member (P 33) 708
  o_33_710 : ¬ I.member (P 33) 710
  o_33_716 : ¬ I.member (P 33) 716
  o_33_720 : ¬ I.member (P 33) 720
  o_33_722 : ¬ I.member (P 33) 722
  o_33_726 : ¬ I.member (P 33) 726
  o_33_740 : ¬ I.member (P 33) 740
  o_33_765 : ¬ I.member (P 33) 765
  o_33_768 : ¬ I.member (P 33) 768
  o_33_770 : ¬ I.member (P 33) 770
  o_33_775 : ¬ I.member (P 33) 775
  o_33_776 : ¬ I.member (P 33) 776
  o_33_785 : ¬ I.member (P 33) 785
  o_33_808 : ¬ I.member (P 33) 808
  o_33_809 : ¬ I.member (P 33) 809
  o_33_891 : ¬ I.member (P 33) 891
  o_33_892 : ¬ I.member (P 33) 892
  o_33_893 : ¬ I.member (P 33) 893
  o_33_930 : ¬ I.member (P 33) 930
  o_33_939 : ¬ I.member (P 33) 939
  o_33_940 : ¬ I.member (P 33) 940
  o_33_952 : ¬ I.member (P 33) 952
  o_33_963 : ¬ I.member (P 33) 963
  o_33_964 : ¬ I.member (P 33) 964
  o_33_969 : ¬ I.member (P 33) 969
  o_33_1009 : ¬ I.member (P 33) 1009
  o_33_1081 : ¬ I.member (P 33) 1081
  o_33_1084 : ¬ I.member (P 33) 1084
  o_33_1106 : ¬ I.member (P 33) 1106
  o_33_1122 : ¬ I.member (P 33) 1122
  o_33_1135 : ¬ I.member (P 33) 1135
  o_33_1184 : ¬ I.member (P 33) 1184
  o_33_1215 : ¬ I.member (P 33) 1215
  o_33_1216 : ¬ I.member (P 33) 1216
  o_33_1255 : ¬ I.member (P 33) 1255
  o_33_1270 : ¬ I.member (P 33) 1270
  o_33_1339 : ¬ I.member (P 33) 1339
  o_33_1344 : ¬ I.member (P 33) 1344
  o_33_1347 : ¬ I.member (P 33) 1347
  o_33_1377 : ¬ I.member (P 33) 1377
  o_33_1378 : ¬ I.member (P 33) 1378
  o_33_1379 : ¬ I.member (P 33) 1379
  o_33_1380 : ¬ I.member (P 33) 1380
  o_33_1386 : ¬ I.member (P 33) 1386
  o_33_1387 : ¬ I.member (P 33) 1387
  o_33_1388 : ¬ I.member (P 33) 1388
  o_33_1399 : ¬ I.member (P 33) 1399
  o_33_1405 : ¬ I.member (P 33) 1405
  o_33_1416 : ¬ I.member (P 33) 1416
  o_33_1425 : ¬ I.member (P 33) 1425
  o_33_1434 : ¬ I.member (P 33) 1434
  o_33_1441 : ¬ I.member (P 33) 1441
  o_33_1451 : ¬ I.member (P 33) 1451
  o_33_1459 : ¬ I.member (P 33) 1459
  o_33_1483 : ¬ I.member (P 33) 1483
  o_33_1485 : ¬ I.member (P 33) 1485
  o_33_1506 : ¬ I.member (P 33) 1506
  o_33_1510 : ¬ I.member (P 33) 1510
  o_33_1518 : ¬ I.member (P 33) 1518
  o_33_1519 : ¬ I.member (P 33) 1519
  o_33_1520 : ¬ I.member (P 33) 1520
  o_33_1530 : ¬ I.member (P 33) 1530
  o_33_1531 : ¬ I.member (P 33) 1531
  o_33_1532 : ¬ I.member (P 33) 1532
  o_33_1536 : ¬ I.member (P 33) 1536
  o_33_1537 : ¬ I.member (P 33) 1537
  o_33_1538 : ¬ I.member (P 33) 1538
  o_33_1540 : ¬ I.member (P 33) 1540
  o_33_1549 : ¬ I.member (P 33) 1549
  o_33_1617 : ¬ I.member (P 33) 1617
  o_33_1619 : ¬ I.member (P 33) 1619
  o_33_1680 : ¬ I.member (P 33) 1680
  o_33_1701 : ¬ I.member (P 33) 1701
  o_33_1702 : ¬ I.member (P 33) 1702
  o_33_1703 : ¬ I.member (P 33) 1703
  o_33_1779 : ¬ I.member (P 33) 1779
  o_33_1780 : ¬ I.member (P 33) 1780
  o_33_1781 : ¬ I.member (P 33) 1781
  o_33_1782 : ¬ I.member (P 33) 1782
  o_33_1783 : ¬ I.member (P 33) 1783
  o_33_1784 : ¬ I.member (P 33) 1784
  o_33_1788 : ¬ I.member (P 33) 1788
  o_33_1801 : ¬ I.member (P 33) 1801
  o_33_1805 : ¬ I.member (P 33) 1805
  o_33_1847 : ¬ I.member (P 33) 1847
  o_33_1862 : ¬ I.member (P 33) 1862
  o_33_1903 : ¬ I.member (P 33) 1903
  o_33_1946 : ¬ I.member (P 33) 1946
  o_33_2017 : ¬ I.member (P 33) 2017
  o_33_2043 : ¬ I.member (P 33) 2043
  o_33_2045 : ¬ I.member (P 33) 2045
  o_33_2066 : ¬ I.member (P 33) 2066
  o_33_2096 : ¬ I.member (P 33) 2096
  o_33_2114 : ¬ I.member (P 33) 2114
  o_33_2119 : ¬ I.member (P 33) 2119
  o_33_2145 : ¬ I.member (P 33) 2145
  o_33_2147 : ¬ I.member (P 33) 2147
  o_33_2179 : ¬ I.member (P 33) 2179
  i_206_0 : I.member (P 206) 0
  i_206_9 : I.member (P 206) 9
  i_206_100 : I.member (P 206) 100
  o_206_121 : ¬ I.member (P 206) 121
  i_206_2095 : I.member (P 206) 2095
  i_578_0 : I.member (P 578) 0
  i_578_16 : I.member (P 578) 16
  i_578_361 : I.member (P 578) 361
  i_578_786 : I.member (P 578) 786
  i_578_886 : I.member (P 578) 886
  o_578_1467 : ¬ I.member (P 578) 1467
  o_578_2021 : ¬ I.member (P 578) 2021
  i_578_2152 : I.member (P 578) 2152
  i_591_0 : I.member (P 591) 0
  i_591_245 : I.member (P 591) 245
  i_591_365 : I.member (P 591) 365
  i_591_791 : I.member (P 591) 791
  o_591_801 : ¬ I.member (P 591) 801
  i_591_809 : I.member (P 591) 809
  o_591_810 : ¬ I.member (P 591) 810
  o_591_940 : ¬ I.member (P 591) 940
  o_591_1240 : ¬ I.member (P 591) 1240
  o_591_1452 : ¬ I.member (P 591) 1452
  i_591_2145 : I.member (P 591) 2145
  sign_1 : D 1 = 0
  sign_3 : D 3 = 1856
  sign_4 : D 4 = 734
  sign_5 : D 5 = 32
  sign_11 : D 11 = 254
  sign_15 : D 15 = 255
  sign_17 : D 17 = 742
  sign_27 : D 27 = 32
  sign_28 : D 28 = 108
  sign_29 : D 29 = 392
  sign_33 : D 33 = 393
  sign_34 : D 34 = 32
  sign_45 : D 45 = 281
  sign_47 : D 47 = 765
  sign_82 : D 82 = 92
  sign_83 : D 83 = 108
  sign_101 : D 101 = 453
  sign_120 : D 120 = 607
  sign_121 : D 121 = 1621
  sign_245 : D 245 = 607
  sign_249 : D 249 = 255
  sign_282 : D 282 = 472
  sign_299 : D 299 = 281
  sign_356 : D 356 = 1102
  sign_360 : D 360 = 393
  sign_361 : D 361 = 377
  sign_363 : D 363 = 392
  sign_364 : D 364 = 2108
  sign_729 : D 729 = 810
  sign_730 : D 730 = 734
  sign_731 : D 731 = 972
  sign_735 : D 735 = 734
  sign_736 : D 736 = 1095
  sign_737 : D 737 = 742
  sign_747 : D 747 = 742
  sign_748 : D 748 = 765
  sign_749 : D 749 = 1102
  sign_783 : D 783 = 999
  sign_784 : D 784 = 349
  sign_785 : D 785 = 765
  sign_807 : D 807 = 2108
  sign_808 : D 808 = 1621
  sign_892 : D 892 = 483
  sign_893 : D 893 = 1055
  sign_931 : D 931 = 2098
  sign_932 : D 932 = 2049
  sign_1131 : D 1131 = 650
  sign_1132 : D 1132 = 483
  sign_1133 : D 1133 = 349
  sign_1215 : D 1215 = 999
  sign_1256 : D 1256 = 1936
  sign_1416 : D 1416 = 1842
  sign_1417 : D 1417 = 1856
  sign_1418 : D 1418 = 2108
  sign_1419 : D 1419 = 2098
  sign_1420 : D 1420 = 1856
  sign_1421 : D 1421 = 1936
  sign_1425 : D 1425 = 1842
  sign_1426 : D 1426 = 1788
  sign_1427 : D 1427 = 1925
  sign_1443 : D 1443 = 349
  sign_1445 : D 1445 = 1788
  sign_1455 : D 1455 = 1102
  sign_1456 : D 1456 = 650
  sign_1457 : D 1457 = 1095

private structure Known {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (P : Nat → Plane) : Prop where
  i_20_0 : I.member (P 20) 0
  i_20_4 : I.member (P 20) 4
  o_20_10 : ¬ I.member (P 20) 10
  i_20_68 : I.member (P 20) 68
  o_20_339 : ¬ I.member (P 20) 339
  i_20_730 : I.member (P 20) 730
  i_20_784 : I.member (P 20) 784
  i_20_786 : I.member (P 20) 786
  i_20_1833 : I.member (P 20) 1833
  i_33_0 : I.member (P 33) 0
  o_33_1 : ¬ I.member (P 33) 1
  o_33_2 : ¬ I.member (P 33) 2
  o_33_3 : ¬ I.member (P 33) 3
  o_33_7 : ¬ I.member (P 33) 7
  o_33_11 : ¬ I.member (P 33) 11
  o_33_15 : ¬ I.member (P 33) 15
  o_33_23 : ¬ I.member (P 33) 23
  o_33_28 : ¬ I.member (P 33) 28
  o_33_29 : ¬ I.member (P 33) 29
  o_33_30 : ¬ I.member (P 33) 30
  o_33_34 : ¬ I.member (P 33) 34
  o_33_35 : ¬ I.member (P 33) 35
  o_33_39 : ¬ I.member (P 33) 39
  o_33_40 : ¬ I.member (P 33) 40
  i_33_41 : I.member (P 33) 41
  o_33_42 : ¬ I.member (P 33) 42
  o_33_43 : ¬ I.member (P 33) 43
  o_33_44 : ¬ I.member (P 33) 44
  o_33_45 : ¬ I.member (P 33) 45
  o_33_48 : ¬ I.member (P 33) 48
  i_33_49 : I.member (P 33) 49
  o_33_50 : ¬ I.member (P 33) 50
  o_33_51 : ¬ I.member (P 33) 51
  o_33_57 : ¬ I.member (P 33) 57
  o_33_64 : ¬ I.member (P 33) 64
  o_33_66 : ¬ I.member (P 33) 66
  o_33_67 : ¬ I.member (P 33) 67
  o_33_68 : ¬ I.member (P 33) 68
  o_33_76 : ¬ I.member (P 33) 76
  o_33_78 : ¬ I.member (P 33) 78
  o_33_79 : ¬ I.member (P 33) 79
  o_33_80 : ¬ I.member (P 33) 80
  o_33_83 : ¬ I.member (P 33) 83
  o_33_84 : ¬ I.member (P 33) 84
  o_33_89 : ¬ I.member (P 33) 89
  o_33_95 : ¬ I.member (P 33) 95
  o_33_101 : ¬ I.member (P 33) 101
  o_33_118 : ¬ I.member (P 33) 118
  o_33_119 : ¬ I.member (P 33) 119
  o_33_120 : ¬ I.member (P 33) 120
  o_33_121 : ¬ I.member (P 33) 121
  o_33_122 : ¬ I.member (P 33) 122
  o_33_142 : ¬ I.member (P 33) 142
  o_33_143 : ¬ I.member (P 33) 143
  o_33_150 : ¬ I.member (P 33) 150
  o_33_165 : ¬ I.member (P 33) 165
  o_33_166 : ¬ I.member (P 33) 166
  o_33_167 : ¬ I.member (P 33) 167
  o_33_171 : ¬ I.member (P 33) 171
  i_33_172 : I.member (P 33) 172
  o_33_173 : ¬ I.member (P 33) 173
  o_33_179 : ¬ I.member (P 33) 179
  o_33_182 : ¬ I.member (P 33) 182
  o_33_189 : ¬ I.member (P 33) 189
  o_33_190 : ¬ I.member (P 33) 190
  o_33_191 : ¬ I.member (P 33) 191
  o_33_198 : ¬ I.member (P 33) 198
  o_33_204 : ¬ I.member (P 33) 204
  o_33_205 : ¬ I.member (P 33) 205
  o_33_206 : ¬ I.member (P 33) 206
  o_33_211 : ¬ I.member (P 33) 211
  o_33_226 : ¬ I.member (P 33) 226
  o_33_228 : ¬ I.member (P 33) 228
  o_33_230 : ¬ I.member (P 33) 230
  o_33_243 : ¬ I.member (P 33) 243
  o_33_249 : ¬ I.member (P 33) 249
  o_33_252 : ¬ I.member (P 33) 252
  o_33_256 : ¬ I.member (P 33) 256
  o_33_263 : ¬ I.member (P 33) 263
  o_33_269 : ¬ I.member (P 33) 269
  o_33_273 : ¬ I.member (P 33) 273
  o_33_275 : ¬ I.member (P 33) 275
  o_33_282 : ¬ I.member (P 33) 282
  o_33_283 : ¬ I.member (P 33) 283
  i_33_284 : I.member (P 33) 284
  o_33_289 : ¬ I.member (P 33) 289
  o_33_291 : ¬ I.member (P 33) 291
  o_33_292 : ¬ I.member (P 33) 292
  o_33_305 : ¬ I.member (P 33) 305
  o_33_308 : ¬ I.member (P 33) 308
  o_33_323 : ¬ I.member (P 33) 323
  o_33_336 : ¬ I.member (P 33) 336
  o_33_343 : ¬ I.member (P 33) 343
  o_33_354 : ¬ I.member (P 33) 354
  o_33_355 : ¬ I.member (P 33) 355
  o_33_359 : ¬ I.member (P 33) 359
  o_33_363 : ¬ I.member (P 33) 363
  o_33_379 : ¬ I.member (P 33) 379
  o_33_381 : ¬ I.member (P 33) 381
  o_33_383 : ¬ I.member (P 33) 383
  o_33_384 : ¬ I.member (P 33) 384
  o_33_395 : ¬ I.member (P 33) 395
  o_33_399 : ¬ I.member (P 33) 399
  o_33_400 : ¬ I.member (P 33) 400
  o_33_402 : ¬ I.member (P 33) 402
  o_33_403 : ¬ I.member (P 33) 403
  o_33_404 : ¬ I.member (P 33) 404
  o_33_405 : ¬ I.member (P 33) 405
  o_33_406 : ¬ I.member (P 33) 406
  o_33_407 : ¬ I.member (P 33) 407
  o_33_410 : ¬ I.member (P 33) 410
  o_33_414 : ¬ I.member (P 33) 414
  o_33_430 : ¬ I.member (P 33) 430
  o_33_444 : ¬ I.member (P 33) 444
  o_33_453 : ¬ I.member (P 33) 453
  o_33_454 : ¬ I.member (P 33) 454
  o_33_472 : ¬ I.member (P 33) 472
  o_33_486 : ¬ I.member (P 33) 486
  o_33_487 : ¬ I.member (P 33) 487
  o_33_488 : ¬ I.member (P 33) 488
  o_33_489 : ¬ I.member (P 33) 489
  o_33_491 : ¬ I.member (P 33) 491
  o_33_495 : ¬ I.member (P 33) 495
  o_33_496 : ¬ I.member (P 33) 496
  o_33_497 : ¬ I.member (P 33) 497
  o_33_507 : ¬ I.member (P 33) 507
  o_33_513 : ¬ I.member (P 33) 513
  o_33_514 : ¬ I.member (P 33) 514
  o_33_516 : ¬ I.member (P 33) 516
  o_33_527 : ¬ I.member (P 33) 527
  o_33_529 : ¬ I.member (P 33) 529
  o_33_530 : ¬ I.member (P 33) 530
  o_33_535 : ¬ I.member (P 33) 535
  o_33_536 : ¬ I.member (P 33) 536
  o_33_543 : ¬ I.member (P 33) 543
  o_33_544 : ¬ I.member (P 33) 544
  o_33_565 : ¬ I.member (P 33) 565
  o_33_568 : ¬ I.member (P 33) 568
  o_33_581 : ¬ I.member (P 33) 581
  o_33_585 : ¬ I.member (P 33) 585
  o_33_599 : ¬ I.member (P 33) 599
  o_33_608 : ¬ I.member (P 33) 608
  o_33_629 : ¬ I.member (P 33) 629
  o_33_636 : ¬ I.member (P 33) 636
  o_33_644 : ¬ I.member (P 33) 644
  o_33_648 : ¬ I.member (P 33) 648
  o_33_649 : ¬ I.member (P 33) 649
  o_33_650 : ¬ I.member (P 33) 650
  o_33_651 : ¬ I.member (P 33) 651
  i_33_652 : I.member (P 33) 652
  o_33_653 : ¬ I.member (P 33) 653
  o_33_655 : ¬ I.member (P 33) 655
  o_33_657 : ¬ I.member (P 33) 657
  o_33_658 : ¬ I.member (P 33) 658
  i_33_659 : I.member (P 33) 659
  o_33_660 : ¬ I.member (P 33) 660
  o_33_661 : ¬ I.member (P 33) 661
  o_33_662 : ¬ I.member (P 33) 662
  o_33_666 : ¬ I.member (P 33) 666
  o_33_667 : ¬ I.member (P 33) 667
  o_33_668 : ¬ I.member (P 33) 668
  o_33_672 : ¬ I.member (P 33) 672
  o_33_674 : ¬ I.member (P 33) 674
  o_33_675 : ¬ I.member (P 33) 675
  o_33_676 : ¬ I.member (P 33) 676
  o_33_677 : ¬ I.member (P 33) 677
  o_33_678 : ¬ I.member (P 33) 678
  o_33_680 : ¬ I.member (P 33) 680
  o_33_684 : ¬ I.member (P 33) 684
  o_33_685 : ¬ I.member (P 33) 685
  o_33_686 : ¬ I.member (P 33) 686
  o_33_706 : ¬ I.member (P 33) 706
  o_33_708 : ¬ I.member (P 33) 708
  o_33_710 : ¬ I.member (P 33) 710
  o_33_716 : ¬ I.member (P 33) 716
  o_33_720 : ¬ I.member (P 33) 720
  o_33_722 : ¬ I.member (P 33) 722
  o_33_726 : ¬ I.member (P 33) 726
  o_33_740 : ¬ I.member (P 33) 740
  o_33_765 : ¬ I.member (P 33) 765
  o_33_768 : ¬ I.member (P 33) 768
  o_33_770 : ¬ I.member (P 33) 770
  o_33_775 : ¬ I.member (P 33) 775
  o_33_776 : ¬ I.member (P 33) 776
  o_33_785 : ¬ I.member (P 33) 785
  o_33_808 : ¬ I.member (P 33) 808
  o_33_809 : ¬ I.member (P 33) 809
  o_33_891 : ¬ I.member (P 33) 891
  o_33_892 : ¬ I.member (P 33) 892
  o_33_893 : ¬ I.member (P 33) 893
  o_33_930 : ¬ I.member (P 33) 930
  o_33_939 : ¬ I.member (P 33) 939
  o_33_940 : ¬ I.member (P 33) 940
  o_33_952 : ¬ I.member (P 33) 952
  o_33_963 : ¬ I.member (P 33) 963
  o_33_964 : ¬ I.member (P 33) 964
  o_33_969 : ¬ I.member (P 33) 969
  o_33_1009 : ¬ I.member (P 33) 1009
  o_33_1081 : ¬ I.member (P 33) 1081
  o_33_1084 : ¬ I.member (P 33) 1084
  o_33_1106 : ¬ I.member (P 33) 1106
  o_33_1122 : ¬ I.member (P 33) 1122
  o_33_1135 : ¬ I.member (P 33) 1135
  o_33_1184 : ¬ I.member (P 33) 1184
  o_33_1215 : ¬ I.member (P 33) 1215
  o_33_1216 : ¬ I.member (P 33) 1216
  o_33_1255 : ¬ I.member (P 33) 1255
  o_33_1270 : ¬ I.member (P 33) 1270
  o_33_1339 : ¬ I.member (P 33) 1339
  o_33_1344 : ¬ I.member (P 33) 1344
  o_33_1347 : ¬ I.member (P 33) 1347
  o_33_1377 : ¬ I.member (P 33) 1377
  o_33_1378 : ¬ I.member (P 33) 1378
  o_33_1379 : ¬ I.member (P 33) 1379
  o_33_1380 : ¬ I.member (P 33) 1380
  o_33_1386 : ¬ I.member (P 33) 1386
  o_33_1387 : ¬ I.member (P 33) 1387
  o_33_1388 : ¬ I.member (P 33) 1388
  o_33_1399 : ¬ I.member (P 33) 1399
  o_33_1405 : ¬ I.member (P 33) 1405
  o_33_1416 : ¬ I.member (P 33) 1416
  o_33_1425 : ¬ I.member (P 33) 1425
  o_33_1434 : ¬ I.member (P 33) 1434
  o_33_1441 : ¬ I.member (P 33) 1441
  o_33_1451 : ¬ I.member (P 33) 1451
  o_33_1459 : ¬ I.member (P 33) 1459
  o_33_1483 : ¬ I.member (P 33) 1483
  o_33_1485 : ¬ I.member (P 33) 1485
  o_33_1506 : ¬ I.member (P 33) 1506
  o_33_1510 : ¬ I.member (P 33) 1510
  o_33_1518 : ¬ I.member (P 33) 1518
  o_33_1519 : ¬ I.member (P 33) 1519
  o_33_1520 : ¬ I.member (P 33) 1520
  o_33_1530 : ¬ I.member (P 33) 1530
  o_33_1531 : ¬ I.member (P 33) 1531
  o_33_1532 : ¬ I.member (P 33) 1532
  o_33_1536 : ¬ I.member (P 33) 1536
  o_33_1537 : ¬ I.member (P 33) 1537
  o_33_1538 : ¬ I.member (P 33) 1538
  o_33_1540 : ¬ I.member (P 33) 1540
  o_33_1549 : ¬ I.member (P 33) 1549
  o_33_1617 : ¬ I.member (P 33) 1617
  o_33_1619 : ¬ I.member (P 33) 1619
  o_33_1680 : ¬ I.member (P 33) 1680
  o_33_1701 : ¬ I.member (P 33) 1701
  o_33_1702 : ¬ I.member (P 33) 1702
  o_33_1703 : ¬ I.member (P 33) 1703
  o_33_1779 : ¬ I.member (P 33) 1779
  o_33_1780 : ¬ I.member (P 33) 1780
  o_33_1781 : ¬ I.member (P 33) 1781
  o_33_1782 : ¬ I.member (P 33) 1782
  o_33_1783 : ¬ I.member (P 33) 1783
  o_33_1784 : ¬ I.member (P 33) 1784
  o_33_1788 : ¬ I.member (P 33) 1788
  o_33_1801 : ¬ I.member (P 33) 1801
  o_33_1805 : ¬ I.member (P 33) 1805
  o_33_1847 : ¬ I.member (P 33) 1847
  o_33_1862 : ¬ I.member (P 33) 1862
  o_33_1903 : ¬ I.member (P 33) 1903
  o_33_1946 : ¬ I.member (P 33) 1946
  o_33_2017 : ¬ I.member (P 33) 2017
  o_33_2043 : ¬ I.member (P 33) 2043
  o_33_2045 : ¬ I.member (P 33) 2045
  o_33_2066 : ¬ I.member (P 33) 2066
  o_33_2096 : ¬ I.member (P 33) 2096
  o_33_2114 : ¬ I.member (P 33) 2114
  o_33_2119 : ¬ I.member (P 33) 2119
  o_33_2145 : ¬ I.member (P 33) 2145
  o_33_2147 : ¬ I.member (P 33) 2147
  o_33_2179 : ¬ I.member (P 33) 2179
  i_206_0 : I.member (P 206) 0
  i_206_9 : I.member (P 206) 9
  i_206_100 : I.member (P 206) 100
  o_206_121 : ¬ I.member (P 206) 121
  i_206_2095 : I.member (P 206) 2095
  i_578_0 : I.member (P 578) 0
  i_578_16 : I.member (P 578) 16
  i_578_361 : I.member (P 578) 361
  i_578_786 : I.member (P 578) 786
  i_578_886 : I.member (P 578) 886
  o_578_1467 : ¬ I.member (P 578) 1467
  o_578_2021 : ¬ I.member (P 578) 2021
  i_578_2152 : I.member (P 578) 2152
  i_591_0 : I.member (P 591) 0
  i_591_245 : I.member (P 591) 245
  i_591_365 : I.member (P 591) 365
  i_591_791 : I.member (P 591) 791
  o_591_801 : ¬ I.member (P 591) 801
  i_591_809 : I.member (P 591) 809
  o_591_810 : ¬ I.member (P 591) 810
  o_591_940 : ¬ I.member (P 591) 940
  o_591_1240 : ¬ I.member (P 591) 1240
  o_591_1452 : ¬ I.member (P 591) 1452
  i_591_2145 : I.member (P 591) 2145
  o_20_924 : ¬ I.member (P 20) 924
  o_20_311 : ¬ I.member (P 20) 311
  o_33_1563 : ¬ I.member (P 33) 1563
  i_33_1535 : I.member (P 33) 1535
  i_33_1488 : I.member (P 33) 1488
  o_33_1666 : ¬ I.member (P 33) 1666
  o_33_2128 : ¬ I.member (P 33) 2128
  o_33_1850 : ¬ I.member (P 33) 1850
  o_33_787 : ¬ I.member (P 33) 787
  o_33_1844 : ¬ I.member (P 33) 1844
  o_33_1079 : ¬ I.member (P 33) 1079
  o_33_1569 : ¬ I.member (P 33) 1569
  o_33_799 : ¬ I.member (P 33) 799
  o_33_717 : ¬ I.member (P 33) 717
  o_33_1062 : ¬ I.member (P 33) 1062
  o_33_1496 : ¬ I.member (P 33) 1496
  o_33_763 : ¬ I.member (P 33) 763
  o_33_842 : ¬ I.member (P 33) 842
  o_33_1704 : ¬ I.member (P 33) 1704
  o_33_2001 : ¬ I.member (P 33) 2001
  o_33_493 : ¬ I.member (P 33) 493
  o_33_1059 : ¬ I.member (P 33) 1059
  o_33_1481 : ¬ I.member (P 33) 1481
  o_33_1508 : ¬ I.member (P 33) 1508
  o_33_1476 : ¬ I.member (P 33) 1476
  o_33_1471 : ¬ I.member (P 33) 1471
  o_33_750 : ¬ I.member (P 33) 750
  o_33_2171 : ¬ I.member (P 33) 2171
  o_33_1511 : ¬ I.member (P 33) 1511
  o_33_1807 : ¬ I.member (P 33) 1807
  o_33_2151 : ¬ I.member (P 33) 2151
  o_33_1064 : ¬ I.member (P 33) 1064
  o_33_75 : ¬ I.member (P 33) 75
  o_33_805 : ¬ I.member (P 33) 805
  o_33_74 : ¬ I.member (P 33) 74
  o_33_1776 : ¬ I.member (P 33) 1776
  o_33_654 : ¬ I.member (P 33) 654
  o_33_1096 : ¬ I.member (P 33) 1096
  o_33_1090 : ¬ I.member (P 33) 1090
  o_33_1842 : ¬ I.member (P 33) 1842
  o_33_735 : ¬ I.member (P 33) 735
  o_33_1965 : ¬ I.member (P 33) 1965
  o_33_1527 : ¬ I.member (P 33) 1527
  o_33_168 : ¬ I.member (P 33) 168
  o_33_1470 : ¬ I.member (P 33) 1470
  o_33_1489 : ¬ I.member (P 33) 1489
  o_33_237 : ¬ I.member (P 33) 237
  o_33_38 : ¬ I.member (P 33) 38
  o_33_1089 : ¬ I.member (P 33) 1089
  o_33_1751 : ¬ I.member (P 33) 1751
  o_33_734 : ¬ I.member (P 33) 734
  o_33_843 : ¬ I.member (P 33) 843
  o_206_1615 : ¬ I.member (P 206) 1615
  o_578_1579 : ¬ I.member (P 578) 1579
  o_578_1220 : ¬ I.member (P 578) 1220
  o_591_944 : ¬ I.member (P 591) 944
  o_591_117 : ¬ I.member (P 591) 117
  o_591_8 : ¬ I.member (P 591) 8
  o_591_2036 : ¬ I.member (P 591) 2036
  o_591_2014 : ¬ I.member (P 591) 2014
  o_20_76 : ¬ I.member (P 20) 76
  o_33_8 : ¬ I.member (P 33) 8
  o_33_1789 : ¬ I.member (P 33) 1789
  o_33_1500 : ¬ I.member (P 33) 1500
  o_33_946 : ¬ I.member (P 33) 946
  o_33_1509 : ¬ I.member (P 33) 1509
  o_33_47 : ¬ I.member (P 33) 47
  o_33_5 : ¬ I.member (P 33) 5
  o_33_212 : ¬ I.member (P 33) 212
  o_33_1589 : ¬ I.member (P 33) 1589
  o_33_1533 : ¬ I.member (P 33) 1533
  o_33_1749 : ¬ I.member (P 33) 1749
  o_33_385 : ¬ I.member (P 33) 385
  o_33_1063 : ¬ I.member (P 33) 1063
  o_33_1587 : ¬ I.member (P 33) 1587
  o_33_1632 : ¬ I.member (P 33) 1632
  o_33_1033 : ¬ I.member (P 33) 1033
  o_33_2105 : ¬ I.member (P 33) 2105
  o_33_1743 : ¬ I.member (P 33) 1743
  o_33_1176 : ¬ I.member (P 33) 1176
  o_33_679 : ¬ I.member (P 33) 679
  o_33_802 : ¬ I.member (P 33) 802
  o_33_1105 : ¬ I.member (P 33) 1105
  o_33_1340 : ¬ I.member (P 33) 1340
  o_33_1183 : ¬ I.member (P 33) 1183
  o_33_692 : ¬ I.member (P 33) 692
  o_33_2124 : ¬ I.member (P 33) 2124
  o_33_603 : ¬ I.member (P 33) 603
  o_33_2156 : ¬ I.member (P 33) 2156
  o_33_1490 : ¬ I.member (P 33) 1490
  o_33_2127 : ¬ I.member (P 33) 2127
  o_33_2153 : ¬ I.member (P 33) 2153
  o_33_1588 : ¬ I.member (P 33) 1588
  o_33_1706 : ¬ I.member (P 33) 1706
  o_33_1843 : ¬ I.member (P 33) 1843
  o_33_1534 : ¬ I.member (P 33) 1534
  o_33_1507 : ¬ I.member (P 33) 1507
  o_33_1777 : ¬ I.member (P 33) 1777
  o_33_2146 : ¬ I.member (P 33) 2146
  o_33_1750 : ¬ I.member (P 33) 1750
  o_578_127 : ¬ I.member (P 578) 127
  o_591_735 : ¬ I.member (P 591) 735
  o_591_305 : ¬ I.member (P 591) 305
  o_591_1657 : ¬ I.member (P 591) 1657
  o_33_27 : ¬ I.member (P 33) 27
  o_33_748 : ¬ I.member (P 33) 748
  o_33_1443 : ¬ I.member (P 33) 1443
  o_33_281 : ¬ I.member (P 33) 281
  o_33_1524 : ¬ I.member (P 33) 1524
  o_33_202 : ¬ I.member (P 33) 202
  o_33_774 : ¬ I.member (P 33) 774
  o_33_1640 : ¬ I.member (P 33) 1640
  o_33_1767 : ¬ I.member (P 33) 1767
  o_33_2032 : ¬ I.member (P 33) 2032
  o_33_621 : ¬ I.member (P 33) 621
  o_33_791 : ¬ I.member (P 33) 791
  o_33_637 : ¬ I.member (P 33) 637
  o_33_1487 : ¬ I.member (P 33) 1487
  o_33_800 : ¬ I.member (P 33) 800
  o_578_503 : ¬ I.member (P 578) 503
  o_578_121 : ¬ I.member (P 578) 121
  o_33_1133 : ¬ I.member (P 33) 1133
  o_33_1003 : ¬ I.member (P 33) 1003
  o_33_841 : ¬ I.member (P 33) 841
  o_578_1617 : ¬ I.member (P 578) 1617

private theorem close_marks {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (A : Initial I D P) (root : D 112 = 1637) : Known I P := by
  have or_801 : D 801 = 1637 := (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).1
  have k294 : ¬ I.member (P 20) 924 := fun hin =>
    A.o_20_10 ((NativeBinary.line_membership_iff I D C E (P 20) 784 10 924 801 1637 A.i_20_784 or_801 (by decide)).mpr hin)
  have or_944 : D 944 = 1637 := (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).2
  have k295 : ¬ I.member (P 20) 311 := fun hin =>
    A.o_20_339 ((NativeBinary.line_membership_iff I D C E (P 20) 1833 311 339 944 1637 A.i_20_1833 or_944 (by decide)).mp hin)
  have k296 : ¬ I.member (P 33) 1563 := fun hin =>
    A.o_33_150 ((NativeBinary.line_membership_iff I D C E (P 33) 41 150 1563 112 1637 A.i_33_41 root (by decide)).mpr hin)
  have k297 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 A.i_33_41 root (by decide)).mp A.i_33_172
  have k298 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 A.i_33_49 A.sign_748 (by decide)).mpr k297
  have k299 : ¬ I.member (P 33) 1666 := fun hin =>
    A.o_33_150 ((NativeBinary.line_membership_iff I D C E (P 33) 172 150 1666 112 1637 A.i_33_172 root (by decide)).mpr hin)
  have k300 : ¬ I.member (P 33) 2128 := fun hin =>
    A.o_33_668 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 668 2128 1457 1095 k298 A.sign_1457 (by decide)).mpr hin)
  have k301 : ¬ I.member (P 33) 1850 := fun hin =>
    A.o_33_28 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 28 1850 736 1095 k298 A.sign_736 (by decide)).mpr hin)
  have k302 : ¬ I.member (P 33) 787 := fun hin =>
    A.o_33_770 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 770 787 748 765 k298 A.sign_748 (by decide)).mpr hin)
  have k303 : ¬ I.member (P 33) 1844 := fun hin =>
    A.o_33_50 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 50 1844 749 1102 k298 A.sign_749 (by decide)).mpr hin)
  have k304 : ¬ I.member (P 33) 1079 := fun hin =>
    A.o_33_1485 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1079 1485 1420 1856 k298 A.sign_1420 (by decide)).mp hin)
  have k305 : ¬ I.member (P 33) 1569 := fun hin =>
    A.o_33_30 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 30 1569 729 810 k298 A.sign_729 (by decide)).mpr hin)
  have k306 : ¬ I.member (P 33) 799 := fun hin =>
    A.o_33_667 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 667 799 1456 650 k298 A.sign_1456 (by decide)).mpr hin)
  have k307 : ¬ I.member (P 33) 717 := fun hin =>
    A.o_33_726 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 717 726 1416 1842 k298 A.sign_1416 (by decide)).mp hin)
  have k308 : ¬ I.member (P 33) 1062 := fun hin =>
    A.o_33_1506 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1062 1506 1425 1842 k298 A.sign_1425 (by decide)).mp hin)
  have k309 : ¬ I.member (P 33) 1496 := fun hin =>
    A.o_33_29 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 29 1496 737 742 k298 A.sign_737 (by decide)).mpr hin)
  have k310 : ¬ I.member (P 33) 763 := fun hin =>
    A.o_33_768 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 763 768 737 742 k298 A.sign_737 (by decide)).mp hin)
  have k311 : ¬ I.member (P 33) 842 := fun hin =>
    A.o_33_343 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 343 842 1132 483 k298 A.sign_1132 (by decide)).mpr hin)
  have k312 : ¬ I.member (P 33) 1704 := fun hin =>
    A.o_33_3 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 3 1704 783 999 k298 A.sign_783 (by decide)).mpr hin)
  have k313 : ¬ I.member (P 33) 2001 := fun hin =>
    A.o_33_516 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 516 2001 1215 999 k298 A.sign_1215 (by decide)).mpr hin)
  have k314 : ¬ I.member (P 33) 493 := fun hin =>
    A.o_33_649 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 493 649 1256 1936 k297 A.sign_1256 (by decide)).mp hin)
  have k315 : ¬ I.member (P 33) 1059 := fun hin =>
    A.o_33_808 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 808 1059 736 1095 k297 A.sign_736 (by decide)).mpr hin)
  have k316 : ¬ I.member (P 33) 1481 := fun hin =>
    A.o_33_1537 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1481 1537 27 32 k297 A.sign_27 (by decide)).mp hin)
  have k317 : ¬ I.member (P 33) 1508 := fun hin =>
    A.o_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 k297 A.sign_27 (by decide)).mp hin)
  have k318 : ¬ I.member (P 33) 1476 := fun hin =>
    A.o_33_1530 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1476 1530 34 32 k297 A.sign_34 (by decide)).mp hin)
  have k319 : ¬ I.member (P 33) 1471 := fun hin =>
    A.o_33_66 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 66 1471 748 765 k297 A.sign_748 (by decide)).mpr hin)
  have k320 : ¬ I.member (P 33) 750 := fun hin =>
    k302 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 750 787 785 765 k297 A.sign_785 (by decide)).mp hin)
  have k321 : ¬ I.member (P 33) 2171 := fun hin =>
    A.o_33_2147 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 2147 2171 360 393 k297 A.sign_360 (by decide)).mpr hin)
  have k322 : ¬ I.member (P 33) 1511 := fun hin =>
    k303 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1511 1844 33 393 k297 A.sign_33 (by decide)).mp hin)
  have k323 : ¬ I.member (P 33) 1807 := fun hin =>
    A.o_33_67 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 67 1807 749 1102 k297 A.sign_749 (by decide)).mpr hin)
  have k324 : ¬ I.member (P 33) 2151 := fun hin =>
    A.o_33_686 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 686 2151 1455 1102 k297 A.sign_1455 (by decide)).mpr hin)
  have k325 : ¬ I.member (P 33) 1064 := fun hin =>
    A.o_33_48 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 48 1064 784 349 k297 A.sign_784 (by decide)).mpr hin)
  have k326 : ¬ I.member (P 33) 75 := fun hin =>
    A.o_33_1536 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 75 1536 730 734 k297 A.sign_730 (by decide)).mp hin)
  have k327 : ¬ I.member (P 33) 805 := fun hin =>
    A.o_33_809 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 805 809 730 734 k297 A.sign_730 (by decide)).mp hin)
  have k328 : ¬ I.member (P 33) 74 := fun hin =>
    A.o_33_1531 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 74 1531 735 734 k297 A.sign_735 (by decide)).mp hin)
  have k329 : ¬ I.member (P 33) 1776 := fun hin =>
    A.o_33_76 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 76 1776 731 972 k297 A.sign_731 (by decide)).mpr hin)
  have k330 : ¬ I.member (P 33) 654 := fun hin =>
    A.o_33_648 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 648 654 1420 1856 k297 A.sign_1420 (by decide)).mpr hin)
  have k331 : ¬ I.member (P 33) 1096 := fun hin =>
    A.o_33_1532 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1096 1532 1420 1856 k297 A.sign_1420 (by decide)).mp hin)
  have k332 : ¬ I.member (P 33) 1090 := fun hin =>
    A.o_33_1538 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1090 1538 1417 1856 k297 A.sign_1417 (by decide)).mp hin)
  have k333 : ¬ I.member (P 33) 1842 := fun hin =>
    A.o_33_1506 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1506 1842 29 392 k297 A.sign_29 (by decide)).mpr hin)
  have k334 : ¬ I.member (P 33) 735 := fun hin =>
    A.o_33_684 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 684 735 1456 650 k297 A.sign_1456 (by decide)).mpr hin)
  have k335 : ¬ I.member (P 33) 1965 := fun hin =>
    k313 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1965 2001 299 281 k297 A.sign_299 (by decide)).mp hin)
  have k336 : ¬ I.member (P 33) 1527 := fun hin =>
    A.o_33_68 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 68 1527 747 742 k297 A.sign_747 (by decide)).mpr hin)
  have k337 : ¬ I.member (P 33) 168 := fun hin =>
    A.o_33_650 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 168 650 931 2098 k297 A.sign_931 (by decide)).mp hin)
  have k338 : ¬ I.member (P 33) 1470 := fun hin =>
    A.o_33_1081 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1081 1470 1426 1788 k297 A.sign_1426 (by decide)).mpr hin)
  have k339 : ¬ I.member (P 33) 1489 := fun hin =>
    k308 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1062 1489 1445 1788 k297 A.sign_1445 (by decide)).mpr hin)
  have k340 : ¬ I.member (P 33) 237 := fun hin =>
    A.o_33_1009 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 237 1009 892 483 k297 A.sign_892 (by decide)).mp hin)
  have k341 : ¬ I.member (P 33) 38 := fun hin =>
    A.o_33_655 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 38 655 807 2108 k297 A.sign_807 (by decide)).mp hin)
  have k342 : ¬ I.member (P 33) 1089 := fun hin =>
    A.o_33_1788 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1089 1788 1418 2108 k297 A.sign_1418 (by decide)).mp hin)
  have k343 : ¬ I.member (P 33) 1751 := fun hin =>
    A.o_33_50 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 50 1751 783 999 k297 A.sign_783 (by decide)).mpr hin)
  have k344 : ¬ I.member (P 33) 734 := fun hin =>
    k299 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 734 1666 801 1637 k297 or_801 (by decide)).mp hin)
  have k345 : ¬ I.member (P 33) 843 := fun hin =>
    k296 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 843 1563 944 1637 k297 or_944 (by decide)).mp hin)
  have k346 : ¬ I.member (P 206) 1615 := fun hin =>
    A.o_206_121 ((NativeBinary.line_membership_iff I D C E (P 206) 9 121 1615 112 1637 A.i_206_9 root (by decide)).mpr hin)
  have k347 : ¬ I.member (P 578) 1579 := fun hin =>
    A.o_578_1467 ((NativeBinary.line_membership_iff I D C E (P 578) 886 1467 1579 944 1637 A.i_578_886 or_944 (by decide)).mpr hin)
  have k348 : ¬ I.member (P 578) 1220 := fun hin =>
    A.o_578_2021 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 1220 2021 944 1637 A.i_578_2152 or_944 (by decide)).mp hin)
  have k349 : ¬ I.member (P 591) 944 := fun hin =>
    A.o_591_801 ((NativeBinary.line_membership_iff I D C E (P 591) 0 801 944 801 1637 A.i_591_0 or_801 (by decide)).mpr hin)
  have k350 : ¬ I.member (P 591) 117 := fun hin =>
    A.o_591_810 ((NativeBinary.line_membership_iff I D C E (P 591) 791 117 810 944 1637 A.i_591_791 or_944 (by decide)).mp hin)
  have k351 : ¬ I.member (P 591) 8 := fun hin =>
    A.o_591_940 ((NativeBinary.line_membership_iff I D C E (P 591) 809 8 940 801 1637 A.i_591_809 or_801 (by decide)).mp hin)
  have k352 : ¬ I.member (P 591) 2036 := fun hin =>
    A.o_591_1452 ((NativeBinary.line_membership_iff I D C E (P 591) 2145 1452 2036 801 1637 A.i_591_2145 or_801 (by decide)).mpr hin)
  have k353 : ¬ I.member (P 591) 2014 := fun hin =>
    A.o_591_1240 ((NativeBinary.line_membership_iff I D C E (P 591) 2145 1240 2014 944 1637 A.i_591_2145 or_944 (by decide)).mpr hin)
  have k354 : ¬ I.member (P 20) 76 := fun hin =>
    k295 ((NativeBinary.line_membership_iff I D C E (P 20) 68 76 311 11 254 A.i_20_68 A.sign_11 (by decide)).mp hin)
  have k355 : ¬ I.member (P 33) 8 := fun hin =>
    k334 ((NativeBinary.line_membership_iff I D C E (P 33) 0 8 735 4 734 A.i_33_0 A.sign_4 (by decide)).mp hin)
  have k356 : ¬ I.member (P 33) 1789 := fun hin =>
    k341 ((NativeBinary.line_membership_iff I D C E (P 33) 41 38 1789 3 1856 A.i_33_41 A.sign_3 (by decide)).mpr hin)
  have k357 : ¬ I.member (P 33) 1500 := fun hin =>
    k317 ((NativeBinary.line_membership_iff I D C E (P 33) 41 1500 1508 737 742 A.i_33_41 A.sign_737 (by decide)).mp hin)
  have k358 : ¬ I.member (P 33) 946 := fun hin =>
    k344 ((NativeBinary.line_membership_iff I D C E (P 33) 41 734 946 801 1637 A.i_33_41 or_801 (by decide)).mpr hin)
  have k359 : ¬ I.member (P 33) 1509 := fun hin =>
    k303 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1509 1844 736 1095 A.i_33_49 A.sign_736 (by decide)).mp hin)
  have k360 : ¬ I.member (P 33) 47 := fun hin =>
    k328 ((NativeBinary.line_membership_iff I D C E (P 33) 49 47 74 5 32 A.i_33_49 A.sign_5 (by decide)).mp hin)
  have k361 : ¬ I.member (P 33) 5 := fun hin =>
    k320 ((NativeBinary.line_membership_iff I D C E (P 33) 49 5 750 47 765 A.i_33_49 A.sign_47 (by decide)).mp hin)
  have k362 : ¬ I.member (P 33) 212 := fun hin =>
    k340 ((NativeBinary.line_membership_iff I D C E (P 33) 49 212 237 83 108 A.i_33_49 A.sign_83 (by decide)).mp hin)
  have k363 : ¬ I.member (P 33) 1589 := fun hin =>
    k343 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1589 1751 893 1055 A.i_33_49 A.sign_893 (by decide)).mp hin)
  have k364 : ¬ I.member (P 33) 1533 := fun hin =>
    k308 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1062 1533 1133 349 A.i_33_49 A.sign_1133 (by decide)).mpr hin)
  have k365 : ¬ I.member (P 33) 1749 := fun hin =>
    k317 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1508 1749 731 972 A.i_33_49 A.sign_731 (by decide)).mpr hin)
  have k366 : ¬ I.member (P 33) 385 := fun hin =>
    k326 ((NativeBinary.line_membership_iff I D C E (P 33) 49 75 385 29 392 A.i_33_49 A.sign_29 (by decide)).mpr hin)
  have k367 : ¬ I.member (P 33) 1063 := fun hin =>
    k333 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1063 1842 1131 650 A.i_33_49 A.sign_1131 (by decide)).mp hin)
  have k368 : ¬ I.member (P 33) 1587 := fun hin =>
    k325 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1064 1587 1132 483 A.i_33_49 A.sign_1132 (by decide)).mpr hin)
  have k369 : ¬ I.member (P 33) 1632 := fun hin =>
    k343 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1632 1751 736 1095 A.i_33_172 A.sign_736 (by decide)).mp hin)
  have k370 : ¬ I.member (P 33) 1033 := fun hin =>
    k365 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1033 1749 1131 650 A.i_33_172 A.sign_1131 (by decide)).mp hin)
  have k371 : ¬ I.member (P 33) 2105 := fun hin =>
    k365 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1749 2105 749 1102 A.i_33_284 A.sign_749 (by decide)).mpr hin)
  have k372 : ¬ I.member (P 33) 1743 := fun hin =>
    k343 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1743 1751 737 742 A.i_33_284 A.sign_737 (by decide)).mp hin)
  have k373 : ¬ I.member (P 33) 1176 := fun hin =>
    k342 ((NativeBinary.line_membership_iff I D C E (P 33) 652 1089 1176 1421 1936 A.i_33_652 A.sign_1421 (by decide)).mpr hin)
  have k374 : ¬ I.member (P 33) 679 := fun hin =>
    k330 ((NativeBinary.line_membership_iff I D C E (P 33) 652 654 679 5 32 A.i_33_652 A.sign_5 (by decide)).mpr hin)
  have k375 : ¬ I.member (P 33) 802 := fun hin =>
    k357 ((NativeBinary.line_membership_iff I D C E (P 33) 652 802 1500 1131 650 A.i_33_652 A.sign_1131 (by decide)).mp hin)
  have k376 : ¬ I.member (P 33) 1105 := fun hin =>
    k331 ((NativeBinary.line_membership_iff I D C E (P 33) 652 1096 1105 1416 1842 A.i_33_652 A.sign_1416 (by decide)).mpr hin)
  have k377 : ¬ I.member (P 33) 1340 := fun hin =>
    k332 ((NativeBinary.line_membership_iff I D C E (P 33) 652 1090 1340 1419 2098 A.i_33_652 A.sign_1419 (by decide)).mpr hin)
  have k378 : ¬ I.member (P 33) 1183 := fun hin =>
    k376 ((NativeBinary.line_membership_iff I D C E (P 33) 659 1105 1183 1421 1936 A.i_33_659 A.sign_1421 (by decide)).mpr hin)
  have k379 : ¬ I.member (P 33) 692 := fun hin =>
    k360 ((NativeBinary.line_membership_iff I D C E (P 33) 659 47 692 360 393 A.i_33_659 A.sign_360 (by decide)).mpr hin)
  have k380 : ¬ I.member (P 33) 2124 := fun hin =>
    k317 ((NativeBinary.line_membership_iff I D C E (P 33) 659 1508 2124 1455 1102 A.i_33_659 A.sign_1455 (by decide)).mpr hin)
  have k381 : ¬ I.member (P 33) 603 := fun hin =>
    k362 ((NativeBinary.line_membership_iff I D C E (P 33) 659 212 603 282 472 A.i_33_659 A.sign_282 (by decide)).mpr hin)
  have k382 : ¬ I.member (P 33) 2156 := fun hin =>
    k366 ((NativeBinary.line_membership_iff I D C E (P 33) 659 385 2156 364 2108 A.i_33_659 A.sign_364 (by decide)).mpr hin)
  have k383 : ¬ I.member (P 33) 1490 := fun hin =>
    k339 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1489 1490 1 0 k298 A.sign_1 (by decide)).mpr hin)
  have k384 : ¬ I.member (P 33) 2127 := fun hin =>
    k324 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 2127 2151 360 393 k298 A.sign_360 (by decide)).mp hin)
  have k385 : ¬ I.member (P 33) 2153 := fun hin =>
    k380 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 2124 2153 363 392 k298 A.sign_363 (by decide)).mpr hin)
  have k386 : ¬ I.member (P 33) 1588 := fun hin =>
    k367 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1063 1588 1427 1925 k298 A.sign_1427 (by decide)).mpr hin)
  have k387 : ¬ I.member (P 33) 1706 := fun hin =>
    k338 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1470 1706 45 281 k298 A.sign_45 (by decide)).mpr hin)
  have k388 : ¬ I.member (P 33) 1843 := fun hin =>
    k363 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1589 1843 101 453 k298 A.sign_101 (by decide)).mpr hin)
  have k389 : ¬ I.member (P 33) 1534 := fun hin =>
    k325 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1064 1534 1426 1788 k298 A.sign_1426 (by decide)).mpr hin)
  have k390 : ¬ I.member (P 33) 1507 := fun hin =>
    k368 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1507 1587 28 108 k297 A.sign_28 (by decide)).mp hin)
  have k391 : ¬ I.member (P 33) 1777 := fun hin =>
    k356 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1777 1789 245 607 k297 A.sign_245 (by decide)).mp hin)
  have k392 : ¬ I.member (P 33) 2146 := fun hin =>
    k385 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 2146 2153 361 377 k297 A.sign_361 (by decide)).mp hin)
  have k393 : ¬ I.member (P 33) 1750 := fun hin =>
    k383 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1490 1750 45 281 k297 A.sign_45 (by decide)).mpr hin)
  have k394 : ¬ I.member (P 578) 127 := fun hin =>
    k348 ((NativeBinary.line_membership_iff I D C E (P 578) 786 127 1220 932 2049 A.i_578_786 A.sign_932 (by decide)).mp hin)
  have k395 : ¬ I.member (P 591) 735 := fun hin =>
    k351 ((NativeBinary.line_membership_iff I D C E (P 591) 0 8 735 4 734 A.i_591_0 A.sign_4 (by decide)).mpr hin)
  have k396 : ¬ I.member (P 591) 305 := fun hin =>
    k351 ((NativeBinary.line_membership_iff I D C E (P 591) 791 8 305 783 999 A.i_591_791 A.sign_783 (by decide)).mpr hin)
  have k397 : ¬ I.member (P 591) 1657 := fun hin =>
    k395 ((NativeBinary.line_membership_iff I D C E (P 591) 2145 735 1657 1419 2098 A.i_591_2145 A.sign_1419 (by decide)).mpr hin)
  have k398 : ¬ I.member (P 33) 27 := fun hin =>
    k361 ((NativeBinary.line_membership_iff I D C E (P 33) 0 5 27 5 32 A.i_33_0 A.sign_5 (by decide)).mpr hin)
  have k399 : ¬ I.member (P 33) 748 := fun hin =>
    k360 ((NativeBinary.line_membership_iff I D C E (P 33) 0 47 748 47 765 A.i_33_0 A.sign_47 (by decide)).mpr hin)
  have k400 : ¬ I.member (P 33) 1443 := fun hin =>
    k392 ((NativeBinary.line_membership_iff I D C E (P 33) 0 1443 2146 1443 349 A.i_33_0 A.sign_1443 (by decide)).mp hin)
  have k401 : ¬ I.member (P 33) 281 := fun hin =>
    k360 ((NativeBinary.line_membership_iff I D C E (P 33) 41 47 281 15 255 A.i_33_41 A.sign_15 (by decide)).mpr hin)
  have k402 : ¬ I.member (P 33) 1524 := fun hin =>
    k390 ((NativeBinary.line_membership_iff I D C E (P 33) 41 1507 1524 748 765 A.i_33_41 A.sign_748 (by decide)).mpr hin)
  have k403 : ¬ I.member (P 33) 202 := fun hin =>
    k362 ((NativeBinary.line_membership_iff I D C E (P 33) 41 202 212 82 92 A.i_33_41 A.sign_82 (by decide)).mp hin)
  have k404 : ¬ I.member (P 33) 774 := fun hin =>
    k398 ((NativeBinary.line_membership_iff I D C E (P 33) 49 27 774 17 742 A.i_33_49 A.sign_17 (by decide)).mpr hin)
  have k405 : ¬ I.member (P 33) 1640 := fun hin =>
    k393 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1640 1750 749 1102 A.i_33_172 A.sign_749 (by decide)).mp hin)
  have k406 : ¬ I.member (P 33) 1767 := fun hin =>
    k393 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1750 1767 748 765 A.i_33_284 A.sign_748 (by decide)).mpr hin)
  have k407 : ¬ I.member (P 33) 2032 := fun hin =>
    k401 ((NativeBinary.line_membership_iff I D C E (P 33) 284 281 2032 3 1856 A.i_33_284 A.sign_3 (by decide)).mpr hin)
  have k408 : ¬ I.member (P 33) 621 := fun hin =>
    k392 ((NativeBinary.line_membership_iff I D C E (P 33) 652 621 2146 112 1637 A.i_33_652 root (by decide)).mp hin)
  have k409 : ¬ I.member (P 33) 791 := fun hin =>
    k390 ((NativeBinary.line_membership_iff I D C E (P 33) 659 791 1507 1131 650 A.i_33_659 A.sign_1131 (by decide)).mp hin)
  have k410 : ¬ I.member (P 33) 637 := fun hin =>
    k385 ((NativeBinary.line_membership_iff I D C E (P 33) 659 637 2153 112 1637 A.i_33_659 root (by decide)).mp hin)
  have k411 : ¬ I.member (P 33) 1487 := fun hin =>
    k398 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 27 1487 735 734 k298 A.sign_735 (by decide)).mpr hin)
  have k412 : ¬ I.member (P 33) 800 := fun hin =>
    k405 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 800 1640 808 1621 k298 A.sign_808 (by decide)).mp hin)
  have k413 : ¬ I.member (P 578) 503 := fun hin =>
    k394 ((NativeBinary.line_membership_iff I D C E (P 578) 16 127 503 120 607 A.i_578_16 A.sign_120 (by decide)).mpr hin)
  have k414 : ¬ I.member (P 578) 121 := fun hin =>
    k394 ((NativeBinary.line_membership_iff I D C E (P 578) 361 121 127 249 255 A.i_578_361 A.sign_249 (by decide)).mp hin)
  have k415 : ¬ I.member (P 33) 1133 := fun hin =>
    k411 ((NativeBinary.line_membership_iff I D C E (P 33) 0 1133 1487 1133 349 A.i_33_0 A.sign_1133 (by decide)).mp hin)
  have k416 : ¬ I.member (P 33) 1003 := fun hin =>
    k410 ((NativeBinary.line_membership_iff I D C E (P 33) 284 637 1003 356 1102 A.i_33_284 A.sign_356 (by decide)).mpr hin)
  have k417 : ¬ I.member (P 33) 841 := fun hin =>
    k416 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 841 1003 893 1055 k298 A.sign_893 (by decide)).mp hin)
  have k418 : ¬ I.member (P 578) 1617 := fun hin =>
    k414 ((NativeBinary.line_membership_iff I D C E (P 578) 0 121 1617 121 1621 A.i_578_0 A.sign_121 (by decide)).mpr hin)
  exact {
    i_20_0 := A.i_20_0
    i_20_4 := A.i_20_4
    o_20_10 := A.o_20_10
    i_20_68 := A.i_20_68
    o_20_339 := A.o_20_339
    i_20_730 := A.i_20_730
    i_20_784 := A.i_20_784
    i_20_786 := A.i_20_786
    i_20_1833 := A.i_20_1833
    i_33_0 := A.i_33_0
    o_33_1 := A.o_33_1
    o_33_2 := A.o_33_2
    o_33_3 := A.o_33_3
    o_33_7 := A.o_33_7
    o_33_11 := A.o_33_11
    o_33_15 := A.o_33_15
    o_33_23 := A.o_33_23
    o_33_28 := A.o_33_28
    o_33_29 := A.o_33_29
    o_33_30 := A.o_33_30
    o_33_34 := A.o_33_34
    o_33_35 := A.o_33_35
    o_33_39 := A.o_33_39
    o_33_40 := A.o_33_40
    i_33_41 := A.i_33_41
    o_33_42 := A.o_33_42
    o_33_43 := A.o_33_43
    o_33_44 := A.o_33_44
    o_33_45 := A.o_33_45
    o_33_48 := A.o_33_48
    i_33_49 := A.i_33_49
    o_33_50 := A.o_33_50
    o_33_51 := A.o_33_51
    o_33_57 := A.o_33_57
    o_33_64 := A.o_33_64
    o_33_66 := A.o_33_66
    o_33_67 := A.o_33_67
    o_33_68 := A.o_33_68
    o_33_76 := A.o_33_76
    o_33_78 := A.o_33_78
    o_33_79 := A.o_33_79
    o_33_80 := A.o_33_80
    o_33_83 := A.o_33_83
    o_33_84 := A.o_33_84
    o_33_89 := A.o_33_89
    o_33_95 := A.o_33_95
    o_33_101 := A.o_33_101
    o_33_118 := A.o_33_118
    o_33_119 := A.o_33_119
    o_33_120 := A.o_33_120
    o_33_121 := A.o_33_121
    o_33_122 := A.o_33_122
    o_33_142 := A.o_33_142
    o_33_143 := A.o_33_143
    o_33_150 := A.o_33_150
    o_33_165 := A.o_33_165
    o_33_166 := A.o_33_166
    o_33_167 := A.o_33_167
    o_33_171 := A.o_33_171
    i_33_172 := A.i_33_172
    o_33_173 := A.o_33_173
    o_33_179 := A.o_33_179
    o_33_182 := A.o_33_182
    o_33_189 := A.o_33_189
    o_33_190 := A.o_33_190
    o_33_191 := A.o_33_191
    o_33_198 := A.o_33_198
    o_33_204 := A.o_33_204
    o_33_205 := A.o_33_205
    o_33_206 := A.o_33_206
    o_33_211 := A.o_33_211
    o_33_226 := A.o_33_226
    o_33_228 := A.o_33_228
    o_33_230 := A.o_33_230
    o_33_243 := A.o_33_243
    o_33_249 := A.o_33_249
    o_33_252 := A.o_33_252
    o_33_256 := A.o_33_256
    o_33_263 := A.o_33_263
    o_33_269 := A.o_33_269
    o_33_273 := A.o_33_273
    o_33_275 := A.o_33_275
    o_33_282 := A.o_33_282
    o_33_283 := A.o_33_283
    i_33_284 := A.i_33_284
    o_33_289 := A.o_33_289
    o_33_291 := A.o_33_291
    o_33_292 := A.o_33_292
    o_33_305 := A.o_33_305
    o_33_308 := A.o_33_308
    o_33_323 := A.o_33_323
    o_33_336 := A.o_33_336
    o_33_343 := A.o_33_343
    o_33_354 := A.o_33_354
    o_33_355 := A.o_33_355
    o_33_359 := A.o_33_359
    o_33_363 := A.o_33_363
    o_33_379 := A.o_33_379
    o_33_381 := A.o_33_381
    o_33_383 := A.o_33_383
    o_33_384 := A.o_33_384
    o_33_395 := A.o_33_395
    o_33_399 := A.o_33_399
    o_33_400 := A.o_33_400
    o_33_402 := A.o_33_402
    o_33_403 := A.o_33_403
    o_33_404 := A.o_33_404
    o_33_405 := A.o_33_405
    o_33_406 := A.o_33_406
    o_33_407 := A.o_33_407
    o_33_410 := A.o_33_410
    o_33_414 := A.o_33_414
    o_33_430 := A.o_33_430
    o_33_444 := A.o_33_444
    o_33_453 := A.o_33_453
    o_33_454 := A.o_33_454
    o_33_472 := A.o_33_472
    o_33_486 := A.o_33_486
    o_33_487 := A.o_33_487
    o_33_488 := A.o_33_488
    o_33_489 := A.o_33_489
    o_33_491 := A.o_33_491
    o_33_495 := A.o_33_495
    o_33_496 := A.o_33_496
    o_33_497 := A.o_33_497
    o_33_507 := A.o_33_507
    o_33_513 := A.o_33_513
    o_33_514 := A.o_33_514
    o_33_516 := A.o_33_516
    o_33_527 := A.o_33_527
    o_33_529 := A.o_33_529
    o_33_530 := A.o_33_530
    o_33_535 := A.o_33_535
    o_33_536 := A.o_33_536
    o_33_543 := A.o_33_543
    o_33_544 := A.o_33_544
    o_33_565 := A.o_33_565
    o_33_568 := A.o_33_568
    o_33_581 := A.o_33_581
    o_33_585 := A.o_33_585
    o_33_599 := A.o_33_599
    o_33_608 := A.o_33_608
    o_33_629 := A.o_33_629
    o_33_636 := A.o_33_636
    o_33_644 := A.o_33_644
    o_33_648 := A.o_33_648
    o_33_649 := A.o_33_649
    o_33_650 := A.o_33_650
    o_33_651 := A.o_33_651
    i_33_652 := A.i_33_652
    o_33_653 := A.o_33_653
    o_33_655 := A.o_33_655
    o_33_657 := A.o_33_657
    o_33_658 := A.o_33_658
    i_33_659 := A.i_33_659
    o_33_660 := A.o_33_660
    o_33_661 := A.o_33_661
    o_33_662 := A.o_33_662
    o_33_666 := A.o_33_666
    o_33_667 := A.o_33_667
    o_33_668 := A.o_33_668
    o_33_672 := A.o_33_672
    o_33_674 := A.o_33_674
    o_33_675 := A.o_33_675
    o_33_676 := A.o_33_676
    o_33_677 := A.o_33_677
    o_33_678 := A.o_33_678
    o_33_680 := A.o_33_680
    o_33_684 := A.o_33_684
    o_33_685 := A.o_33_685
    o_33_686 := A.o_33_686
    o_33_706 := A.o_33_706
    o_33_708 := A.o_33_708
    o_33_710 := A.o_33_710
    o_33_716 := A.o_33_716
    o_33_720 := A.o_33_720
    o_33_722 := A.o_33_722
    o_33_726 := A.o_33_726
    o_33_740 := A.o_33_740
    o_33_765 := A.o_33_765
    o_33_768 := A.o_33_768
    o_33_770 := A.o_33_770
    o_33_775 := A.o_33_775
    o_33_776 := A.o_33_776
    o_33_785 := A.o_33_785
    o_33_808 := A.o_33_808
    o_33_809 := A.o_33_809
    o_33_891 := A.o_33_891
    o_33_892 := A.o_33_892
    o_33_893 := A.o_33_893
    o_33_930 := A.o_33_930
    o_33_939 := A.o_33_939
    o_33_940 := A.o_33_940
    o_33_952 := A.o_33_952
    o_33_963 := A.o_33_963
    o_33_964 := A.o_33_964
    o_33_969 := A.o_33_969
    o_33_1009 := A.o_33_1009
    o_33_1081 := A.o_33_1081
    o_33_1084 := A.o_33_1084
    o_33_1106 := A.o_33_1106
    o_33_1122 := A.o_33_1122
    o_33_1135 := A.o_33_1135
    o_33_1184 := A.o_33_1184
    o_33_1215 := A.o_33_1215
    o_33_1216 := A.o_33_1216
    o_33_1255 := A.o_33_1255
    o_33_1270 := A.o_33_1270
    o_33_1339 := A.o_33_1339
    o_33_1344 := A.o_33_1344
    o_33_1347 := A.o_33_1347
    o_33_1377 := A.o_33_1377
    o_33_1378 := A.o_33_1378
    o_33_1379 := A.o_33_1379
    o_33_1380 := A.o_33_1380
    o_33_1386 := A.o_33_1386
    o_33_1387 := A.o_33_1387
    o_33_1388 := A.o_33_1388
    o_33_1399 := A.o_33_1399
    o_33_1405 := A.o_33_1405
    o_33_1416 := A.o_33_1416
    o_33_1425 := A.o_33_1425
    o_33_1434 := A.o_33_1434
    o_33_1441 := A.o_33_1441
    o_33_1451 := A.o_33_1451
    o_33_1459 := A.o_33_1459
    o_33_1483 := A.o_33_1483
    o_33_1485 := A.o_33_1485
    o_33_1506 := A.o_33_1506
    o_33_1510 := A.o_33_1510
    o_33_1518 := A.o_33_1518
    o_33_1519 := A.o_33_1519
    o_33_1520 := A.o_33_1520
    o_33_1530 := A.o_33_1530
    o_33_1531 := A.o_33_1531
    o_33_1532 := A.o_33_1532
    o_33_1536 := A.o_33_1536
    o_33_1537 := A.o_33_1537
    o_33_1538 := A.o_33_1538
    o_33_1540 := A.o_33_1540
    o_33_1549 := A.o_33_1549
    o_33_1617 := A.o_33_1617
    o_33_1619 := A.o_33_1619
    o_33_1680 := A.o_33_1680
    o_33_1701 := A.o_33_1701
    o_33_1702 := A.o_33_1702
    o_33_1703 := A.o_33_1703
    o_33_1779 := A.o_33_1779
    o_33_1780 := A.o_33_1780
    o_33_1781 := A.o_33_1781
    o_33_1782 := A.o_33_1782
    o_33_1783 := A.o_33_1783
    o_33_1784 := A.o_33_1784
    o_33_1788 := A.o_33_1788
    o_33_1801 := A.o_33_1801
    o_33_1805 := A.o_33_1805
    o_33_1847 := A.o_33_1847
    o_33_1862 := A.o_33_1862
    o_33_1903 := A.o_33_1903
    o_33_1946 := A.o_33_1946
    o_33_2017 := A.o_33_2017
    o_33_2043 := A.o_33_2043
    o_33_2045 := A.o_33_2045
    o_33_2066 := A.o_33_2066
    o_33_2096 := A.o_33_2096
    o_33_2114 := A.o_33_2114
    o_33_2119 := A.o_33_2119
    o_33_2145 := A.o_33_2145
    o_33_2147 := A.o_33_2147
    o_33_2179 := A.o_33_2179
    i_206_0 := A.i_206_0
    i_206_9 := A.i_206_9
    i_206_100 := A.i_206_100
    o_206_121 := A.o_206_121
    i_206_2095 := A.i_206_2095
    i_578_0 := A.i_578_0
    i_578_16 := A.i_578_16
    i_578_361 := A.i_578_361
    i_578_786 := A.i_578_786
    i_578_886 := A.i_578_886
    o_578_1467 := A.o_578_1467
    o_578_2021 := A.o_578_2021
    i_578_2152 := A.i_578_2152
    i_591_0 := A.i_591_0
    i_591_245 := A.i_591_245
    i_591_365 := A.i_591_365
    i_591_791 := A.i_591_791
    o_591_801 := A.o_591_801
    i_591_809 := A.i_591_809
    o_591_810 := A.o_591_810
    o_591_940 := A.o_591_940
    o_591_1240 := A.o_591_1240
    o_591_1452 := A.o_591_1452
    i_591_2145 := A.i_591_2145
    o_20_924 := k294
    o_20_311 := k295
    o_33_1563 := k296
    i_33_1535 := k297
    i_33_1488 := k298
    o_33_1666 := k299
    o_33_2128 := k300
    o_33_1850 := k301
    o_33_787 := k302
    o_33_1844 := k303
    o_33_1079 := k304
    o_33_1569 := k305
    o_33_799 := k306
    o_33_717 := k307
    o_33_1062 := k308
    o_33_1496 := k309
    o_33_763 := k310
    o_33_842 := k311
    o_33_1704 := k312
    o_33_2001 := k313
    o_33_493 := k314
    o_33_1059 := k315
    o_33_1481 := k316
    o_33_1508 := k317
    o_33_1476 := k318
    o_33_1471 := k319
    o_33_750 := k320
    o_33_2171 := k321
    o_33_1511 := k322
    o_33_1807 := k323
    o_33_2151 := k324
    o_33_1064 := k325
    o_33_75 := k326
    o_33_805 := k327
    o_33_74 := k328
    o_33_1776 := k329
    o_33_654 := k330
    o_33_1096 := k331
    o_33_1090 := k332
    o_33_1842 := k333
    o_33_735 := k334
    o_33_1965 := k335
    o_33_1527 := k336
    o_33_168 := k337
    o_33_1470 := k338
    o_33_1489 := k339
    o_33_237 := k340
    o_33_38 := k341
    o_33_1089 := k342
    o_33_1751 := k343
    o_33_734 := k344
    o_33_843 := k345
    o_206_1615 := k346
    o_578_1579 := k347
    o_578_1220 := k348
    o_591_944 := k349
    o_591_117 := k350
    o_591_8 := k351
    o_591_2036 := k352
    o_591_2014 := k353
    o_20_76 := k354
    o_33_8 := k355
    o_33_1789 := k356
    o_33_1500 := k357
    o_33_946 := k358
    o_33_1509 := k359
    o_33_47 := k360
    o_33_5 := k361
    o_33_212 := k362
    o_33_1589 := k363
    o_33_1533 := k364
    o_33_1749 := k365
    o_33_385 := k366
    o_33_1063 := k367
    o_33_1587 := k368
    o_33_1632 := k369
    o_33_1033 := k370
    o_33_2105 := k371
    o_33_1743 := k372
    o_33_1176 := k373
    o_33_679 := k374
    o_33_802 := k375
    o_33_1105 := k376
    o_33_1340 := k377
    o_33_1183 := k378
    o_33_692 := k379
    o_33_2124 := k380
    o_33_603 := k381
    o_33_2156 := k382
    o_33_1490 := k383
    o_33_2127 := k384
    o_33_2153 := k385
    o_33_1588 := k386
    o_33_1706 := k387
    o_33_1843 := k388
    o_33_1534 := k389
    o_33_1507 := k390
    o_33_1777 := k391
    o_33_2146 := k392
    o_33_1750 := k393
    o_578_127 := k394
    o_591_735 := k395
    o_591_305 := k396
    o_591_1657 := k397
    o_33_27 := k398
    o_33_748 := k399
    o_33_1443 := k400
    o_33_281 := k401
    o_33_1524 := k402
    o_33_202 := k403
    o_33_774 := k404
    o_33_1640 := k405
    o_33_1767 := k406
    o_33_2032 := k407
    o_33_621 := k408
    o_33_791 := k409
    o_33_637 := k410
    o_33_1487 := k411
    o_33_800 := k412
    o_578_503 := k413
    o_578_121 := k414
    o_33_1133 := k415
    o_33_1003 := k416
    o_33_841 := k417
    o_578_1617 := k418
  }

private structure Obstruction {Plane : Type} (I : Incidence (Fin 2187) Plane) (P : Nat → Plane) where
  plane : Nat
  x : Fin 2187
  y : Fin 2187
  z : Fin 2187
  axis : Fin 2187
  zeroThird : Fin 2187
  total : Nat
  x_inside : I.member (P plane) x
  y_inside : I.member (P plane) y
  z_outside : ¬ I.member (P plane) z
  coordinates : x ≠ y ∧ thirdLabel total x.val y.val = z.val ∧
    (0 : Fin 2187) ≠ axis ∧ pairAxis 0 axis.val = axis.val ∧
    thirdLabel total 0 axis.val = zeroThird.val ∧ tripleSum 0 axis.val zeroThird.val = total ∧
    (pairAxis x.val y.val = axis.val ∨ pairAxis x.val y.val = pairAxis axis.val zeroThird.val ∨
     pairAxis x.val y.val = pairAxis zeroThird.val 0)

private theorem outside_excludes {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (w : Obstruction I P) : D w.axis.val ≠ w.total := by
  intro chosen
  obtain ⟨ne, nextPoint, nonzero, canon, third, total, sides⟩ := w.coordinates
  have related := orbit_sides I D C E w.axis w.zeroThird w.axis.val w.total
    (pairAxis w.axis.val w.zeroThird.val) (pairAxis w.zeroThird.val 0) chosen
    ⟨nonzero, canon, third, total, rfl, rfl⟩
  have physical : D (pairAxis w.x.val w.y.val) = w.total := by
    rcases sides with equal | equal | equal
    · rw [equal]; exact chosen
    · rw [equal]; exact related.1
    · rw [equal]; exact related.2
  obtain ⟨point, line, value⟩ := C.through w.x w.y ne
  change point.val = thirdLabel (D (pairAxis w.x.val w.y.val)) w.x.val w.y.val at value
  rw [physical, nextPoint] at value
  have identical : point = w.z := Fin.ext value
  exact w.z_outside (identical ▸ I.lineClosed (P w.plane) w.x w.y point ne w.x_inside w.y_inside line)

private def chunk0 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 0, 1520, 12, 772, 775, K.i_33_1535, K.i_33_0, K.o_33_1520, by decide⟩,
    ⟨33, 1488, 0, 1500, 12, 789, 792, K.i_33_1488, K.i_33_0, K.o_33_1500, by decide⟩,
    ⟨33, 1488, 172, 1500, 12, 961, 964, K.i_33_1488, K.i_33_172, K.o_33_1500, by decide⟩,
    ⟨33, 1535, 284, 1520, 12, 1044, 1029, K.i_33_1535, K.i_33_284, K.o_33_1520, by decide⟩,
    ⟨33, 1535, 652, 1520, 12, 1415, 1427, K.i_33_1535, K.i_33_652, K.o_33_1520, by decide⟩,
    ⟨33, 1488, 659, 1500, 12, 1448, 1451, K.i_33_1488, K.i_33_659, K.o_33_1500, by decide⟩,
    ⟨33, 1535, 652, 667, 12, 1840, 1852, K.i_33_1535, K.i_33_652, K.o_33_667, by decide⟩,
    ⟨33, 1488, 172, 168, 13, 1572, 1576, K.i_33_1488, K.i_33_172, K.o_33_168, by decide⟩,
    ⟨33, 1488, 659, 655, 13, 1817, 1818, K.i_33_1488, K.i_33_659, K.o_33_655, by decide⟩,
    ⟨33, 659, 0, 654, 14, 327, 341, K.i_33_659, K.i_33_0, K.o_33_654, by decide⟩,
    ⟨33, 1488, 659, 654, 14, 1815, 1820, K.i_33_1488, K.i_33_659, K.o_33_654, by decide⟩,
    ⟨33, 652, 172, 202, 30, 507, 537, K.i_33_652, K.i_33_172, K.o_33_202, by decide⟩,
    ⟨33, 1488, 41, 1518, 30, 740, 770, K.i_33_1488, K.i_33_41, K.o_33_1518, by decide⟩,
    ⟨33, 1488, 284, 1518, 30, 983, 1013, K.i_33_1488, K.i_33_284, K.o_33_1518, by decide⟩,
    ⟨591, 809, 245, 305, 30, 1233, 1263, K.i_591_809, K.i_591_245, K.o_591_305, by decide⟩,
    ⟨33, 1488, 172, 202, 30, 1589, 1619, K.i_33_1488, K.i_33_172, K.o_33_202, by decide⟩,
    ⟨33, 1488, 284, 1519, 31, 983, 1011, K.i_33_1488, K.i_33_284, K.o_33_1519, by decide⟩,
    ⟨33, 1488, 652, 1519, 31, 1432, 1382, K.i_33_1488, K.i_33_652, K.o_33_1519, by decide⟩,
    ⟨33, 1488, 284, 1459, 32, 1012, 1041, K.i_33_1488, K.i_33_284, K.o_33_1459, by decide⟩,
    ⟨20, 784, 4, 76, 36, 744, 780, K.i_20_784, K.i_20_4, K.o_20_76, by decide⟩,
    ⟨33, 1488, 659, 1524, 36, 1448, 1403, K.i_33_1488, K.i_33_659, K.o_33_1524, by decide⟩,
    ⟨33, 659, 0, 74, 37, 693, 703, K.i_33_659, K.i_33_0, K.o_33_74, by decide⟩,
    ⟨33, 652, 0, 74, 37, 689, 723, K.i_33_652, K.i_33_0, K.o_33_74, by decide⟩,
    ⟨33, 1488, 0, 1481, 37, 745, 782, K.i_33_1488, K.i_33_0, K.o_33_1481, by decide⟩,
    ⟨33, 1488, 172, 1481, 37, 917, 924, K.i_33_1488, K.i_33_172, K.o_33_1481, by decide⟩,
    ⟨33, 1488, 284, 1481, 37, 1017, 1027, K.i_33_1488, K.i_33_284, K.o_33_1481, by decide⟩,
    ⟨33, 1488, 0, 74, 37, 1525, 1481, K.i_33_1488, K.i_33_0, K.o_33_74, by decide⟩,
    ⟨591, 809, 245, 735, 37, 1740, 1777, K.i_591_809, K.i_591_245, K.o_591_735, by decide⟩,
    ⟨33, 659, 0, 38, 38, 659, 694, K.i_33_659, K.i_33_0, K.o_33_38, by decide⟩,
    ⟨33, 1488, 172, 1527, 39, 961, 910, K.i_33_1488, K.i_33_172, K.o_33_1527, by decide⟩,
    ⟨33, 1488, 172, 1476, 39, 910, 922, K.i_33_1488, K.i_33_172, K.o_33_1476, by decide⟩,
    ⟨33, 1535, 659, 1496, 39, 1431, 1389, K.i_33_1535, K.i_33_659, K.o_33_1496, by decide⟩,
    ⟨33, 1488, 659, 1476, 39, 1397, 1409, K.i_33_1488, K.i_33_659, K.o_33_1476, by decide⟩,
    ⟨33, 1535, 0, 39, 39, 1535, 1466, K.i_33_1535, K.i_33_0, K.o_33_39, by decide⟩,
    ⟨33, 1488, 0, 78, 39, 1527, 1476, K.i_33_1488, K.i_33_0, K.o_33_78, by decide⟩,
    ⟨33, 1488, 41, 80, 39, 1477, 1489, K.i_33_1488, K.i_33_41, K.o_33_80, by decide⟩,
    ⟨33, 1535, 0, 78, 39, 1466, 1496, K.i_33_1535, K.i_33_0, K.o_33_78, by decide⟩,
    ⟨33, 1488, 172, 211, 39, 1589, 1601, K.i_33_1488, K.i_33_172, K.o_33_211, by decide⟩,
    ⟨33, 1535, 284, 323, 39, 1980, 2019, K.i_33_1535, K.i_33_284, K.o_33_323, by decide⟩,
    ⟨33, 652, 172, 692, 40, 258, 289, K.i_33_652, K.i_33_172, K.o_33_692, by decide⟩]

private def labels0 : List (Nat × Nat) := [
  (12, 775), (12, 792), (12, 964), (12, 1029), (12, 1427), (12, 1451),
  (12, 1852), (13, 1576), (13, 1818), (14, 341), (14, 1820), (30, 537),
  (30, 770), (30, 1013), (30, 1263), (30, 1619), (31, 1011), (31, 1382),
  (32, 1041), (36, 780), (36, 1403), (37, 703), (37, 723), (37, 782),
  (37, 924), (37, 1027), (37, 1481), (37, 1777), (38, 694), (39, 910),
  (39, 922), (39, 1389), (39, 1409), (39, 1466), (39, 1476), (39, 1489),
  (39, 1496), (39, 1601), (39, 2019), (40, 289)]

private def chunk1 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 49, 692, 40, 369, 382, K.i_33_652, K.i_33_49, K.o_33_692, by decide⟩,
    ⟨33, 1535, 0, 40, 40, 1535, 1464, K.i_33_1535, K.i_33_0, K.o_33_40, by decide⟩,
    ⟨33, 1488, 0, 80, 40, 1528, 1478, K.i_33_1488, K.i_33_0, K.o_33_80, by decide⟩,
    ⟨33, 1488, 41, 78, 40, 1477, 1490, K.i_33_1488, K.i_33_41, K.o_33_78, by decide⟩,
    ⟨33, 1488, 41, 1, 40, 1490, 1527, K.i_33_1488, K.i_33_41, K.o_33_1, by decide⟩,
    ⟨33, 1488, 172, 212, 40, 1589, 1599, K.i_33_1488, K.i_33_172, K.o_33_212, by decide⟩,
    ⟨33, 1488, 652, 720, 40, 1848, 1807, K.i_33_1488, K.i_33_652, K.o_33_720, by decide⟩,
    ⟨33, 1488, 652, 692, 40, 1811, 1848, K.i_33_1488, K.i_33_652, K.o_33_692, by decide⟩,
    ⟨33, 41, 0, 168, 41, 168, 200, K.i_33_41, K.i_33_0, K.o_33_168, by decide⟩,
    ⟨33, 41, 0, 493, 41, 493, 522, K.i_33_41, K.i_33_0, K.o_33_493, by decide⟩,
    ⟨33, 41, 0, 637, 41, 637, 585, K.i_33_41, K.i_33_0, K.o_33_637, by decide⟩,
    ⟨33, 41, 0, 603, 41, 603, 644, K.i_33_41, K.i_33_0, K.o_33_603, by decide⟩,
    ⟨33, 41, 0, 787, 41, 787, 744, K.i_33_41, K.i_33_0, K.o_33_787, by decide⟩,
    ⟨33, 41, 0, 763, 41, 763, 792, K.i_33_41, K.i_33_0, K.o_33_763, by decide⟩,
    ⟨33, 41, 0, 843, 41, 843, 875, K.i_33_41, K.i_33_0, K.o_33_843, by decide⟩,
    ⟨33, 41, 0, 841, 41, 841, 879, K.i_33_41, K.i_33_0, K.o_33_841, by decide⟩,
    ⟨33, 41, 0, 842, 41, 842, 880, K.i_33_41, K.i_33_0, K.o_33_842, by decide⟩,
    ⟨33, 41, 0, 1079, 41, 1079, 1081, K.i_33_41, K.i_33_0, K.o_33_1079, by decide⟩,
    ⟨33, 41, 0, 1059, 41, 1059, 1091, K.i_33_41, K.i_33_0, K.o_33_1059, by decide⟩,
    ⟨33, 41, 0, 1062, 41, 1062, 1103, K.i_33_41, K.i_33_0, K.o_33_1062, by decide⟩,
    ⟨33, 41, 0, 1105, 41, 1105, 1107, K.i_33_41, K.i_33_0, K.o_33_1105, by decide⟩,
    ⟨33, 41, 0, 1090, 41, 1090, 1128, K.i_33_41, K.i_33_0, K.o_33_1090, by decide⟩,
    ⟨33, 41, 0, 1176, 41, 1176, 1208, K.i_33_41, K.i_33_0, K.o_33_1176, by decide⟩,
    ⟨33, 41, 0, 1533, 41, 1533, 1466, K.i_33_41, K.i_33_0, K.o_33_1533, by decide⟩,
    ⟨33, 41, 0, 1527, 41, 1527, 1478, K.i_33_41, K.i_33_0, K.o_33_1527, by decide⟩,
    ⟨33, 41, 0, 1476, 41, 1476, 1490, K.i_33_41, K.i_33_0, K.o_33_1476, by decide⟩,
    ⟨33, 41, 0, 1481, 41, 1481, 1492, K.i_33_41, K.i_33_0, K.o_33_1481, by decide⟩,
    ⟨33, 41, 0, 1470, 41, 1470, 1511, K.i_33_41, K.i_33_0, K.o_33_1470, by decide⟩,
    ⟨33, 41, 0, 1489, 41, 1489, 1527, K.i_33_41, K.i_33_0, K.o_33_1489, by decide⟩,
    ⟨33, 41, 0, 1588, 41, 1588, 1599, K.i_33_41, K.i_33_0, K.o_33_1588, by decide⟩,
    ⟨33, 41, 0, 1569, 41, 1569, 1610, K.i_33_41, K.i_33_0, K.o_33_1569, by decide⟩,
    ⟨33, 41, 0, 1640, 41, 1640, 1651, K.i_33_41, K.i_33_0, K.o_33_1640, by decide⟩,
    ⟨33, 41, 0, 1632, 41, 1632, 1673, K.i_33_41, K.i_33_0, K.o_33_1632, by decide⟩,
    ⟨33, 41, 0, 1666, 41, 1666, 1677, K.i_33_41, K.i_33_0, K.o_33_1666, by decide⟩,
    ⟨33, 41, 0, 1776, 41, 1776, 1709, K.i_33_41, K.i_33_0, K.o_33_1776, by decide⟩,
    ⟨33, 41, 0, 1751, 41, 1751, 1762, K.i_33_41, K.i_33_0, K.o_33_1751, by decide⟩,
    ⟨33, 1535, 652, 722, 41, 1785, 1826, K.i_33_1535, K.i_33_652, K.o_33_722, by decide⟩,
    ⟨33, 1535, 284, 243, 41, 2021, 1951, K.i_33_1535, K.i_33_284, K.o_33_243, by decide⟩,
    ⟨33, 41, 0, 2001, 41, 2001, 1961, K.i_33_41, K.i_33_0, K.o_33_2001, by decide⟩,
    ⟨33, 41, 0, 1965, 41, 1965, 1979, K.i_33_41, K.i_33_0, K.o_33_1965, by decide⟩]

private def labels1 : List (Nat × Nat) := [
  (40, 382), (40, 1464), (40, 1478), (40, 1490), (40, 1527), (40, 1599),
  (40, 1807), (40, 1848), (41, 200), (41, 522), (41, 585), (41, 644),
  (41, 744), (41, 792), (41, 875), (41, 879), (41, 880), (41, 1081),
  (41, 1091), (41, 1103), (41, 1107), (41, 1128), (41, 1208), (41, 1466),
  (41, 1478), (41, 1490), (41, 1492), (41, 1511), (41, 1527), (41, 1599),
  (41, 1610), (41, 1651), (41, 1673), (41, 1677), (41, 1709), (41, 1762),
  (41, 1826), (41, 1951), (41, 1961), (41, 1979)]

private def chunk2 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 284, 243, 41, 1974, 2015, K.i_33_1488, K.i_33_284, K.o_33_243, by decide⟩,
    ⟨33, 41, 0, 2032, 41, 2032, 2061, K.i_33_41, K.i_33_0, K.o_33_2032, by decide⟩,
    ⟨33, 41, 0, 2171, 41, 2171, 2128, K.i_33_41, K.i_33_0, K.o_33_2171, by decide⟩,
    ⟨33, 41, 0, 2153, 41, 2153, 2164, K.i_33_41, K.i_33_0, K.o_33_2153, by decide⟩,
    ⟨33, 1488, 41, 74, 42, 1477, 1492, K.i_33_1488, K.i_33_41, K.o_33_74, by decide⟩,
    ⟨33, 1488, 41, 8, 42, 1492, 1525, K.i_33_1488, K.i_33_41, K.o_33_8, by decide⟩,
    ⟨33, 1535, 0, 43, 43, 1535, 1458, K.i_33_1535, K.i_33_0, K.o_33_43, by decide⟩,
    ⟨33, 1488, 41, 7, 43, 1493, 1524, K.i_33_1488, K.i_33_41, K.o_33_7, by decide⟩,
    ⟨33, 1488, 659, 706, 43, 1838, 1797, K.i_33_1488, K.i_33_659, K.o_33_706, by decide⟩,
    ⟨33, 1535, 659, 706, 43, 1801, 1817, K.i_33_1535, K.i_33_659, K.o_33_706, by decide⟩,
    ⟨33, 1535, 0, 1500, 44, 804, 731, K.i_33_1535, K.i_33_0, K.o_33_1500, by decide⟩,
    ⟨33, 1488, 0, 1483, 44, 743, 775, K.i_33_1488, K.i_33_0, K.o_33_1483, by decide⟩,
    ⟨20, 786, 0, 76, 44, 740, 781, K.i_20_786, K.i_20_0, K.o_20_76, by decide⟩,
    ⟨33, 1488, 41, 1483, 44, 781, 786, K.i_33_1488, K.i_33_41, K.o_33_1483, by decide⟩,
    ⟨33, 1488, 284, 1483, 44, 1024, 1029, K.i_33_1488, K.i_33_284, K.o_33_1483, by decide⟩,
    ⟨33, 1535, 659, 1500, 44, 1436, 1387, K.i_33_1535, K.i_33_659, K.o_33_1500, by decide⟩,
    ⟨33, 1488, 659, 1483, 44, 1399, 1404, K.i_33_1488, K.i_33_659, K.o_33_1483, by decide⟩,
    ⟨33, 1488, 652, 1483, 44, 1392, 1427, K.i_33_1488, K.i_33_652, K.o_33_1483, by decide⟩,
    ⟨33, 1488, 0, 76, 44, 1523, 1483, K.i_33_1488, K.i_33_0, K.o_33_76, by decide⟩,
    ⟨33, 1488, 0, 44, 44, 1488, 1523, K.i_33_1488, K.i_33_0, K.o_33_44, by decide⟩,
    ⟨33, 1488, 652, 684, 44, 1811, 1852, K.i_33_1488, K.i_33_652, K.o_33_684, by decide⟩,
    ⟨33, 1535, 284, 249, 44, 2024, 1948, K.i_33_1535, K.i_33_284, K.o_33_249, by decide⟩,
    ⟨33, 1488, 284, 249, 44, 1977, 2012, K.i_33_1488, K.i_33_284, K.o_33_249, by decide⟩,
    ⟨33, 1488, 284, 1536, 48, 983, 1004, K.i_33_1488, K.i_33_284, K.o_33_1536, by decide⟩,
    ⟨33, 1535, 284, 1487, 48, 984, 1005, K.i_33_1535, K.i_33_284, K.o_33_1487, by decide⟩,
    ⟨33, 1535, 652, 1487, 48, 1436, 1403, K.i_33_1535, K.i_33_652, K.o_33_1487, by decide⟩,
    ⟨33, 1535, 284, 263, 48, 2001, 1968, K.i_33_1535, K.i_33_284, K.o_33_263, by decide⟩,
    ⟨33, 1488, 284, 305, 48, 1963, 1984, K.i_33_1488, K.i_33_284, K.o_33_305, by decide⟩,
    ⟨33, 49, 0, 168, 49, 168, 208, K.i_33_49, K.i_33_0, K.o_33_168, by decide⟩,
    ⟨33, 49, 0, 493, 49, 493, 533, K.i_33_49, K.i_33_0, K.o_33_493, by decide⟩,
    ⟨33, 49, 0, 621, 49, 621, 589, K.i_33_49, K.i_33_0, K.o_33_621, by decide⟩,
    ⟨33, 49, 0, 603, 49, 603, 625, K.i_33_49, K.i_33_0, K.o_33_603, by decide⟩,
    ⟨33, 49, 0, 800, 49, 800, 729, K.i_33_49, K.i_33_0, K.o_33_800, by decide⟩,
    ⟨33, 49, 0, 802, 49, 802, 743, K.i_33_49, K.i_33_0, K.o_33_802, by decide⟩,
    ⟨33, 49, 0, 842, 49, 842, 888, K.i_33_49, K.i_33_0, K.o_33_842, by decide⟩,
    ⟨33, 49, 0, 946, 49, 946, 914, K.i_33_49, K.i_33_0, K.o_33_946, by decide⟩,
    ⟨33, 49, 0, 1033, 49, 1033, 992, K.i_33_49, K.i_33_0, K.o_33_1033, by decide⟩,
    ⟨33, 1488, 284, 1537, 49, 983, 1002, K.i_33_1488, K.i_33_284, K.o_33_1537, by decide⟩,
    ⟨33, 49, 0, 1003, 49, 1003, 1052, K.i_33_49, K.i_33_0, K.o_33_1003, by decide⟩,
    ⟨33, 49, 0, 1096, 49, 1096, 1109, K.i_33_49, K.i_33_0, K.o_33_1096, by decide⟩]

private def labels2 : List (Nat × Nat) := [
  (41, 2015), (41, 2061), (41, 2128), (41, 2164), (42, 1492), (42, 1525),
  (43, 1458), (43, 1524), (43, 1797), (43, 1817), (44, 731), (44, 775),
  (44, 781), (44, 786), (44, 1029), (44, 1387), (44, 1404), (44, 1427),
  (44, 1483), (44, 1523), (44, 1852), (44, 1948), (44, 2012), (48, 1004),
  (48, 1005), (48, 1403), (48, 1968), (48, 1984), (49, 208), (49, 533),
  (49, 589), (49, 625), (49, 729), (49, 743), (49, 888), (49, 914),
  (49, 992), (49, 1002), (49, 1052), (49, 1109)]

private def chunk3 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 49, 0, 1089, 49, 1089, 1111, K.i_33_49, K.i_33_0, K.o_33_1089, by decide⟩,
    ⟨33, 49, 0, 1105, 49, 1105, 1118, K.i_33_49, K.i_33_0, K.o_33_1105, by decide⟩,
    ⟨33, 49, 0, 1176, 49, 1176, 1189, K.i_33_49, K.i_33_0, K.o_33_1176, by decide⟩,
    ⟨33, 49, 0, 1340, 49, 1340, 1350, K.i_33_49, K.i_33_0, K.o_33_1340, by decide⟩,
    ⟨33, 49, 0, 1527, 49, 1527, 1459, K.i_33_49, K.i_33_0, K.o_33_1527, by decide⟩,
    ⟨33, 49, 0, 1470, 49, 1470, 1492, K.i_33_49, K.i_33_0, K.o_33_1470, by decide⟩,
    ⟨33, 49, 0, 1481, 49, 1481, 1500, K.i_33_49, K.i_33_0, K.o_33_1481, by decide⟩,
    ⟨33, 49, 0, 1563, 49, 1563, 1576, K.i_33_49, K.i_33_0, K.o_33_1563, by decide⟩,
    ⟨33, 49, 0, 1569, 49, 1569, 1618, K.i_33_49, K.i_33_0, K.o_33_1569, by decide⟩,
    ⟨33, 49, 0, 1632, 49, 1632, 1654, K.i_33_49, K.i_33_0, K.o_33_1632, by decide⟩,
    ⟨33, 49, 0, 1640, 49, 1640, 1659, K.i_33_49, K.i_33_0, K.o_33_1640, by decide⟩,
    ⟨33, 49, 0, 1666, 49, 1666, 1688, K.i_33_49, K.i_33_0, K.o_33_1666, by decide⟩,
    ⟨33, 49, 0, 1767, 49, 1767, 1708, K.i_33_49, K.i_33_0, K.o_33_1767, by decide⟩,
    ⟨33, 49, 0, 1777, 49, 1777, 1718, K.i_33_49, K.i_33_0, K.o_33_1777, by decide⟩,
    ⟨33, 49, 0, 1743, 49, 1743, 1756, K.i_33_49, K.i_33_0, K.o_33_1743, by decide⟩,
    ⟨33, 49, 0, 2001, 49, 2001, 1969, K.i_33_49, K.i_33_0, K.o_33_2001, by decide⟩,
    ⟨33, 49, 0, 1965, 49, 1965, 1987, K.i_33_49, K.i_33_0, K.o_33_1965, by decide⟩,
    ⟨33, 49, 0, 2032, 49, 2032, 2072, K.i_33_49, K.i_33_0, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 172, 1538, 50, 961, 891, K.i_33_1488, K.i_33_172, K.o_33_1538, by decide⟩,
    ⟨33, 1488, 284, 1538, 50, 983, 1003, K.i_33_1488, K.i_33_284, K.o_33_1538, by decide⟩,
    ⟨33, 1535, 284, 1485, 50, 986, 1006, K.i_33_1535, K.i_33_284, K.o_33_1485, by decide⟩,
    ⟨33, 1535, 652, 1485, 50, 1435, 1401, K.i_33_1535, K.i_33_652, K.o_33_1485, by decide⟩,
    ⟨33, 1488, 41, 1530, 51, 740, 764, K.i_33_1488, K.i_33_41, K.o_33_1530, by decide⟩,
    ⟨33, 1488, 172, 1530, 51, 961, 895, K.i_33_1488, K.i_33_172, K.o_33_1530, by decide⟩,
    ⟨33, 1488, 284, 1530, 51, 983, 1007, K.i_33_1488, K.i_33_284, K.o_33_1530, by decide⟩,
    ⟨33, 1488, 659, 1530, 51, 1448, 1382, K.i_33_1488, K.i_33_659, K.o_33_1530, by decide⟩,
    ⟨33, 652, 172, 717, 52, 274, 317, K.i_33_652, K.i_33_172, K.o_33_717, by decide⟩,
    ⟨33, 652, 49, 717, 52, 394, 329, K.i_33_652, K.i_33_49, K.o_33_717, by decide⟩,
    ⟨33, 652, 172, 237, 52, 523, 548, K.i_33_652, K.i_33_172, K.o_33_237, by decide⟩,
    ⟨33, 652, 284, 717, 52, 629, 588, K.i_33_652, K.i_33_284, K.o_33_717, by decide⟩,
    ⟨20, 68, 0, 924, 52, 967, 902, K.i_20_68, K.i_20_0, K.o_20_924, by decide⟩,
    ⟨33, 1488, 284, 1531, 52, 983, 1005, K.i_33_1488, K.i_33_284, K.o_33_1531, by decide⟩,
    ⟨33, 652, 49, 8, 53, 656, 697, K.i_33_652, K.i_33_49, K.o_33_8, by decide⟩,
    ⟨33, 1488, 41, 1532, 53, 740, 763, K.i_33_1488, K.i_33_41, K.o_33_1532, by decide⟩,
    ⟨33, 1488, 172, 1532, 53, 961, 894, K.i_33_1488, K.i_33_172, K.o_33_1532, by decide⟩,
    ⟨33, 1488, 284, 1532, 53, 983, 1006, K.i_33_1488, K.i_33_284, K.o_33_1532, by decide⟩,
    ⟨33, 1488, 659, 1532, 53, 1448, 1381, K.i_33_1488, K.i_33_659, K.o_33_1532, by decide⟩,
    ⟨33, 1488, 0, 67, 53, 1532, 1474, K.i_33_1488, K.i_33_0, K.o_33_67, by decide⟩,
    ⟨33, 652, 284, 493, 84, 604, 688, K.i_33_652, K.i_33_284, K.o_33_493, by decide⟩,
    ⟨33, 1535, 284, 1619, 84, 1044, 1128, K.i_33_1535, K.i_33_284, K.o_33_1619, by decide⟩]

private def labels3 : List (Nat × Nat) := [
  (49, 1111), (49, 1118), (49, 1189), (49, 1350), (49, 1459), (49, 1492),
  (49, 1500), (49, 1576), (49, 1618), (49, 1654), (49, 1659), (49, 1688),
  (49, 1708), (49, 1718), (49, 1756), (49, 1969), (49, 1987), (49, 2072),
  (50, 891), (50, 1003), (50, 1006), (50, 1401), (51, 764), (51, 895),
  (51, 1007), (51, 1382), (52, 317), (52, 329), (52, 548), (52, 588),
  (52, 902), (52, 1005), (53, 697), (53, 763), (53, 894), (53, 1006),
  (53, 1381), (53, 1474), (84, 688), (84, 1128)]

private def chunk4 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 659, 1619, 84, 1428, 1260, K.i_33_1535, K.i_33_659, K.o_33_1619, by decide⟩,
    ⟨33, 1488, 0, 84, 84, 1488, 1572, K.i_33_1488, K.i_33_0, K.o_33_84, by decide⟩,
    ⟨33, 1488, 0, 168, 84, 1572, 1647, K.i_33_1488, K.i_33_0, K.o_33_168, by decide⟩,
    ⟨33, 1488, 652, 568, 84, 1895, 1736, K.i_33_1488, K.i_33_652, K.o_33_568, by decide⟩,
    ⟨33, 1488, 652, 493, 84, 1811, 1895, K.i_33_1488, K.i_33_652, K.o_33_493, by decide⟩,
    ⟨33, 1535, 284, 1617, 85, 1044, 1129, K.i_33_1535, K.i_33_284, K.o_33_1617, by decide⟩,
    ⟨33, 1535, 652, 1617, 85, 1415, 1254, K.i_33_1535, K.i_33_652, K.o_33_1617, by decide⟩,
    ⟨33, 1488, 41, 198, 86, 1560, 1646, K.i_33_1488, K.i_33_41, K.o_33_198, by decide⟩,
    ⟨33, 652, 49, 202, 90, 558, 621, K.i_33_652, K.i_33_49, K.o_33_202, by decide⟩,
    ⟨33, 1535, 0, 182, 91, 1596, 1687, K.i_33_1535, K.i_33_0, K.o_33_182, by decide⟩,
    ⟨33, 1488, 659, 568, 91, 1895, 1740, K.i_33_1488, K.i_33_659, K.o_33_568, by decide⟩,
    ⟨33, 1535, 659, 568, 91, 1939, 1760, K.i_33_1535, K.i_33_659, K.o_33_568, by decide⟩,
    ⟨33, 1488, 41, 191, 93, 1543, 1636, K.i_33_1488, K.i_33_41, K.o_33_191, by decide⟩,
    ⟨33, 1488, 41, 190, 94, 1544, 1635, K.i_33_1488, K.i_33_41, K.o_33_190, by decide⟩,
    ⟨33, 1488, 172, 23, 94, 1589, 1653, K.i_33_1488, K.i_33_172, K.o_33_23, by decide⟩,
    ⟨33, 1488, 652, 585, 94, 1902, 1753, K.i_33_1488, K.i_33_652, K.o_33_585, by decide⟩,
    ⟨33, 1535, 652, 585, 94, 1922, 1770, K.i_33_1535, K.i_33_652, K.o_33_585, by decide⟩,
    ⟨33, 1488, 659, 507, 94, 1831, 1898, K.i_33_1488, K.i_33_659, K.o_33_507, by decide⟩,
    ⟨33, 1488, 41, 1666, 95, 832, 897, K.i_33_1488, K.i_33_41, K.o_33_1666, by decide⟩,
    ⟨33, 1488, 0, 1666, 95, 875, 967, K.i_33_1488, K.i_33_0, K.o_33_1666, by decide⟩,
    ⟨33, 1488, 284, 1666, 95, 1075, 1140, K.i_33_1488, K.i_33_284, K.o_33_1666, by decide⟩,
    ⟨33, 1488, 652, 1666, 95, 1281, 1376, K.i_33_1488, K.i_33_652, K.o_33_1666, by decide⟩,
    ⟨33, 1488, 172, 89, 95, 1654, 1494, K.i_33_1488, K.i_33_172, K.o_33_89, by decide⟩,
    ⟨33, 1488, 0, 95, 95, 1488, 1583, K.i_33_1488, K.i_33_0, K.o_33_95, by decide⟩,
    ⟨33, 1535, 0, 95, 95, 1535, 1600, K.i_33_1535, K.i_33_0, K.o_33_95, by decide⟩,
    ⟨33, 1488, 41, 189, 95, 1542, 1637, K.i_33_1488, K.i_33_41, K.o_33_189, by decide⟩,
    ⟨33, 1488, 652, 496, 96, 1811, 1907, K.i_33_1488, K.i_33_652, K.o_33_496, by decide⟩,
    ⟨33, 1535, 652, 496, 96, 1855, 1924, K.i_33_1535, K.i_33_652, K.o_33_496, by decide⟩,
    ⟨33, 1488, 172, 84, 97, 1647, 1501, K.i_33_1488, K.i_33_172, K.o_33_84, by decide⟩,
    ⟨33, 1488, 652, 497, 97, 1811, 1905, K.i_33_1488, K.i_33_652, K.o_33_497, by decide⟩,
    ⟨33, 1488, 652, 495, 98, 1811, 1906, K.i_33_1488, K.i_33_652, K.o_33_495, by decide⟩,
    ⟨33, 1535, 652, 495, 98, 1855, 1923, K.i_33_1535, K.i_33_652, K.o_33_495, by decide⟩,
    ⟨33, 1488, 659, 491, 102, 1831, 1906, K.i_33_1488, K.i_33_659, K.o_33_491, by decide⟩,
    ⟨33, 1535, 659, 491, 102, 1848, 1923, K.i_33_1535, K.i_33_659, K.o_33_491, by decide⟩,
    ⟨33, 1488, 284, 359, 102, 1963, 2038, K.i_33_1488, K.i_33_284, K.o_33_359, by decide⟩,
    ⟨33, 1535, 284, 359, 102, 1980, 2055, K.i_33_1535, K.i_33_284, K.o_33_359, by decide⟩,
    ⟨33, 1488, 659, 489, 103, 1831, 1907, K.i_33_1488, K.i_33_659, K.o_33_489, by decide⟩,
    ⟨33, 1488, 172, 7, 105, 1589, 1658, K.i_33_1488, K.i_33_172, K.o_33_7, by decide⟩,
    ⟨33, 659, 0, 493, 107, 343, 420, K.i_33_659, K.i_33_0, K.o_33_493, by decide⟩,
    ⟨33, 1535, 0, 1680, 107, 840, 938, K.i_33_1535, K.i_33_0, K.o_33_1680, by decide⟩]

private def labels4 : List (Nat × Nat) := [
  (84, 1260), (84, 1572), (84, 1647), (84, 1736), (84, 1895), (85, 1129),
  (85, 1254), (86, 1646), (90, 621), (91, 1687), (91, 1740), (91, 1760),
  (93, 1636), (94, 1635), (94, 1653), (94, 1753), (94, 1770), (94, 1898),
  (95, 897), (95, 967), (95, 1140), (95, 1376), (95, 1494), (95, 1583),
  (95, 1600), (95, 1637), (96, 1907), (96, 1924), (97, 1501), (97, 1905),
  (98, 1906), (98, 1923), (102, 1906), (102, 1923), (102, 2038), (102, 2055),
  (103, 1907), (105, 1658), (107, 420), (107, 938)]

private def chunk5 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 659, 493, 107, 1831, 1899, K.i_33_1488, K.i_33_659, K.o_33_493, by decide⟩,
    ⟨33, 652, 172, 38, 109, 507, 616, K.i_33_652, K.i_33_172, K.o_33_38, by decide⟩,
    ⟨33, 1488, 41, 173, 111, 1588, 1699, K.i_33_1488, K.i_33_41, K.o_33_173, by decide⟩,
    ⟨33, 1535, 659, 527, 111, 1848, 1878, K.i_33_1535, K.i_33_659, K.o_33_527, by decide⟩,
    ⟨33, 1488, 659, 527, 111, 1831, 1942, K.i_33_1488, K.i_33_659, K.o_33_527, by decide⟩,
    ⟨33, 1488, 172, 39, 113, 1589, 1699, K.i_33_1488, K.i_33_172, K.o_33_39, by decide⟩,
    ⟨33, 1488, 41, 171, 113, 1587, 1700, K.i_33_1488, K.i_33_41, K.o_33_171, by decide⟩,
    ⟨33, 1535, 659, 636, 113, 1880, 1738, K.i_33_1535, K.i_33_659, K.o_33_636, by decide⟩,
    ⟨33, 1535, 284, 414, 113, 2093, 2122, K.i_33_1535, K.i_33_284, K.o_33_414, by decide⟩,
    ⟨33, 1488, 284, 414, 113, 2073, 2186, K.i_33_1488, K.i_33_284, K.o_33_414, by decide⟩,
    ⟨578, 886, 16, 121, 114, 879, 903, K.i_578_886, K.i_578_16, K.o_578_121, by decide⟩,
    ⟨20, 1833, 786, 924, 114, 1152, 1023, K.i_20_1833, K.i_20_786, K.o_20_924, by decide⟩,
    ⟨33, 1488, 41, 179, 114, 1591, 1696, K.i_33_1488, K.i_33_41, K.o_33_179, by decide⟩,
    ⟨33, 1535, 659, 530, 114, 1848, 1872, K.i_33_1535, K.i_33_659, K.o_33_530, by decide⟩,
    ⟨33, 1535, 652, 514, 114, 1855, 1888, K.i_33_1535, K.i_33_652, K.o_33_514, by decide⟩,
    ⟨33, 1488, 172, 44, 115, 1589, 1692, K.i_33_1488, K.i_33_172, K.o_33_44, by decide⟩,
    ⟨33, 1488, 172, 42, 116, 1589, 1693, K.i_33_1488, K.i_33_172, K.o_33_42, by decide⟩,
    ⟨33, 1488, 652, 629, 116, 1924, 1704, K.i_33_1488, K.i_33_652, K.o_33_629, by decide⟩,
    ⟨33, 1535, 652, 629, 116, 1887, 1751, K.i_33_1535, K.i_33_652, K.o_33_629, by decide⟩,
    ⟨33, 1535, 659, 529, 116, 1848, 1874, K.i_33_1535, K.i_33_659, K.o_33_529, by decide⟩,
    ⟨33, 1535, 652, 513, 116, 1855, 1887, K.i_33_1535, K.i_33_652, K.o_33_513, by decide⟩,
    ⟨33, 1488, 652, 513, 116, 1811, 1924, K.i_33_1488, K.i_33_652, K.o_33_513, by decide⟩,
    ⟨33, 1488, 659, 529, 116, 1831, 1935, K.i_33_1488, K.i_33_659, K.o_33_529, by decide⟩,
    ⟨591, 2145, 791, 944, 117, 1240, 1330, K.i_591_2145, K.i_591_791, K.o_591_944, by decide⟩,
    ⟨33, 1488, 41, 167, 117, 1567, 1684, K.i_33_1488, K.i_33_41, K.o_33_167, by decide⟩,
    ⟨591, 791, 245, 944, 117, 1848, 1884, K.i_591_791, K.i_591_245, K.o_591_944, by decide⟩,
    ⟨33, 1535, 284, 410, 117, 2097, 2106, K.i_33_1535, K.i_33_284, K.o_33_410, by decide⟩,
    ⟨33, 1488, 284, 410, 117, 2053, 2170, K.i_33_1488, K.i_33_284, K.o_33_410, by decide⟩,
    ⟨33, 1488, 0, 118, 118, 1488, 1606, K.i_33_1488, K.i_33_0, K.o_33_118, by decide⟩,
    ⟨33, 1488, 172, 47, 118, 1589, 1677, K.i_33_1488, K.i_33_172, K.o_33_47, by decide⟩,
    ⟨33, 1488, 41, 166, 118, 1568, 1683, K.i_33_1488, K.i_33_41, K.o_33_166, by decide⟩,
    ⟨33, 1488, 652, 527, 118, 1811, 1926, K.i_33_1488, K.i_33_652, K.o_33_527, by decide⟩,
    ⟨33, 1488, 284, 399, 118, 1963, 2054, K.i_33_1488, K.i_33_284, K.o_33_399, by decide⟩,
    ⟨33, 1488, 0, 119, 119, 1488, 1607, K.i_33_1488, K.i_33_0, K.o_33_119, by decide⟩,
    ⟨33, 1488, 172, 45, 119, 1589, 1678, K.i_33_1488, K.i_33_172, K.o_33_45, by decide⟩,
    ⟨33, 1488, 41, 165, 119, 1566, 1685, K.i_33_1488, K.i_33_41, K.o_33_165, by decide⟩,
    ⟨33, 1488, 659, 621, 119, 1920, 1715, K.i_33_1488, K.i_33_659, K.o_33_621, by decide⟩,
    ⟨33, 1488, 652, 644, 119, 1927, 1719, K.i_33_1488, K.i_33_652, K.o_33_644, by decide⟩,
    ⟨33, 1535, 659, 621, 119, 1886, 1732, K.i_33_1535, K.i_33_659, K.o_33_621, by decide⟩,
    ⟨33, 1535, 652, 644, 119, 1863, 1739, K.i_33_1535, K.i_33_652, K.o_33_644, by decide⟩]

private def labels5 : List (Nat × Nat) := [
  (107, 1899), (109, 616), (111, 1699), (111, 1878), (111, 1942), (113, 1699),
  (113, 1700), (113, 1738), (113, 2122), (113, 2186), (114, 903), (114, 1023),
  (114, 1696), (114, 1872), (114, 1888), (115, 1692), (116, 1693), (116, 1704),
  (116, 1751), (116, 1874), (116, 1887), (116, 1924), (116, 1935), (117, 1330),
  (117, 1684), (117, 1884), (117, 2106), (117, 2170), (118, 1606), (118, 1677),
  (118, 1683), (118, 1926), (118, 2054), (119, 1607), (119, 1678), (119, 1685),
  (119, 1715), (119, 1719), (119, 1732), (119, 1739)]

private def chunk6 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 284, 400, 119, 1963, 2052, K.i_33_1488, K.i_33_284, K.o_33_400, by decide⟩,
    ⟨33, 659, 0, 237, 123, 539, 626, K.i_33_659, K.i_33_0, K.o_33_237, by decide⟩,
    ⟨33, 1488, 0, 237, 123, 1602, 1644, K.i_33_1488, K.i_33_0, K.o_33_237, by decide⟩,
    ⟨33, 1535, 284, 1540, 125, 1044, 1061, K.i_33_1535, K.i_33_284, K.o_33_1540, by decide⟩,
    ⟨33, 1535, 659, 1540, 125, 1428, 1274, K.i_33_1535, K.i_33_659, K.o_33_1540, by decide⟩,
    ⟨33, 1488, 172, 51, 125, 1589, 1675, K.i_33_1488, K.i_33_172, K.o_33_51, by decide⟩,
    ⟨33, 1488, 41, 168, 125, 1572, 1688, K.i_33_1488, K.i_33_41, K.o_33_168, by decide⟩,
    ⟨33, 1488, 0, 1632, 126, 834, 933, K.i_33_1488, K.i_33_0, K.o_33_1632, by decide⟩,
    ⟨33, 1488, 41, 1632, 126, 839, 965, K.i_33_1488, K.i_33_41, K.o_33_1632, by decide⟩,
    ⟨33, 1488, 284, 1632, 126, 1082, 1208, K.i_33_1488, K.i_33_284, K.o_33_1632, by decide⟩,
    ⟨33, 1535, 652, 535, 126, 1855, 1873, K.i_33_1535, K.i_33_652, K.o_33_535, by decide⟩,
    ⟨33, 1488, 652, 535, 126, 1811, 1937, K.i_33_1488, K.i_33_652, K.o_33_535, by decide⟩,
    ⟨578, 886, 0, 127, 127, 886, 905, K.i_578_886, K.i_578_0, K.o_578_127, by decide⟩,
    ⟨33, 1535, 659, 513, 127, 1848, 1867, K.i_33_1535, K.i_33_659, K.o_33_513, by decide⟩,
    ⟨33, 1535, 652, 536, 127, 1855, 1874, K.i_33_1535, K.i_33_652, K.o_33_536, by decide⟩,
    ⟨33, 1488, 659, 513, 127, 1831, 1931, K.i_33_1488, K.i_33_659, K.o_33_513, by decide⟩,
    ⟨33, 1488, 652, 536, 127, 1811, 1935, K.i_33_1488, K.i_33_652, K.o_33_536, by decide⟩,
    ⟨578, 2152, 0, 127, 127, 2152, 2009, K.i_578_2152, K.i_578_0, K.o_578_127, by decide⟩,
    ⟨33, 1488, 284, 381, 127, 1963, 2063, K.i_33_1488, K.i_33_284, K.o_33_381, by decide⟩,
    ⟨33, 1535, 0, 226, 128, 1552, 1650, K.i_33_1535, K.i_33_0, K.o_33_226, by decide⟩,
    ⟨33, 1535, 659, 514, 128, 1848, 1868, K.i_33_1535, K.i_33_659, K.o_33_514, by decide⟩,
    ⟨33, 1488, 659, 514, 128, 1831, 1929, K.i_33_1488, K.i_33_659, K.o_33_514, by decide⟩,
    ⟨33, 1488, 284, 1617, 129, 983, 1085, K.i_33_1488, K.i_33_284, K.o_33_1617, by decide⟩,
    ⟨33, 1488, 652, 1617, 129, 1432, 1237, K.i_33_1488, K.i_33_652, K.o_33_1617, by decide⟩,
    ⟨33, 1488, 41, 143, 129, 1477, 1579, K.i_33_1488, K.i_33_41, K.o_33_143, by decide⟩,
    ⟨33, 1488, 41, 182, 129, 1579, 1681, K.i_33_1488, K.i_33_41, K.o_33_182, by decide⟩,
    ⟨33, 1535, 659, 516, 130, 1848, 1870, K.i_33_1535, K.i_33_659, K.o_33_516, by decide⟩,
    ⟨33, 1488, 284, 384, 130, 1963, 2066, K.i_33_1488, K.i_33_284, K.o_33_384, by decide⟩,
    ⟨33, 1535, 284, 384, 130, 1980, 2083, K.i_33_1535, K.i_33_284, K.o_33_384, by decide⟩,
    ⟨33, 652, 284, 385, 131, 479, 256, K.i_33_652, K.i_33_284, K.o_33_385, by decide⟩,
    ⟨33, 1488, 41, 1619, 131, 740, 841, K.i_33_1488, K.i_33_41, K.o_33_1619, by decide⟩,
    ⟨33, 1488, 284, 1619, 131, 983, 1084, K.i_33_1488, K.i_33_284, K.o_33_1619, by decide⟩,
    ⟨33, 1488, 652, 1619, 131, 1432, 1236, K.i_33_1488, K.i_33_652, K.o_33_1619, by decide⟩,
    ⟨33, 1488, 41, 142, 131, 1477, 1578, K.i_33_1488, K.i_33_41, K.o_33_142, by decide⟩,
    ⟨33, 1488, 284, 385, 131, 1963, 2064, K.i_33_1488, K.i_33_284, K.o_33_385, by decide⟩,
    ⟨33, 652, 49, 637, 132, 474, 246, K.i_33_652, K.i_33_49, K.o_33_637, by decide⟩,
    ⟨33, 652, 0, 637, 132, 455, 308, K.i_33_652, K.i_33_0, K.o_33_637, by decide⟩,
    ⟨33, 1535, 0, 228, 132, 1550, 1655, K.i_33_1535, K.i_33_0, K.o_33_228, by decide⟩,
    ⟨33, 1488, 172, 34, 132, 1589, 1685, K.i_33_1488, K.i_33_172, K.o_33_34, by decide⟩,
    ⟨33, 1488, 659, 644, 132, 1927, 1708, K.i_33_1488, K.i_33_659, K.o_33_644, by decide⟩]

private def labels6 : List (Nat × Nat) := [
  (119, 2052), (123, 626), (123, 1644), (125, 1061), (125, 1274), (125, 1675),
  (125, 1688), (126, 933), (126, 965), (126, 1208), (126, 1873), (126, 1937),
  (127, 905), (127, 1867), (127, 1874), (127, 1931), (127, 1935), (127, 2009),
  (127, 2063), (128, 1650), (128, 1868), (128, 1929), (129, 1085), (129, 1237),
  (129, 1579), (129, 1681), (130, 1870), (130, 2066), (130, 2083), (131, 256),
  (131, 841), (131, 1084), (131, 1236), (131, 1578), (131, 2064), (132, 246),
  (132, 308), (132, 1655), (132, 1685), (132, 1708)]

private def chunk7 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 652, 637, 132, 1943, 1715, K.i_33_1488, K.i_33_652, K.o_33_637, by decide⟩,
    ⟨33, 1535, 652, 637, 132, 1879, 1732, K.i_33_1535, K.i_33_652, K.o_33_637, by decide⟩,
    ⟨33, 652, 49, 168, 133, 493, 617, K.i_33_652, K.i_33_49, K.o_33_168, by decide⟩,
    ⟨33, 1488, 0, 230, 133, 1612, 1637, K.i_33_1488, K.i_33_0, K.o_33_230, by decide⟩,
    ⟨33, 1535, 0, 230, 133, 1548, 1654, K.i_33_1535, K.i_33_0, K.o_33_230, by decide⟩,
    ⟨33, 1488, 172, 35, 133, 1589, 1683, K.i_33_1488, K.i_33_172, K.o_33_35, by decide⟩,
    ⟨33, 1488, 652, 636, 133, 1941, 1714, K.i_33_1488, K.i_33_652, K.o_33_636, by decide⟩,
    ⟨33, 1535, 652, 636, 133, 1880, 1731, K.i_33_1535, K.i_33_652, K.o_33_636, by decide⟩,
    ⟨33, 1535, 284, 430, 133, 2086, 2129, K.i_33_1535, K.i_33_284, K.o_33_430, by decide⟩,
    ⟨33, 1488, 284, 430, 133, 2069, 2163, K.i_33_1488, K.i_33_284, K.o_33_430, by decide⟩,
    ⟨33, 1535, 0, 1549, 134, 772, 867, K.i_33_1535, K.i_33_0, K.o_33_1549, by decide⟩,
    ⟨33, 1535, 652, 1549, 134, 1415, 1276, K.i_33_1535, K.i_33_652, K.o_33_1549, by decide⟩,
    ⟨33, 1535, 659, 1549, 134, 1428, 1283, K.i_33_1535, K.i_33_659, K.o_33_1549, by decide⟩,
    ⟨33, 1535, 284, 379, 134, 1980, 2087, K.i_33_1535, K.i_33_284, K.o_33_379, by decide⟩,
    ⟨33, 1535, 0, 1640, 138, 820, 958, K.i_33_1535, K.i_33_0, K.o_33_1640, by decide⟩,
    ⟨33, 1535, 652, 1640, 138, 1229, 1367, K.i_33_1535, K.i_33_652, K.o_33_1640, by decide⟩,
    ⟨33, 1488, 172, 67, 138, 1589, 1646, K.i_33_1488, K.i_33_172, K.o_33_67, by decide⟩,
    ⟨20, 1833, 730, 924, 139, 1152, 1048, K.i_20_1833, K.i_20_730, K.o_20_924, by decide⟩,
    ⟨20, 730, 68, 924, 139, 1583, 1629, K.i_20_730, K.i_20_68, K.o_20_924, by decide⟩,
    ⟨33, 1488, 172, 68, 139, 1589, 1644, K.i_33_1488, K.i_33_172, K.o_33_68, by decide⟩,
    ⟨33, 1488, 41, 226, 139, 1616, 1671, K.i_33_1488, K.i_33_41, K.o_33_226, by decide⟩,
    ⟨33, 1488, 172, 1680, 141, 769, 820, K.i_33_1488, K.i_33_172, K.o_33_1680, by decide⟩,
    ⟨33, 1488, 0, 1680, 141, 840, 891, K.i_33_1488, K.i_33_0, K.o_33_1680, by decide⟩,
    ⟨33, 1488, 284, 1680, 141, 1124, 1175, K.i_33_1488, K.i_33_284, K.o_33_1680, by decide⟩,
    ⟨33, 1488, 652, 1680, 141, 1249, 1300, K.i_33_1488, K.i_33_652, K.o_33_1680, by decide⟩,
    ⟨33, 1488, 172, 121, 141, 1640, 1538, K.i_33_1488, K.i_33_172, K.o_33_121, by decide⟩,
    ⟨33, 1535, 659, 608, 141, 1899, 1716, K.i_33_1535, K.i_33_659, K.o_33_608, by decide⟩,
    ⟨33, 1488, 172, 1540, 142, 961, 770, K.i_33_1488, K.i_33_172, K.o_33_1540, by decide⟩,
    ⟨33, 1488, 652, 1540, 142, 1432, 1250, K.i_33_1488, K.i_33_652, K.o_33_1540, by decide⟩,
    ⟨33, 1488, 172, 120, 142, 1638, 1537, K.i_33_1488, K.i_33_172, K.o_33_120, by decide⟩,
    ⟨33, 1535, 0, 142, 142, 1535, 1584, K.i_33_1535, K.i_33_0, K.o_33_142, by decide⟩,
    ⟨33, 1488, 172, 122, 143, 1639, 1536, K.i_33_1488, K.i_33_172, K.o_33_122, by decide⟩,
    ⟨33, 1535, 0, 143, 143, 1535, 1585, K.i_33_1535, K.i_33_0, K.o_33_143, by decide⟩,
    ⟨33, 1535, 652, 1569, 145, 1415, 1233, K.i_33_1535, K.i_33_652, K.o_33_1569, by decide⟩,
    ⟨33, 1488, 172, 74, 145, 1589, 1623, K.i_33_1488, K.i_33_172, K.o_33_74, by decide⟩,
    ⟨33, 1535, 652, 1632, 146, 1234, 1350, K.i_33_1535, K.i_33_652, K.o_33_1632, by decide⟩,
    ⟨33, 652, 172, 75, 149, 507, 629, K.i_33_652, K.i_33_172, K.o_33_75, by decide⟩,
    ⟨33, 1488, 172, 75, 149, 1589, 1627, K.i_33_1488, K.i_33_172, K.o_33_75, by decide⟩,
    ⟨33, 1535, 0, 150, 150, 1535, 1568, K.i_33_1535, K.i_33_0, K.o_33_150, by decide⟩,
    ⟨33, 1488, 41, 101, 150, 1477, 1600, K.i_33_1488, K.i_33_41, K.o_33_101, by decide⟩]

private def labels7 : List (Nat × Nat) := [
  (132, 1715), (132, 1732), (133, 617), (133, 1637), (133, 1654), (133, 1683),
  (133, 1714), (133, 1731), (133, 2129), (133, 2163), (134, 867), (134, 1276),
  (134, 1283), (134, 2087), (138, 958), (138, 1367), (138, 1646), (139, 1048),
  (139, 1629), (139, 1644), (139, 1671), (141, 820), (141, 891), (141, 1175),
  (141, 1300), (141, 1538), (141, 1716), (142, 770), (142, 1250), (142, 1537),
  (142, 1584), (143, 1536), (143, 1585), (145, 1233), (145, 1623), (146, 1350),
  (149, 629), (149, 1627), (150, 1568), (150, 1600)]

private def chunk8 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 172, 79, 150, 1589, 1622, K.i_33_1488, K.i_33_172, K.o_33_79, by decide⟩,
    ⟨33, 1535, 659, 599, 150, 1908, 1707, K.i_33_1535, K.i_33_659, K.o_33_599, by decide⟩,
    ⟨33, 652, 0, 212, 151, 551, 618, K.i_33_652, K.i_33_0, K.o_33_212, by decide⟩,
    ⟨33, 1488, 41, 1549, 151, 740, 888, K.i_33_1488, K.i_33_41, K.o_33_1549, by decide⟩,
    ⟨33, 1488, 284, 1549, 151, 983, 1131, K.i_33_1488, K.i_33_284, K.o_33_1549, by decide⟩,
    ⟨33, 1488, 652, 1549, 151, 1432, 1259, K.i_33_1488, K.i_33_652, K.o_33_1549, by decide⟩,
    ⟨33, 1488, 659, 1549, 151, 1448, 1263, K.i_33_1488, K.i_33_659, K.o_33_1549, by decide⟩,
    ⟨33, 1535, 0, 212, 151, 1566, 1636, K.i_33_1535, K.i_33_0, K.o_33_212, by decide⟩,
    ⟨33, 1488, 0, 212, 151, 1549, 1700, K.i_33_1488, K.i_33_0, K.o_33_212, by decide⟩,
    ⟨33, 1535, 0, 211, 152, 1567, 1635, K.i_33_1535, K.i_33_0, K.o_33_211, by decide⟩,
    ⟨33, 1488, 0, 211, 152, 1550, 1699, K.i_33_1488, K.i_33_0, K.o_33_211, by decide⟩,
    ⟨33, 1535, 659, 565, 152, 1848, 1910, K.i_33_1535, K.i_33_659, K.o_33_565, by decide⟩,
    ⟨33, 1488, 0, 198, 153, 1560, 1686, K.i_33_1488, K.i_33_0, K.o_33_198, by decide⟩,
    ⟨33, 1488, 41, 84, 154, 1477, 1604, K.i_33_1488, K.i_33_41, K.o_33_84, by decide⟩,
    ⟨33, 1488, 41, 237, 155, 1602, 1649, K.i_33_1488, K.i_33_41, K.o_33_237, by decide⟩,
    ⟨33, 1488, 652, 608, 155, 1882, 1764, K.i_33_1488, K.i_33_652, K.o_33_608, by decide⟩,
    ⟨33, 1488, 172, 1563, 156, 961, 757, K.i_33_1488, K.i_33_172, K.o_33_1563, by decide⟩,
    ⟨33, 1488, 0, 1563, 156, 789, 855, K.i_33_1488, K.i_33_0, K.o_33_1563, by decide⟩,
    ⟨33, 1488, 284, 1563, 156, 983, 1112, K.i_33_1488, K.i_33_284, K.o_33_1563, by decide⟩,
    ⟨33, 1488, 659, 1563, 156, 1448, 1244, K.i_33_1488, K.i_33_659, K.o_33_1563, by decide⟩,
    ⟨33, 1488, 41, 89, 156, 1477, 1606, K.i_33_1488, K.i_33_41, K.o_33_89, by decide⟩,
    ⟨33, 1535, 0, 204, 156, 1583, 1622, K.i_33_1535, K.i_33_0, K.o_33_204, by decide⟩,
    ⟨33, 1488, 652, 565, 156, 1811, 1886, K.i_33_1488, K.i_33_652, K.o_33_565, by decide⟩,
    ⟨33, 1535, 652, 565, 156, 1855, 1903, K.i_33_1535, K.i_33_652, K.o_33_565, by decide⟩,
    ⟨33, 652, 49, 603, 157, 418, 305, K.i_33_652, K.i_33_49, K.o_33_603, by decide⟩,
    ⟨33, 1488, 0, 206, 157, 1564, 1685, K.i_33_1488, K.i_33_0, K.o_33_206, by decide⟩,
    ⟨33, 1535, 652, 603, 157, 1904, 1707, K.i_33_1535, K.i_33_652, K.o_33_603, by decide⟩,
    ⟨33, 1488, 652, 603, 157, 1884, 1771, K.i_33_1488, K.i_33_652, K.o_33_603, by decide⟩,
    ⟨33, 1488, 659, 543, 157, 1831, 1880, K.i_33_1488, K.i_33_659, K.o_33_543, by decide⟩,
    ⟨33, 1535, 659, 543, 157, 1848, 1897, K.i_33_1535, K.i_33_659, K.o_33_543, by decide⟩,
    ⟨33, 1488, 172, 57, 158, 1589, 1636, K.i_33_1488, K.i_33_172, K.o_33_57, by decide⟩,
    ⟨33, 1488, 659, 544, 158, 1831, 1878, K.i_33_1488, K.i_33_659, K.o_33_544, by decide⟩,
    ⟨33, 1535, 659, 544, 158, 1848, 1898, K.i_33_1535, K.i_33_659, K.o_33_544, by decide⟩,
    ⟨33, 652, 0, 202, 161, 558, 611, K.i_33_652, K.i_33_0, K.o_33_202, by decide⟩,
    ⟨33, 659, 0, 202, 161, 547, 615, K.i_33_659, K.i_33_0, K.o_33_202, by decide⟩,
    ⟨33, 1535, 0, 202, 161, 1576, 1626, K.i_33_1535, K.i_33_0, K.o_33_202, by decide⟩,
    ⟨33, 659, 284, 38, 246, 702, 219, K.i_33_659, K.i_33_284, K.o_33_38, by decide⟩,
    ⟨33, 652, 284, 38, 246, 725, 242, K.i_33_652, K.i_33_284, K.o_33_38, by decide⟩,
    ⟨33, 1535, 659, 1781, 246, 1428, 936, K.i_33_1535, K.i_33_659, K.o_33_1781, by decide⟩,
    ⟨33, 1488, 284, 530, 246, 1963, 1480, K.i_33_1488, K.i_33_284, K.o_33_530, by decide⟩]

private def labels8 : List (Nat × Nat) := [
  (150, 1622), (150, 1707), (151, 618), (151, 888), (151, 1131), (151, 1259),
  (151, 1263), (151, 1636), (151, 1700), (152, 1635), (152, 1699), (152, 1910),
  (153, 1686), (154, 1604), (155, 1649), (155, 1764), (156, 757), (156, 855),
  (156, 1112), (156, 1244), (156, 1606), (156, 1622), (156, 1886), (156, 1903),
  (157, 305), (157, 1685), (157, 1707), (157, 1771), (157, 1880), (157, 1897),
  (158, 1636), (158, 1878), (158, 1898), (161, 611), (161, 615), (161, 1626),
  (246, 219), (246, 242), (246, 936), (246, 1480)]

private def chunk9 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 652, 406, 246, 2057, 1574, K.i_33_1488, K.i_33_652, K.o_33_406, by decide⟩,
    ⟨591, 2145, 245, 8, 246, 2149, 1657, K.i_591_2145, K.i_591_245, K.o_591_8, by decide⟩,
    ⟨33, 1488, 284, 38, 246, 1480, 1726, K.i_33_1488, K.i_33_284, K.o_33_38, by decide⟩,
    ⟨33, 1535, 652, 1779, 247, 1415, 930, K.i_33_1535, K.i_33_652, K.o_33_1779, by decide⟩,
    ⟨33, 1535, 659, 1779, 247, 1428, 937, K.i_33_1535, K.i_33_659, K.o_33_1779, by decide⟩,
    ⟨33, 1535, 659, 2017, 247, 937, 1184, K.i_33_1535, K.i_33_659, K.o_33_2017, by decide⟩,
    ⟨33, 1488, 652, 405, 247, 2055, 1573, K.i_33_1488, K.i_33_652, K.o_33_405, by decide⟩,
    ⟨33, 1535, 652, 405, 247, 2102, 1617, K.i_33_1535, K.i_33_652, K.o_33_405, by decide⟩,
    ⟨33, 1488, 284, 529, 248, 1963, 1479, K.i_33_1488, K.i_33_284, K.o_33_529, by decide⟩,
    ⟨591, 2145, 365, 117, 248, 2028, 1547, K.i_591_2145, K.i_591_365, K.o_591_117, by decide⟩,
    ⟨33, 1488, 652, 407, 248, 2056, 1572, K.i_33_1488, K.i_33_652, K.o_33_407, by decide⟩,
    ⟨33, 1488, 0, 493, 248, 1736, 1972, K.i_33_1488, K.i_33_0, K.o_33_493, by decide⟩,
    ⟨33, 1488, 652, 168, 248, 1811, 2056, K.i_33_1488, K.i_33_652, K.o_33_168, by decide⟩,
    ⟨33, 1535, 284, 536, 252, 1980, 1503, K.i_33_1535, K.i_33_284, K.o_33_536, by decide⟩,
    ⟨33, 1488, 659, 407, 252, 2056, 1579, K.i_33_1488, K.i_33_659, K.o_33_407, by decide⟩,
    ⟨33, 1535, 659, 407, 252, 2100, 1596, K.i_33_1535, K.i_33_659, K.o_33_407, by decide⟩,
    ⟨33, 1488, 0, 252, 252, 1488, 1740, K.i_33_1488, K.i_33_0, K.o_33_252, by decide⟩,
    ⟨33, 1535, 0, 252, 252, 1535, 1760, K.i_33_1535, K.i_33_0, K.o_33_252, by decide⟩,
    ⟨33, 1488, 659, 182, 252, 1831, 2056, K.i_33_1488, K.i_33_659, K.o_33_182, by decide⟩,
    ⟨33, 1488, 172, 649, 252, 1814, 2066, K.i_33_1488, K.i_33_172, K.o_33_649, by decide⟩,
    ⟨33, 1535, 659, 182, 252, 1848, 2100, K.i_33_1535, K.i_33_659, K.o_33_182, by decide⟩,
    ⟨33, 1488, 659, 406, 253, 2057, 1578, K.i_33_1488, K.i_33_659, K.o_33_406, by decide⟩,
    ⟨33, 1535, 659, 406, 253, 2101, 1598, K.i_33_1535, K.i_33_659, K.o_33_406, by decide⟩,
    ⟨33, 1488, 652, 1743, 255, 1432, 958, K.i_33_1488, K.i_33_652, K.o_33_1743, by decide⟩,
    ⟨33, 1488, 659, 1743, 255, 1448, 965, K.i_33_1488, K.i_33_659, K.o_33_1743, by decide⟩,
    ⟨33, 1488, 0, 1743, 255, 789, 1035, K.i_33_1488, K.i_33_0, K.o_33_1743, by decide⟩,
    ⟨33, 1488, 0, 256, 256, 1488, 1744, K.i_33_1488, K.i_33_0, K.o_33_256, by decide⟩,
    ⟨33, 1535, 0, 256, 256, 1535, 1761, K.i_33_1535, K.i_33_0, K.o_33_256, by decide⟩,
    ⟨33, 1488, 41, 514, 256, 1706, 1959, K.i_33_1488, K.i_33_41, K.o_33_514, by decide⟩,
    ⟨33, 1488, 652, 179, 256, 1811, 2064, K.i_33_1488, K.i_33_652, K.o_33_179, by decide⟩,
    ⟨33, 652, 284, 27, 257, 706, 231, K.i_33_652, K.i_33_284, K.o_33_27, by decide⟩,
    ⟨33, 659, 284, 27, 257, 713, 238, K.i_33_659, K.i_33_284, K.o_33_27, by decide⟩,
    ⟨33, 652, 172, 281, 258, 610, 130, K.i_33_652, K.i_33_172, K.o_33_281, by decide⟩,
    ⟨33, 652, 172, 385, 258, 705, 225, K.i_33_652, K.i_33_172, K.o_33_385, by decide⟩,
    ⟨33, 652, 172, 1003, 258, 1323, 852, K.i_33_652, K.i_33_172, K.o_33_1003, by decide⟩,
    ⟨33, 652, 172, 1079, 258, 1399, 892, K.i_33_652, K.i_33_172, K.o_33_1079, by decide⟩,
    ⟨33, 652, 172, 1059, 258, 1382, 902, K.i_33_652, K.i_33_172, K.o_33_1059, by decide⟩,
    ⟨33, 652, 172, 1063, 258, 1392, 912, K.i_33_652, K.i_33_172, K.o_33_1063, by decide⟩,
    ⟨33, 652, 172, 1064, 258, 1393, 913, K.i_33_652, K.i_33_172, K.o_33_1064, by decide⟩,
    ⟨33, 652, 172, 1062, 258, 1394, 914, K.i_33_652, K.i_33_172, K.o_33_1062, by decide⟩]

private def labels9 : List (Nat × Nat) := [
  (246, 1574), (246, 1657), (246, 1726), (247, 930), (247, 937), (247, 1184),
  (247, 1573), (247, 1617), (248, 1479), (248, 1547), (248, 1572), (248, 1972),
  (248, 2056), (252, 1503), (252, 1579), (252, 1596), (252, 1740), (252, 1760),
  (252, 2056), (252, 2066), (252, 2100), (253, 1578), (253, 1598), (255, 958),
  (255, 965), (255, 1035), (256, 1744), (256, 1761), (256, 1959), (256, 2064),
  (257, 231), (257, 238), (258, 130), (258, 225), (258, 852), (258, 892),
  (258, 902), (258, 912), (258, 913), (258, 914)]

private def chunk10 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 172, 1133, 258, 1453, 946, K.i_33_652, K.i_33_172, K.o_33_1133, by decide⟩,
    ⟨206, 2095, 100, 1615, 258, 1011, 1260, K.i_206_2095, K.i_206_100, K.o_206_1615, by decide⟩,
    ⟨33, 652, 172, 735, 258, 1058, 1307, K.i_33_652, K.i_33_172, K.o_33_735, by decide⟩,
    ⟨33, 652, 172, 734, 258, 1054, 1312, K.i_33_652, K.i_33_172, K.o_33_734, by decide⟩,
    ⟨33, 652, 172, 774, 258, 1106, 1328, K.i_33_652, K.i_33_172, K.o_33_774, by decide⟩,
    ⟨33, 652, 172, 763, 258, 1083, 1332, K.i_33_652, K.i_33_172, K.o_33_763, by decide⟩,
    ⟨33, 652, 172, 805, 258, 1125, 1356, K.i_33_652, K.i_33_172, K.o_33_805, by decide⟩,
    ⟨33, 652, 172, 791, 258, 1111, 1360, K.i_33_652, K.i_33_172, K.o_33_791, by decide⟩,
    ⟨33, 652, 172, 787, 258, 1107, 1365, K.i_33_652, K.i_33_172, K.o_33_787, by decide⟩,
    ⟨33, 652, 172, 799, 258, 1119, 1368, K.i_33_652, K.i_33_172, K.o_33_799, by decide⟩,
    ⟨33, 652, 172, 800, 258, 1120, 1369, K.i_33_652, K.i_33_172, K.o_33_800, by decide⟩,
    ⟨206, 2095, 0, 1615, 258, 1184, 1406, K.i_206_2095, K.i_206_0, K.o_206_1615, by decide⟩,
    ⟨33, 652, 172, 1706, 258, 2026, 1555, K.i_33_652, K.i_33_172, K.o_33_1706, by decide⟩,
    ⟨33, 652, 172, 1743, 258, 2066, 1586, K.i_33_652, K.i_33_172, K.o_33_1743, by decide⟩,
    ⟨33, 1488, 652, 430, 258, 2069, 1589, K.i_33_1488, K.i_33_652, K.o_33_430, by decide⟩,
    ⟨33, 652, 172, 1776, 258, 2099, 1601, K.i_33_652, K.i_33_172, K.o_33_1776, by decide⟩,
    ⟨33, 1535, 652, 430, 258, 2086, 1606, K.i_33_1535, K.i_33_652, K.o_33_430, by decide⟩,
    ⟨33, 652, 172, 1789, 258, 2109, 1629, K.i_33_652, K.i_33_172, K.o_33_1789, by decide⟩,
    ⟨33, 652, 172, 1843, 258, 2163, 1683, K.i_33_652, K.i_33_172, K.o_33_1843, by decide⟩,
    ⟨33, 652, 172, 1842, 258, 2165, 1685, K.i_33_652, K.i_33_172, K.o_33_1842, by decide⟩,
    ⟨33, 652, 172, 1850, 258, 2170, 1699, K.i_33_652, K.i_33_172, K.o_33_1850, by decide⟩,
    ⟨33, 652, 172, 2127, 258, 1478, 1709, K.i_33_652, K.i_33_172, K.o_33_2127, by decide⟩,
    ⟨33, 1535, 284, 35, 258, 1509, 1731, K.i_33_1535, K.i_33_284, K.o_33_35, by decide⟩,
    ⟨33, 652, 172, 2153, 258, 1510, 1732, K.i_33_652, K.i_33_172, K.o_33_2153, by decide⟩,
    ⟨33, 652, 172, 2156, 258, 1504, 1735, K.i_33_652, K.i_33_172, K.o_33_2156, by decide⟩,
    ⟨33, 652, 172, 2171, 258, 1528, 1777, K.i_33_652, K.i_33_172, K.o_33_2171, by decide⟩,
    ⟨33, 652, 172, 1965, 258, 1559, 1790, K.i_33_652, K.i_33_172, K.o_33_1965, by decide⟩,
    ⟨33, 1488, 172, 430, 258, 1589, 1811, K.i_33_1488, K.i_33_172, K.o_33_430, by decide⟩,
    ⟨33, 652, 172, 2105, 258, 1696, 1918, K.i_33_652, K.i_33_172, K.o_33_2105, by decide⟩,
    ⟨33, 1488, 0, 507, 258, 1737, 1995, K.i_33_1488, K.i_33_0, K.o_33_507, by decide⟩,
    ⟨33, 1535, 0, 507, 258, 1757, 2015, K.i_33_1535, K.i_33_0, K.o_33_507, by decide⟩,
    ⟨33, 652, 172, 1476, 258, 1808, 2030, K.i_33_652, K.i_33_172, K.o_33_1476, by decide⟩,
    ⟨33, 652, 172, 1481, 258, 1801, 2032, K.i_33_652, K.i_33_172, K.o_33_1481, by decide⟩,
    ⟨33, 652, 172, 1470, 258, 1793, 2051, K.i_33_652, K.i_33_172, K.o_33_1470, by decide⟩,
    ⟨33, 652, 172, 1511, 258, 1831, 2053, K.i_33_652, K.i_33_172, K.o_33_1511, by decide⟩,
    ⟨33, 652, 172, 1509, 258, 1832, 2054, K.i_33_652, K.i_33_172, K.o_33_1509, by decide⟩,
    ⟨33, 652, 172, 1508, 258, 1828, 2059, K.i_33_652, K.i_33_172, K.o_33_1508, by decide⟩,
    ⟨33, 652, 172, 1487, 258, 1816, 2065, K.i_33_652, K.i_33_172, K.o_33_1487, by decide⟩,
    ⟨33, 652, 172, 1489, 258, 1809, 2067, K.i_33_652, K.i_33_172, K.o_33_1489, by decide⟩,
    ⟨33, 652, 172, 1490, 258, 1810, 2068, K.i_33_652, K.i_33_172, K.o_33_1490, by decide⟩]

private def labels10 : List (Nat × Nat) := [
  (258, 946), (258, 1260), (258, 1307), (258, 1312), (258, 1328), (258, 1332),
  (258, 1356), (258, 1360), (258, 1365), (258, 1368), (258, 1369), (258, 1406),
  (258, 1555), (258, 1586), (258, 1589), (258, 1601), (258, 1606), (258, 1629),
  (258, 1683), (258, 1685), (258, 1699), (258, 1709), (258, 1731), (258, 1732),
  (258, 1735), (258, 1777), (258, 1790), (258, 1811), (258, 1918), (258, 1995),
  (258, 2015), (258, 2030), (258, 2032), (258, 2051), (258, 2053), (258, 2054),
  (258, 2059), (258, 2065), (258, 2067), (258, 2068)]

private def chunk11 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 172, 1534, 258, 1854, 2085, K.i_33_652, K.i_33_172, K.o_33_1534, by decide⟩,
    ⟨33, 652, 172, 1524, 258, 1847, 2105, K.i_33_652, K.i_33_172, K.o_33_1524, by decide⟩,
    ⟨33, 652, 172, 1588, 258, 1908, 2139, K.i_33_652, K.i_33_172, K.o_33_1588, by decide⟩,
    ⟨33, 652, 172, 1589, 258, 1909, 2140, K.i_33_652, K.i_33_172, K.o_33_1589, by decide⟩,
    ⟨33, 652, 172, 1587, 258, 1910, 2141, K.i_33_652, K.i_33_172, K.o_33_1587, by decide⟩,
    ⟨33, 652, 172, 1569, 258, 1892, 2150, K.i_33_652, K.i_33_172, K.o_33_1569, by decide⟩,
    ⟨33, 1535, 284, 34, 259, 1510, 1733, K.i_33_1535, K.i_33_284, K.o_33_34, by decide⟩,
    ⟨33, 1488, 652, 173, 259, 1811, 2067, K.i_33_1488, K.i_33_652, K.o_33_173, by decide⟩,
    ⟨33, 1488, 172, 651, 259, 1809, 2068, K.i_33_1488, K.i_33_172, K.o_33_651, by decide⟩,
    ⟨33, 1488, 41, 289, 260, 1477, 1707, K.i_33_1488, K.i_33_41, K.o_33_289, by decide⟩,
    ⟨33, 1488, 172, 653, 260, 1810, 2067, K.i_33_1488, K.i_33_172, K.o_33_653, by decide⟩,
    ⟨33, 1488, 652, 171, 260, 1811, 2068, K.i_33_1488, K.i_33_652, K.o_33_171, by decide⟩,
    ⟨33, 1535, 652, 171, 260, 1855, 2085, K.i_33_1535, K.i_33_652, K.o_33_171, by decide⟩,
    ⟨33, 1488, 284, 47, 264, 1471, 1708, K.i_33_1488, K.i_33_284, K.o_33_47, by decide⟩,
    ⟨33, 1488, 659, 167, 264, 1831, 2068, K.i_33_1488, K.i_33_659, K.o_33_167, by decide⟩,
    ⟨578, 786, 0, 503, 265, 1051, 1280, K.i_578_786, K.i_578_0, K.o_578_503, by decide⟩,
    ⟨33, 1488, 659, 430, 265, 2069, 1566, K.i_33_1488, K.i_33_659, K.o_33_430, by decide⟩,
    ⟨33, 1488, 652, 414, 265, 2073, 1582, K.i_33_1488, K.i_33_652, K.o_33_414, by decide⟩,
    ⟨33, 1535, 652, 414, 265, 2093, 1599, K.i_33_1535, K.i_33_652, K.o_33_414, by decide⟩,
    ⟨33, 1535, 659, 430, 265, 2086, 1613, K.i_33_1535, K.i_33_659, K.o_33_430, by decide⟩,
    ⟨33, 1488, 172, 410, 265, 1589, 1824, K.i_33_1488, K.i_33_172, K.o_33_410, by decide⟩,
    ⟨33, 1488, 172, 672, 265, 1824, 2053, K.i_33_1488, K.i_33_172, K.o_33_672, by decide⟩,
    ⟨33, 1488, 659, 165, 265, 1831, 2069, K.i_33_1488, K.i_33_659, K.o_33_165, by decide⟩,
    ⟨33, 1535, 659, 165, 265, 1848, 2086, K.i_33_1535, K.i_33_659, K.o_33_165, by decide⟩,
    ⟨33, 1488, 284, 45, 266, 1470, 1709, K.i_33_1488, K.i_33_284, K.o_33_45, by decide⟩,
    ⟨33, 1488, 172, 674, 266, 1825, 2052, K.i_33_1488, K.i_33_172, K.o_33_674, by decide⟩,
    ⟨33, 1488, 659, 166, 266, 1831, 2067, K.i_33_1488, K.i_33_659, K.o_33_166, by decide⟩,
    ⟨33, 1535, 659, 166, 266, 1848, 2087, K.i_33_1535, K.i_33_659, K.o_33_166, by decide⟩,
    ⟨33, 659, 284, 168, 268, 597, 127, K.i_33_659, K.i_33_284, K.o_33_168, by decide⟩,
    ⟨33, 1535, 284, 513, 268, 1980, 1492, K.i_33_1535, K.i_33_284, K.o_33_513, by decide⟩,
    ⟨33, 1488, 652, 182, 268, 1811, 2076, K.i_33_1488, K.i_33_652, K.o_33_182, by decide⟩,
    ⟨33, 1488, 284, 514, 269, 1963, 1473, K.i_33_1488, K.i_33_284, K.o_33_514, by decide⟩,
    ⟨33, 1488, 284, 51, 269, 1473, 1706, K.i_33_1488, K.i_33_284, K.o_33_51, by decide⟩,
    ⟨33, 1535, 0, 269, 269, 1535, 1765, K.i_33_1535, K.i_33_0, K.o_33_269, by decide⟩,
    ⟨33, 1488, 659, 198, 271, 1831, 2102, K.i_33_1488, K.i_33_659, K.o_33_198, by decide⟩,
    ⟨33, 1535, 284, 11, 273, 1524, 1716, K.i_33_1535, K.i_33_284, K.o_33_11, by decide⟩,
    ⟨33, 1535, 0, 273, 273, 1535, 1727, K.i_33_1535, K.i_33_0, K.o_33_273, by decide⟩,
    ⟨33, 1488, 284, 11, 273, 1507, 1780, K.i_33_1488, K.i_33_284, K.o_33_11, by decide⟩,
    ⟨33, 1488, 652, 1946, 274, 896, 1167, K.i_33_1488, K.i_33_652, K.o_33_1946, by decide⟩,
    ⟨33, 1488, 659, 1946, 274, 900, 1174, K.i_33_1488, K.i_33_659, K.o_33_1946, by decide⟩]

private def labels11 : List (Nat × Nat) := [
  (258, 2085), (258, 2105), (258, 2139), (258, 2140), (258, 2141), (258, 2150),
  (259, 1733), (259, 2067), (259, 2068), (260, 1707), (260, 2067), (260, 2068),
  (260, 2085), (264, 1708), (264, 2068), (265, 1280), (265, 1566), (265, 1582),
  (265, 1599), (265, 1613), (265, 1824), (265, 2053), (265, 2069), (265, 2086),
  (266, 1709), (266, 2052), (266, 2067), (266, 2087), (268, 127), (268, 1492),
  (268, 2076), (269, 1473), (269, 1706), (269, 1765), (271, 2102), (273, 1716),
  (273, 1727), (273, 1780), (274, 1167), (274, 1174)]

private def chunk12 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 41, 1946, 274, 1011, 1285, K.i_33_1488, K.i_33_41, K.o_33_1946, by decide⟩,
    ⟨33, 1488, 41, 496, 274, 1751, 2022, K.i_33_1488, K.i_33_41, K.o_33_496, by decide⟩,
    ⟨33, 1535, 0, 275, 275, 1535, 1726, K.i_33_1535, K.i_33_0, K.o_33_275, by decide⟩,
    ⟨33, 1488, 0, 275, 275, 1488, 1763, K.i_33_1488, K.i_33_0, K.o_33_275, by decide⟩,
    ⟨33, 1488, 41, 495, 275, 1749, 2024, K.i_33_1488, K.i_33_41, K.o_33_495, by decide⟩,
    ⟨33, 1535, 659, 202, 275, 1848, 2042, K.i_33_1535, K.i_33_659, K.o_33_202, by decide⟩,
    ⟨33, 1488, 659, 202, 275, 1831, 2103, K.i_33_1488, K.i_33_659, K.o_33_202, by decide⟩,
    ⟨33, 1488, 41, 308, 276, 1477, 1753, K.i_33_1488, K.i_33_41, K.o_33_308, by decide⟩,
    ⟨33, 1488, 0, 543, 276, 1755, 1950, K.i_33_1488, K.i_33_0, K.o_33_543, by decide⟩,
    ⟨33, 1535, 0, 543, 276, 1721, 1997, K.i_33_1535, K.i_33_0, K.o_33_543, by decide⟩,
    ⟨33, 1535, 652, 190, 276, 1855, 2050, K.i_33_1535, K.i_33_652, K.o_33_190, by decide⟩,
    ⟨33, 1488, 652, 190, 276, 1811, 2087, K.i_33_1488, K.i_33_652, K.o_33_190, by decide⟩,
    ⟨33, 1488, 659, 472, 277, 2099, 1563, K.i_33_1488, K.i_33_659, K.o_33_472, by decide⟩,
    ⟨33, 1535, 659, 472, 277, 2035, 1583, K.i_33_1535, K.i_33_659, K.o_33_472, by decide⟩,
    ⟨33, 1535, 652, 191, 277, 1855, 2051, K.i_33_1535, K.i_33_652, K.o_33_191, by decide⟩,
    ⟨33, 1488, 652, 191, 277, 1811, 2085, K.i_33_1488, K.i_33_652, K.o_33_191, by decide⟩,
    ⟨33, 1488, 659, 204, 277, 1831, 2099, K.i_33_1488, K.i_33_659, K.o_33_204, by decide⟩,
    ⟨33, 1488, 284, 15, 278, 1509, 1778, K.i_33_1488, K.i_33_284, K.o_33_15, by decide⟩,
    ⟨33, 1488, 0, 544, 278, 1757, 1951, K.i_33_1488, K.i_33_0, K.o_33_544, by decide⟩,
    ⟨33, 1535, 0, 544, 278, 1720, 1995, K.i_33_1535, K.i_33_0, K.o_33_544, by decide⟩,
    ⟨33, 1535, 659, 205, 278, 1848, 2036, K.i_33_1535, K.i_33_659, K.o_33_205, by decide⟩,
    ⟨33, 1488, 652, 189, 278, 1811, 2086, K.i_33_1488, K.i_33_652, K.o_33_189, by decide⟩,
    ⟨33, 1488, 659, 205, 278, 1831, 2097, K.i_33_1488, K.i_33_659, K.o_33_205, by decide⟩,
    ⟨33, 652, 284, 202, 279, 604, 154, K.i_33_652, K.i_33_284, K.o_33_202, by decide⟩,
    ⟨33, 1488, 659, 1767, 279, 1448, 917, K.i_33_1488, K.i_33_659, K.o_33_1767, by decide⟩,
    ⟨33, 1535, 659, 1706, 279, 1428, 951, K.i_33_1535, K.i_33_659, K.o_33_1706, by decide⟩,
    ⟨33, 1535, 652, 1706, 279, 1415, 965, K.i_33_1535, K.i_33_652, K.o_33_1706, by decide⟩,
    ⟨33, 1488, 0, 1767, 279, 789, 987, K.i_33_1488, K.i_33_0, K.o_33_1767, by decide⟩,
    ⟨33, 1535, 0, 1706, 279, 772, 1051, K.i_33_1535, K.i_33_0, K.o_33_1706, by decide⟩,
    ⟨33, 1488, 172, 1767, 279, 961, 1159, K.i_33_1488, K.i_33_172, K.o_33_1767, by decide⟩,
    ⟨33, 1488, 659, 1965, 279, 917, 1169, K.i_33_1488, K.i_33_659, K.o_33_1965, by decide⟩,
    ⟨33, 1488, 652, 1965, 279, 901, 1180, K.i_33_1488, K.i_33_652, K.o_33_1965, by decide⟩,
    ⟨33, 1488, 0, 1965, 279, 987, 1266, K.i_33_1488, K.i_33_0, K.o_33_1965, by decide⟩,
    ⟨33, 1488, 41, 491, 279, 1729, 2008, K.i_33_1488, K.i_33_41, K.o_33_491, by decide⟩,
    ⟨33, 1535, 652, 202, 279, 1855, 2026, K.i_33_1535, K.i_33_652, K.o_33_202, by decide⟩,
    ⟨33, 1535, 659, 1704, 280, 1428, 952, K.i_33_1535, K.i_33_659, K.o_33_1704, by decide⟩,
    ⟨33, 1535, 0, 1704, 280, 772, 1052, K.i_33_1535, K.i_33_0, K.o_33_1704, by decide⟩,
    ⟨33, 1488, 0, 281, 281, 1488, 1769, K.i_33_1488, K.i_33_0, K.o_33_281, by decide⟩,
    ⟨33, 652, 284, 8, 285, 656, 203, K.i_33_652, K.i_33_284, K.o_33_8, by decide⟩,
    ⟨33, 659, 284, 8, 285, 660, 207, K.i_33_659, K.i_33_284, K.o_33_8, by decide⟩]

private def labels12 : List (Nat × Nat) := [
  (274, 1285), (274, 2022), (275, 1726), (275, 1763), (275, 2024), (275, 2042),
  (275, 2103), (276, 1753), (276, 1950), (276, 1997), (276, 2050), (276, 2087),
  (277, 1563), (277, 1583), (277, 2051), (277, 2085), (277, 2099), (278, 1778),
  (278, 1951), (278, 1995), (278, 2036), (278, 2086), (278, 2097), (279, 154),
  (279, 917), (279, 951), (279, 965), (279, 987), (279, 1051), (279, 1159),
  (279, 1169), (279, 1180), (279, 1266), (279, 2008), (279, 2026), (280, 952),
  (280, 1052), (281, 1769), (285, 203), (285, 207)]

private def chunk13 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 659, 1703, 285, 1428, 948, K.i_33_1535, K.i_33_659, K.o_33_1703, by decide⟩,
    ⟨33, 1535, 652, 1703, 285, 1415, 971, K.i_33_1535, K.i_33_652, K.o_33_1703, by decide⟩,
    ⟨33, 1535, 284, 1703, 285, 1044, 1221, K.i_33_1535, K.i_33_284, K.o_33_1703, by decide⟩,
    ⟨33, 1535, 284, 8, 285, 1536, 1704, K.i_33_1535, K.i_33_284, K.o_33_8, by decide⟩,
    ⟨33, 1488, 284, 8, 285, 1492, 1768, K.i_33_1488, K.i_33_284, K.o_33_8, by decide⟩,
    ⟨33, 1488, 172, 706, 285, 1838, 2042, K.i_33_1488, K.i_33_172, K.o_33_706, by decide⟩,
    ⟨33, 1535, 659, 1701, 286, 1428, 949, K.i_33_1535, K.i_33_659, K.o_33_1701, by decide⟩,
    ⟨33, 1535, 652, 1701, 286, 1415, 969, K.i_33_1535, K.i_33_652, K.o_33_1701, by decide⟩,
    ⟨33, 1488, 284, 7, 286, 1493, 1767, K.i_33_1488, K.i_33_284, K.o_33_7, by decide⟩,
    ⟨33, 1535, 659, 1702, 287, 1428, 950, K.i_33_1535, K.i_33_659, K.o_33_1702, by decide⟩,
    ⟨33, 1535, 652, 1702, 287, 1415, 970, K.i_33_1535, K.i_33_652, K.o_33_1702, by decide⟩,
    ⟨33, 1535, 284, 1702, 287, 1044, 1223, K.i_33_1535, K.i_33_284, K.o_33_1702, by decide⟩,
    ⟨33, 1535, 652, 198, 287, 1855, 2031, K.i_33_1535, K.i_33_652, K.o_33_198, by decide⟩,
    ⟨33, 1488, 652, 198, 287, 1811, 2095, K.i_33_1488, K.i_33_652, K.o_33_198, by decide⟩,
    ⟨33, 1488, 652, 1776, 288, 1432, 910, K.i_33_1488, K.i_33_652, K.o_33_1776, by decide⟩,
    ⟨33, 1488, 0, 1776, 288, 789, 996, K.i_33_1488, K.i_33_0, K.o_33_1776, by decide⟩,
    ⟨33, 1488, 41, 1776, 288, 740, 1001, K.i_33_1488, K.i_33_41, K.o_33_1776, by decide⟩,
    ⟨33, 1488, 172, 1776, 288, 961, 1141, K.i_33_1488, K.i_33_172, K.o_33_1776, by decide⟩,
    ⟨33, 1488, 284, 1776, 288, 983, 1244, K.i_33_1488, K.i_33_284, K.o_33_1776, by decide⟩,
    ⟨33, 1488, 652, 472, 288, 2099, 1550, K.i_33_1488, K.i_33_652, K.o_33_472, by decide⟩,
    ⟨33, 1535, 652, 472, 288, 2035, 1567, K.i_33_1535, K.i_33_652, K.o_33_472, by decide⟩,
    ⟨33, 1535, 284, 23, 288, 1512, 1719, K.i_33_1535, K.i_33_284, K.o_33_23, by decide⟩,
    ⟨33, 1488, 284, 23, 288, 1495, 1756, K.i_33_1488, K.i_33_284, K.o_33_23, by decide⟩,
    ⟨33, 1535, 659, 191, 288, 1848, 2028, K.i_33_1535, K.i_33_659, K.o_33_191, by decide⟩,
    ⟨33, 1535, 652, 211, 288, 1855, 2035, K.i_33_1535, K.i_33_652, K.o_33_211, by decide⟩,
    ⟨33, 1488, 659, 191, 288, 1831, 2092, K.i_33_1488, K.i_33_659, K.o_33_191, by decide⟩,
    ⟨33, 1488, 652, 211, 288, 1811, 2099, K.i_33_1488, K.i_33_652, K.o_33_211, by decide⟩,
    ⟨33, 1488, 659, 1777, 289, 1448, 897, K.i_33_1488, K.i_33_659, K.o_33_1777, by decide⟩,
    ⟨33, 1488, 652, 1777, 289, 1432, 911, K.i_33_1488, K.i_33_652, K.o_33_1777, by decide⟩,
    ⟨33, 1488, 0, 1777, 289, 789, 997, K.i_33_1488, K.i_33_0, K.o_33_1777, by decide⟩,
    ⟨33, 1488, 172, 1777, 289, 961, 1142, K.i_33_1488, K.i_33_172, K.o_33_1777, by decide⟩,
    ⟨33, 1488, 284, 1777, 289, 983, 1242, K.i_33_1488, K.i_33_284, K.o_33_1777, by decide⟩,
    ⟨33, 1488, 284, 543, 289, 1963, 1496, K.i_33_1488, K.i_33_284, K.o_33_543, by decide⟩,
    ⟨33, 1535, 284, 543, 289, 1980, 1513, K.i_33_1535, K.i_33_284, K.o_33_543, by decide⟩,
    ⟨33, 1535, 0, 289, 289, 1535, 1713, K.i_33_1535, K.i_33_0, K.o_33_289, by decide⟩,
    ⟨33, 1488, 0, 289, 289, 1488, 1777, K.i_33_1488, K.i_33_0, K.o_33_289, by decide⟩,
    ⟨33, 1488, 172, 720, 289, 1848, 2029, K.i_33_1488, K.i_33_172, K.o_33_720, by decide⟩,
    ⟨33, 1535, 652, 212, 289, 1855, 2036, K.i_33_1535, K.i_33_652, K.o_33_212, by decide⟩,
    ⟨33, 1488, 659, 189, 289, 1831, 2093, K.i_33_1488, K.i_33_659, K.o_33_189, by decide⟩,
    ⟨33, 1488, 652, 212, 289, 1811, 2097, K.i_33_1488, K.i_33_652, K.o_33_212, by decide⟩]

private def labels13 : List (Nat × Nat) := [
  (285, 948), (285, 971), (285, 1221), (285, 1704), (285, 1768), (285, 2042),
  (286, 949), (286, 969), (286, 1767), (287, 950), (287, 970), (287, 1223),
  (287, 2031), (287, 2095), (288, 910), (288, 996), (288, 1001), (288, 1141),
  (288, 1244), (288, 1550), (288, 1567), (288, 1719), (288, 1756), (288, 2028),
  (288, 2035), (288, 2092), (288, 2099), (289, 897), (289, 911), (289, 997),
  (289, 1142), (289, 1242), (289, 1496), (289, 1513), (289, 1713), (289, 1777),
  (289, 2029), (289, 2036), (289, 2093), (289, 2097)]

private def chunk14 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 284, 544, 290, 1963, 1494, K.i_33_1488, K.i_33_284, K.o_33_544, by decide⟩,
    ⟨33, 1488, 41, 507, 290, 1737, 2000, K.i_33_1488, K.i_33_41, K.o_33_507, by decide⟩,
    ⟨33, 1488, 172, 722, 290, 1849, 2028, K.i_33_1488, K.i_33_172, K.o_33_722, by decide⟩,
    ⟨33, 1488, 659, 190, 290, 1831, 2091, K.i_33_1488, K.i_33_659, K.o_33_190, by decide⟩,
    ⟨33, 1488, 652, 1779, 291, 1432, 913, K.i_33_1488, K.i_33_652, K.o_33_1779, by decide⟩,
    ⟨33, 1488, 41, 1779, 291, 740, 1004, K.i_33_1488, K.i_33_41, K.o_33_1779, by decide⟩,
    ⟨33, 1535, 0, 291, 291, 1535, 1718, K.i_33_1535, K.i_33_0, K.o_33_291, by decide⟩,
    ⟨33, 1488, 41, 305, 291, 1477, 1741, K.i_33_1488, K.i_33_41, K.o_33_305, by decide⟩,
    ⟨33, 1488, 652, 1780, 292, 1432, 914, K.i_33_1488, K.i_33_652, K.o_33_1780, by decide⟩,
    ⟨33, 1535, 0, 292, 292, 1535, 1716, K.i_33_1535, K.i_33_0, K.o_33_292, by decide⟩,
    ⟨33, 1488, 0, 292, 292, 1488, 1780, K.i_33_1488, K.i_33_0, K.o_33_292, by decide⟩,
    ⟨33, 1488, 652, 1781, 293, 1432, 912, K.i_33_1488, K.i_33_652, K.o_33_1781, by decide⟩,
    ⟨33, 1488, 41, 1781, 293, 740, 1003, K.i_33_1488, K.i_33_41, K.o_33_1781, by decide⟩,
    ⟨33, 1488, 172, 472, 300, 1589, 1808, K.i_33_1488, K.i_33_172, K.o_33_472, by decide⟩,
    ⟨33, 1488, 659, 230, 300, 1831, 2050, K.i_33_1488, K.i_33_659, K.o_33_230, by decide⟩,
    ⟨33, 1535, 659, 230, 300, 1848, 2067, K.i_33_1535, K.i_33_659, K.o_33_230, by decide⟩,
    ⟨33, 1488, 284, 64, 301, 1535, 1752, K.i_33_1488, K.i_33_284, K.o_33_64, by decide⟩,
    ⟨33, 1535, 284, 64, 301, 1471, 1772, K.i_33_1535, K.i_33_284, K.o_33_64, by decide⟩,
    ⟨33, 1488, 652, 1701, 303, 1432, 925, K.i_33_1488, K.i_33_652, K.o_33_1701, by decide⟩,
    ⟨33, 1488, 172, 1701, 303, 961, 1174, K.i_33_1488, K.i_33_172, K.o_33_1701, by decide⟩,
    ⟨33, 1535, 284, 497, 303, 1980, 1473, K.i_33_1535, K.i_33_284, K.o_33_497, by decide⟩,
    ⟨33, 1488, 284, 497, 303, 1963, 1537, K.i_33_1488, K.i_33_284, K.o_33_497, by decide⟩,
    ⟨33, 1535, 0, 516, 303, 1748, 1970, K.i_33_1535, K.i_33_0, K.o_33_516, by decide⟩,
    ⟨33, 1488, 652, 1702, 304, 1432, 926, K.i_33_1488, K.i_33_652, K.o_33_1702, by decide⟩,
    ⟨33, 1488, 172, 1702, 304, 961, 1175, K.i_33_1488, K.i_33_172, K.o_33_1702, by decide⟩,
    ⟨33, 1488, 284, 1702, 304, 983, 1284, K.i_33_1488, K.i_33_284, K.o_33_1702, by decide⟩,
    ⟨33, 1535, 284, 495, 304, 1980, 1474, K.i_33_1535, K.i_33_284, K.o_33_495, by decide⟩,
    ⟨33, 1488, 284, 495, 304, 1963, 1538, K.i_33_1488, K.i_33_284, K.o_33_495, by decide⟩,
    ⟨33, 1488, 172, 1703, 305, 961, 1173, K.i_33_1488, K.i_33_172, K.o_33_1703, by decide⟩,
    ⟨33, 1488, 284, 1703, 305, 983, 1285, K.i_33_1488, K.i_33_284, K.o_33_1703, by decide⟩,
    ⟨33, 1535, 284, 496, 305, 1980, 1475, K.i_33_1535, K.i_33_284, K.o_33_496, by decide⟩,
    ⟨33, 1488, 284, 496, 305, 1963, 1536, K.i_33_1488, K.i_33_284, K.o_33_496, by decide⟩,
    ⟨33, 1535, 659, 444, 305, 2063, 1555, K.i_33_1535, K.i_33_659, K.o_33_444, by decide⟩,
    ⟨33, 1535, 0, 305, 305, 1535, 1747, K.i_33_1535, K.i_33_0, K.o_33_305, by decide⟩,
    ⟨33, 1535, 652, 454, 306, 2053, 1549, K.i_33_1535, K.i_33_652, K.o_33_454, by decide⟩,
    ⟨33, 1488, 652, 454, 306, 2036, 1613, K.i_33_1488, K.i_33_652, K.o_33_454, by decide⟩,
    ⟨33, 1488, 172, 676, 306, 1787, 2093, K.i_33_1488, K.i_33_172, K.o_33_676, by decide⟩,
    ⟨20, 784, 4, 311, 307, 789, 1015, K.i_20_784, K.i_20_4, K.o_20_311, by decide⟩,
    ⟨33, 1535, 284, 507, 307, 1980, 1477, K.i_33_1535, K.i_33_284, K.o_33_507, by decide⟩,
    ⟨33, 1488, 284, 507, 307, 1963, 1514, K.i_33_1488, K.i_33_284, K.o_33_507, by decide⟩]

private def labels14 : List (Nat × Nat) := [
  (290, 1494), (290, 2000), (290, 2028), (290, 2091), (291, 913), (291, 1004),
  (291, 1718), (291, 1741), (292, 914), (292, 1716), (292, 1780), (293, 912),
  (293, 1003), (300, 1808), (300, 2050), (300, 2067), (301, 1752), (301, 1772),
  (303, 925), (303, 1174), (303, 1473), (303, 1537), (303, 1970), (304, 926),
  (304, 1175), (304, 1284), (304, 1474), (304, 1538), (305, 1173), (305, 1285),
  (305, 1475), (305, 1536), (305, 1555), (305, 1747), (306, 1549), (306, 1613),
  (306, 2093), (307, 1015), (307, 1477), (307, 1514)]

private def chunk15 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 652, 453, 307, 2054, 1548, K.i_33_1535, K.i_33_652, K.o_33_453, by decide⟩,
    ⟨33, 1488, 652, 453, 307, 2034, 1612, K.i_33_1488, K.i_33_652, K.o_33_453, by decide⟩,
    ⟨33, 1488, 652, 230, 307, 1811, 2034, K.i_33_1488, K.i_33_652, K.o_33_230, by decide⟩,
    ⟨33, 1535, 652, 230, 307, 1855, 2054, K.i_33_1535, K.i_33_652, K.o_33_230, by decide⟩,
    ⟨33, 1488, 172, 675, 307, 1785, 2092, K.i_33_1488, K.i_33_172, K.o_33_675, by decide⟩,
    ⟨33, 1488, 0, 308, 308, 1488, 1715, K.i_33_1488, K.i_33_0, K.o_33_308, by decide⟩,
    ⟨33, 1535, 284, 57, 308, 1478, 1756, K.i_33_1535, K.i_33_284, K.o_33_57, by decide⟩,
    ⟨33, 1488, 652, 228, 308, 1811, 2035, K.i_33_1488, K.i_33_652, K.o_33_228, by decide⟩,
    ⟨33, 1535, 652, 228, 308, 1855, 2052, K.i_33_1535, K.i_33_652, K.o_33_228, by decide⟩,
    ⟨33, 1488, 172, 677, 308, 1786, 2091, K.i_33_1488, K.i_33_172, K.o_33_677, by decide⟩,
    ⟨33, 1488, 41, 269, 309, 1477, 1759, K.i_33_1488, K.i_33_41, K.o_33_269, by decide⟩,
    ⟨33, 659, 284, 237, 310, 597, 97, K.i_33_659, K.i_33_284, K.o_33_237, by decide⟩,
    ⟨33, 1488, 659, 237, 310, 1831, 2033, K.i_33_1488, K.i_33_659, K.o_33_237, by decide⟩,
    ⟨33, 1488, 284, 2017, 311, 1291, 762, K.i_33_1488, K.i_33_284, K.o_33_2017, by decide⟩,
    ⟨20, 786, 0, 311, 311, 786, 1016, K.i_20_786, K.i_20_0, K.o_20_311, by decide⟩,
    ⟨33, 1488, 659, 2017, 311, 937, 1137, K.i_33_1488, K.i_33_659, K.o_33_2017, by decide⟩,
    ⟨33, 1488, 0, 2017, 311, 1010, 1237, K.i_33_1488, K.i_33_0, K.o_33_2017, by decide⟩,
    ⟨33, 1488, 41, 2017, 311, 1048, 1248, K.i_33_1488, K.i_33_41, K.o_33_2017, by decide⟩,
    ⟨33, 1488, 172, 2017, 311, 1179, 1382, K.i_33_1488, K.i_33_172, K.o_33_2017, by decide⟩,
    ⟨33, 1488, 41, 263, 312, 1477, 1762, K.i_33_1488, K.i_33_41, K.o_33_263, by decide⟩,
    ⟨33, 1488, 652, 226, 312, 1811, 2042, K.i_33_1488, K.i_33_652, K.o_33_226, by decide⟩,
    ⟨33, 1535, 652, 226, 312, 1855, 2059, K.i_33_1535, K.i_33_652, K.o_33_226, by decide⟩,
    ⟨33, 1488, 172, 679, 312, 1784, 2096, K.i_33_1488, K.i_33_172, K.o_33_679, by decide⟩,
    ⟨33, 1535, 0, 536, 313, 1728, 1960, K.i_33_1535, K.i_33_0, K.o_33_536, by decide⟩,
    ⟨33, 1488, 172, 678, 313, 1782, 2095, K.i_33_1488, K.i_33_172, K.o_33_678, by decide⟩,
    ⟨33, 1535, 0, 535, 314, 1729, 1959, K.i_33_1535, K.i_33_0, K.o_33_535, by decide⟩,
    ⟨33, 1488, 0, 535, 314, 1712, 2023, K.i_33_1488, K.i_33_0, K.o_33_535, by decide⟩,
    ⟨33, 1488, 172, 680, 314, 1783, 2094, K.i_33_1488, K.i_33_172, K.o_33_680, by decide⟩,
    ⟨33, 1488, 284, 491, 315, 1963, 1522, K.i_33_1488, K.i_33_284, K.o_33_491, by decide⟩,
    ⟨33, 1488, 652, 444, 316, 2043, 1603, K.i_33_1488, K.i_33_652, K.o_33_444, by decide⟩,
    ⟨33, 1488, 284, 76, 316, 1523, 1728, K.i_33_1488, K.i_33_284, K.o_33_76, by decide⟩,
    ⟨33, 659, 284, 75, 317, 701, 178, K.i_33_659, K.i_33_284, K.o_33_75, by decide⟩,
    ⟨33, 1488, 284, 75, 317, 1521, 1730, K.i_33_1488, K.i_33_284, K.o_33_75, by decide⟩,
    ⟨33, 1488, 652, 237, 317, 1811, 2044, K.i_33_1488, K.i_33_652, K.o_33_237, by decide⟩,
    ⟨33, 652, 284, 74, 318, 689, 170, K.i_33_652, K.i_33_284, K.o_33_74, by decide⟩,
    ⟨33, 659, 284, 74, 318, 693, 174, K.i_33_659, K.i_33_284, K.o_33_74, by decide⟩,
    ⟨33, 1535, 659, 1946, 318, 900, 1191, K.i_33_1535, K.i_33_659, K.o_33_1946, by decide⟩,
    ⟨33, 1535, 652, 1946, 318, 896, 1214, K.i_33_1535, K.i_33_652, K.o_33_1946, by decide⟩,
    ⟨33, 1535, 0, 1946, 318, 973, 1291, K.i_33_1535, K.i_33_0, K.o_33_1946, by decide⟩,
    ⟨33, 1535, 659, 1743, 319, 1428, 901, K.i_33_1535, K.i_33_659, K.o_33_1743, by decide⟩]

private def labels15 : List (Nat × Nat) := [
  (307, 1548), (307, 1612), (307, 2034), (307, 2054), (307, 2092), (308, 1715),
  (308, 1756), (308, 2035), (308, 2052), (308, 2091), (309, 1759), (310, 97),
  (310, 2033), (311, 762), (311, 1016), (311, 1137), (311, 1237), (311, 1248),
  (311, 1382), (312, 1762), (312, 2042), (312, 2059), (312, 2096), (313, 1960),
  (313, 2095), (314, 1959), (314, 2023), (314, 2094), (315, 1522), (316, 1603),
  (316, 1728), (317, 178), (317, 1730), (317, 2044), (318, 170), (318, 174),
  (318, 1191), (318, 1214), (318, 1291), (319, 901)]

private def chunk16 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 41, 249, 319, 1477, 1769, K.i_33_1488, K.i_33_41, K.o_33_249, by decide⟩,
    ⟨33, 1535, 0, 530, 319, 1743, 1945, K.i_33_1535, K.i_33_0, K.o_33_530, by decide⟩,
    ⟨33, 1488, 0, 530, 319, 1726, 2009, K.i_33_1488, K.i_33_0, K.o_33_530, by decide⟩,
    ⟨33, 1488, 284, 493, 320, 1963, 1524, K.i_33_1488, K.i_33_284, K.o_33_493, by decide⟩,
    ⟨33, 1488, 0, 529, 320, 1727, 2008, K.i_33_1488, K.i_33_0, K.o_33_529, by decide⟩,
    ⟨33, 1488, 284, 488, 321, 1963, 1528, K.i_33_1488, K.i_33_284, K.o_33_488, by decide⟩,
    ⟨33, 1488, 284, 80, 321, 1528, 1732, K.i_33_1488, K.i_33_284, K.o_33_80, by decide⟩,
    ⟨33, 1488, 284, 486, 322, 1963, 1529, K.i_33_1488, K.i_33_284, K.o_33_486, by decide⟩,
    ⟨33, 1535, 0, 527, 322, 1737, 1951, K.i_33_1535, K.i_33_0, K.o_33_527, by decide⟩,
    ⟨33, 1488, 0, 527, 322, 1720, 2015, K.i_33_1488, K.i_33_0, K.o_33_527, by decide⟩,
    ⟨33, 1535, 284, 487, 323, 1980, 1466, K.i_33_1535, K.i_33_284, K.o_33_487, by decide⟩,
    ⟨33, 1488, 284, 487, 323, 1963, 1527, K.i_33_1488, K.i_33_284, K.o_33_487, by decide⟩,
    ⟨33, 1488, 659, 453, 323, 2034, 1601, K.i_33_1488, K.i_33_659, K.o_33_453, by decide⟩,
    ⟨33, 1488, 0, 323, 323, 1488, 1721, K.i_33_1488, K.i_33_0, K.o_33_323, by decide⟩,
    ⟨33, 1488, 284, 78, 323, 1527, 1733, K.i_33_1488, K.i_33_284, K.o_33_78, by decide⟩,
    ⟨33, 1535, 0, 323, 323, 1535, 1738, K.i_33_1535, K.i_33_0, K.o_33_323, by decide⟩,
    ⟨33, 1535, 284, 78, 323, 1466, 1777, K.i_33_1535, K.i_33_284, K.o_33_78, by decide⟩,
    ⟨33, 1488, 284, 608, 324, 1963, 1558, K.i_33_1488, K.i_33_284, K.o_33_608, by decide⟩,
    ⟨33, 1535, 284, 608, 324, 1980, 1575, K.i_33_1535, K.i_33_284, K.o_33_608, by decide⟩,
    ⟨33, 1488, 0, 648, 324, 1812, 2136, K.i_33_1488, K.i_33_0, K.o_33_648, by decide⟩,
    ⟨33, 1488, 659, 11, 324, 1831, 2155, K.i_33_1488, K.i_33_659, K.o_33_11, by decide⟩,
    ⟨33, 1488, 284, 202, 325, 1559, 1881, K.i_33_1488, K.i_33_284, K.o_33_202, by decide⟩,
    ⟨33, 1535, 652, 3, 326, 1855, 2178, K.i_33_1535, K.i_33_652, K.o_33_3, by decide⟩,
    ⟨33, 1535, 659, 1862, 327, 1428, 774, K.i_33_1535, K.i_33_659, K.o_33_1862, by decide⟩,
    ⟨33, 1488, 172, 256, 327, 1589, 1916, K.i_33_1488, K.i_33_172, K.o_33_256, by decide⟩,
    ⟨33, 1488, 41, 686, 327, 1804, 2131, K.i_33_1488, K.i_33_41, K.o_33_686, by decide⟩,
    ⟨33, 1535, 659, 2179, 328, 775, 1103, K.i_33_1535, K.i_33_659, K.o_33_2179, by decide⟩,
    ⟨33, 1488, 652, 8, 328, 1811, 2136, K.i_33_1488, K.i_33_652, K.o_33_8, by decide⟩,
    ⟨33, 1488, 284, 198, 329, 1560, 1889, K.i_33_1488, K.i_33_284, K.o_33_198, by decide⟩,
    ⟨33, 1488, 41, 684, 329, 1803, 2132, K.i_33_1488, K.i_33_41, K.o_33_684, by decide⟩,
    ⟨33, 1488, 0, 655, 329, 1817, 2134, K.i_33_1488, K.i_33_0, K.o_33_655, by decide⟩,
    ⟨33, 1488, 284, 206, 330, 1564, 1885, K.i_33_1488, K.i_33_284, K.o_33_206, by decide⟩,
    ⟨33, 1535, 284, 206, 330, 1581, 1902, K.i_33_1535, K.i_33_284, K.o_33_206, by decide⟩,
    ⟨33, 1488, 41, 692, 330, 1807, 2128, K.i_33_1488, K.i_33_41, K.o_33_692, by decide⟩,
    ⟨33, 1488, 0, 651, 330, 1809, 2139, K.i_33_1488, K.i_33_0, K.o_33_651, by decide⟩,
    ⟨33, 1535, 652, 1, 330, 1855, 2185, K.i_33_1535, K.i_33_652, K.o_33_1, by decide⟩,
    ⟨33, 1488, 284, 603, 331, 1963, 1565, K.i_33_1488, K.i_33_284, K.o_33_603, by decide⟩,
    ⟨33, 1535, 284, 603, 331, 1980, 1582, K.i_33_1535, K.i_33_284, K.o_33_603, by decide⟩,
    ⟨33, 1488, 284, 205, 331, 1565, 1884, K.i_33_1488, K.i_33_284, K.o_33_205, by decide⟩,
    ⟨33, 1488, 652, 2, 331, 1811, 2139, K.i_33_1488, K.i_33_652, K.o_33_2, by decide⟩]

private def labels16 : List (Nat × Nat) := [
  (319, 1769), (319, 1945), (319, 2009), (320, 1524), (320, 2008), (321, 1528),
  (321, 1732), (322, 1529), (322, 1951), (322, 2015), (323, 1466), (323, 1527),
  (323, 1601), (323, 1721), (323, 1733), (323, 1738), (323, 1777), (324, 1558),
  (324, 1575), (324, 2136), (324, 2155), (325, 1881), (326, 2178), (327, 774),
  (327, 1916), (327, 2131), (328, 1103), (328, 2136), (329, 1889), (329, 2132),
  (329, 2134), (330, 1885), (330, 1902), (330, 2128), (330, 2139), (330, 2185),
  (331, 1565), (331, 1582), (331, 1884), (331, 2139)]

private def chunk17 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 659, 15, 331, 1831, 2153, K.i_33_1488, K.i_33_659, K.o_33_15, by decide⟩,
    ⟨33, 1535, 659, 15, 331, 1848, 2170, K.i_33_1535, K.i_33_659, K.o_33_15, by decide⟩,
    ⟨33, 1535, 0, 653, 331, 1854, 2185, K.i_33_1535, K.i_33_0, K.o_33_653, by decide⟩,
    ⟨33, 1535, 652, 2, 331, 1855, 2186, K.i_33_1535, K.i_33_652, K.o_33_2, by decide⟩,
    ⟨33, 652, 0, 1003, 332, 1323, 926, K.i_33_652, K.i_33_0, K.o_33_1003, by decide⟩,
    ⟨33, 652, 0, 1033, 332, 1353, 947, K.i_33_652, K.i_33_0, K.o_33_1033, by decide⟩,
    ⟨33, 652, 0, 843, 332, 1166, 1243, K.i_33_652, K.i_33_0, K.o_33_843, by decide⟩,
    ⟨33, 652, 0, 842, 332, 1162, 1248, K.i_33_652, K.i_33_0, K.o_33_842, by decide⟩,
    ⟨33, 652, 0, 841, 332, 1161, 1250, K.i_33_652, K.i_33_0, K.o_33_841, by decide⟩,
    ⟨33, 652, 0, 946, 332, 1032, 1355, K.i_33_652, K.i_33_0, K.o_33_946, by decide⟩,
    ⟨33, 652, 0, 750, 332, 1073, 1402, K.i_33_652, K.i_33_0, K.o_33_750, by decide⟩,
    ⟨33, 652, 0, 791, 332, 1111, 1431, K.i_33_652, K.i_33_0, K.o_33_791, by decide⟩,
    ⟨33, 652, 0, 799, 332, 1119, 1442, K.i_33_652, K.i_33_0, K.o_33_799, by decide⟩,
    ⟨33, 652, 0, 1807, 332, 2127, 1478, K.i_33_652, K.i_33_0, K.o_33_1807, by decide⟩,
    ⟨33, 1488, 659, 336, 332, 2151, 1511, K.i_33_1488, K.i_33_659, K.o_33_336, by decide⟩,
    ⟨33, 652, 0, 1844, 332, 2164, 1512, K.i_33_652, K.i_33_0, K.o_33_1844, by decide⟩,
    ⟨33, 652, 0, 1842, 332, 2165, 1513, K.i_33_652, K.i_33_0, K.o_33_1842, by decide⟩,
    ⟨33, 652, 0, 1843, 332, 2163, 1514, K.i_33_652, K.i_33_0, K.o_33_1843, by decide⟩,
    ⟨33, 1535, 659, 336, 332, 2171, 1528, K.i_33_1535, K.i_33_659, K.o_33_336, by decide⟩,
    ⟨33, 652, 0, 1706, 332, 2026, 1626, K.i_33_652, K.i_33_0, K.o_33_1706, by decide⟩,
    ⟨33, 652, 0, 1751, 332, 2071, 1671, K.i_33_652, K.i_33_0, K.o_33_1751, by decide⟩,
    ⟨33, 652, 0, 1749, 332, 2072, 1672, K.i_33_652, K.i_33_0, K.o_33_1749, by decide⟩,
    ⟨33, 652, 0, 1750, 332, 2070, 1673, K.i_33_652, K.i_33_0, K.o_33_1750, by decide⟩,
    ⟨33, 652, 0, 1767, 332, 2090, 1690, K.i_33_652, K.i_33_0, K.o_33_1767, by decide⟩,
    ⟨33, 652, 0, 1776, 332, 2099, 1699, K.i_33_652, K.i_33_0, K.o_33_1776, by decide⟩,
    ⟨33, 652, 0, 2127, 332, 1478, 1807, K.i_33_652, K.i_33_0, K.o_33_2127, by decide⟩,
    ⟨33, 652, 0, 2128, 332, 1476, 1808, K.i_33_652, K.i_33_0, K.o_33_2128, by decide⟩,
    ⟨33, 652, 0, 2151, 332, 1511, 1831, K.i_33_652, K.i_33_0, K.o_33_2151, by decide⟩,
    ⟨33, 652, 0, 2171, 332, 1528, 1848, K.i_33_652, K.i_33_0, K.o_33_2171, by decide⟩,
    ⟨33, 1488, 284, 204, 332, 1563, 1886, K.i_33_1488, K.i_33_284, K.o_33_204, by decide⟩,
    ⟨33, 652, 0, 1965, 332, 1559, 1888, K.i_33_652, K.i_33_0, K.o_33_1965, by decide⟩,
    ⟨33, 1535, 284, 204, 332, 1583, 1903, K.i_33_1535, K.i_33_284, K.o_33_204, by decide⟩,
    ⟨33, 652, 0, 2001, 332, 1595, 1924, K.i_33_652, K.i_33_0, K.o_33_2001, by decide⟩,
    ⟨33, 652, 0, 1563, 332, 1886, 1963, K.i_33_652, K.i_33_0, K.o_33_1563, by decide⟩,
    ⟨33, 652, 0, 1569, 332, 1892, 1978, K.i_33_652, K.i_33_0, K.o_33_1569, by decide⟩,
    ⟨33, 652, 0, 1589, 332, 1909, 1995, K.i_33_652, K.i_33_0, K.o_33_1589, by decide⟩,
    ⟨33, 652, 0, 1587, 332, 1910, 1996, K.i_33_652, K.i_33_0, K.o_33_1587, by decide⟩,
    ⟨33, 652, 0, 1588, 332, 1908, 1997, K.i_33_652, K.i_33_0, K.o_33_1588, by decide⟩,
    ⟨33, 652, 0, 1632, 332, 1712, 2041, K.i_33_652, K.i_33_0, K.o_33_1632, by decide⟩,
    ⟨33, 652, 0, 1640, 332, 1726, 2046, K.i_33_652, K.i_33_0, K.o_33_1640, by decide⟩]

private def labels17 : List (Nat × Nat) := [
  (331, 2153), (331, 2170), (331, 2185), (331, 2186), (332, 926), (332, 947),
  (332, 1243), (332, 1248), (332, 1250), (332, 1355), (332, 1402), (332, 1431),
  (332, 1442), (332, 1478), (332, 1511), (332, 1512), (332, 1513), (332, 1514),
  (332, 1528), (332, 1626), (332, 1671), (332, 1672), (332, 1673), (332, 1690),
  (332, 1699), (332, 1807), (332, 1808), (332, 1831), (332, 1848), (332, 1886),
  (332, 1888), (332, 1903), (332, 1924), (332, 1963), (332, 1978), (332, 1995),
  (332, 1996), (332, 1997), (332, 2041), (332, 2046)]

private def chunk18 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 0, 1666, 332, 1752, 2075, K.i_33_652, K.i_33_0, K.o_33_1666, by decide⟩,
    ⟨33, 652, 0, 1470, 332, 1793, 2122, K.i_33_652, K.i_33_0, K.o_33_1470, by decide⟩,
    ⟨33, 652, 0, 1471, 332, 1791, 2123, K.i_33_652, K.i_33_0, K.o_33_1471, by decide⟩,
    ⟨33, 652, 0, 1476, 332, 1808, 2128, K.i_33_652, K.i_33_0, K.o_33_1476, by decide⟩,
    ⟨33, 652, 0, 1490, 332, 1810, 2139, K.i_33_652, K.i_33_0, K.o_33_1490, by decide⟩,
    ⟨33, 652, 0, 1511, 332, 1831, 2151, K.i_33_652, K.i_33_0, K.o_33_1511, by decide⟩,
    ⟨33, 652, 0, 1509, 332, 1832, 2152, K.i_33_652, K.i_33_0, K.o_33_1509, by decide⟩,
    ⟨33, 652, 0, 1507, 332, 1827, 2159, K.i_33_652, K.i_33_0, K.o_33_1507, by decide⟩,
    ⟨33, 652, 0, 1527, 332, 1850, 2170, K.i_33_652, K.i_33_0, K.o_33_1527, by decide⟩,
    ⟨33, 652, 0, 1524, 332, 1847, 2176, K.i_33_652, K.i_33_0, K.o_33_1524, by decide⟩,
    ⟨33, 652, 0, 1534, 332, 1854, 2186, K.i_33_652, K.i_33_0, K.o_33_1534, by decide⟩,
    ⟨33, 1488, 172, 568, 333, 1895, 1985, K.i_33_1488, K.i_33_172, K.o_33_568, by decide⟩,
    ⟨33, 1488, 172, 2156, 334, 1052, 1356, K.i_33_1488, K.i_33_172, K.o_33_2156, by decide⟩,
    ⟨33, 1488, 41, 2156, 334, 1071, 1378, K.i_33_1488, K.i_33_41, K.o_33_2156, by decide⟩,
    ⟨33, 1488, 172, 263, 334, 1589, 1893, K.i_33_1488, K.i_33_172, K.o_33_263, by decide⟩,
    ⟨33, 1535, 0, 668, 334, 1839, 2173, K.i_33_1535, K.i_33_0, K.o_33_668, by decide⟩,
    ⟨33, 1535, 0, 667, 335, 1840, 2172, K.i_33_1535, K.i_33_0, K.o_33_667, by decide⟩,
    ⟨33, 1488, 172, 269, 340, 1589, 1890, K.i_33_1488, K.i_33_172, K.o_33_269, by decide⟩,
    ⟨33, 1488, 652, 11, 340, 1811, 2148, K.i_33_1488, K.i_33_652, K.o_33_11, by decide⟩,
    ⟨33, 1535, 652, 11, 340, 1855, 2168, K.i_33_1535, K.i_33_652, K.o_33_11, by decide⟩,
    ⟨33, 1535, 652, 1850, 342, 1415, 758, K.i_33_1535, K.i_33_652, K.o_33_1850, by decide⟩,
    ⟨33, 1535, 659, 1850, 342, 1428, 771, K.i_33_1535, K.i_33_659, K.o_33_1850, by decide⟩,
    ⟨33, 1535, 0, 1850, 342, 772, 1087, K.i_33_1535, K.i_33_0, K.o_33_1850, by decide⟩,
    ⟨33, 1488, 41, 2145, 342, 1055, 1397, K.i_33_1488, K.i_33_41, K.o_33_2145, by decide⟩,
    ⟨33, 1535, 284, 599, 342, 1980, 1566, K.i_33_1535, K.i_33_284, K.o_33_599, by decide⟩,
    ⟨33, 1488, 284, 212, 342, 1549, 1864, K.i_33_1488, K.i_33_284, K.o_33_212, by decide⟩,
    ⟨33, 1535, 659, 2, 342, 1848, 2163, K.i_33_1535, K.i_33_659, K.o_33_2, by decide⟩,
    ⟨33, 659, 0, 1059, 343, 1402, 746, K.i_33_659, K.i_33_0, K.o_33_1059, by decide⟩,
    ⟨33, 659, 0, 1096, 343, 1412, 780, K.i_33_659, K.i_33_0, K.o_33_1096, by decide⟩,
    ⟨33, 659, 0, 1033, 343, 1376, 960, K.i_33_659, K.i_33_0, K.o_33_1033, by decide⟩,
    ⟨33, 1488, 652, 2147, 343, 803, 1116, K.i_33_1488, K.i_33_652, K.o_33_2147, by decide⟩,
    ⟨33, 659, 0, 843, 343, 1186, 1259, K.i_33_659, K.i_33_0, K.o_33_843, by decide⟩,
    ⟨33, 659, 0, 774, 343, 1090, 1406, K.i_33_659, K.i_33_0, K.o_33_774, by decide⟩,
    ⟨33, 659, 0, 1807, 343, 2123, 1464, K.i_33_659, K.i_33_0, K.o_33_1807, by decide⟩,
    ⟨33, 1535, 652, 336, 343, 2171, 1512, K.i_33_1535, K.i_33_652, K.o_33_336, by decide⟩,
    ⟨33, 659, 0, 1844, 343, 2184, 1528, K.i_33_659, K.i_33_0, K.o_33_1844, by decide⟩,
    ⟨33, 1535, 659, 343, 343, 2164, 1535, K.i_33_1535, K.i_33_659, K.o_33_343, by decide⟩,
    ⟨33, 659, 0, 1706, 343, 2046, 1633, K.i_33_659, K.i_33_0, K.o_33_1706, by decide⟩,
    ⟨33, 659, 0, 1704, 343, 2047, 1634, K.i_33_659, K.i_33_0, K.o_33_1704, by decide⟩,
    ⟨33, 659, 0, 1750, 343, 2066, 1650, K.i_33_659, K.i_33_0, K.o_33_1750, by decide⟩]

private def labels18 : List (Nat × Nat) := [
  (332, 2075), (332, 2122), (332, 2123), (332, 2128), (332, 2139), (332, 2151),
  (332, 2152), (332, 2159), (332, 2170), (332, 2176), (332, 2186), (333, 1985),
  (334, 1356), (334, 1378), (334, 1893), (334, 2173), (335, 2172), (340, 1890),
  (340, 2148), (340, 2168), (342, 758), (342, 771), (342, 1087), (342, 1397),
  (342, 1566), (342, 1864), (342, 2163), (343, 746), (343, 780), (343, 960),
  (343, 1116), (343, 1259), (343, 1406), (343, 1464), (343, 1512), (343, 1528),
  (343, 1535), (343, 1633), (343, 1634), (343, 1650)]

private def chunk19 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 659, 0, 1751, 343, 2064, 1651, K.i_33_659, K.i_33_0, K.o_33_1751, by decide⟩,
    ⟨33, 659, 0, 1749, 343, 2065, 1652, K.i_33_659, K.i_33_0, K.o_33_1749, by decide⟩,
    ⟨33, 659, 0, 1743, 343, 2059, 1673, K.i_33_659, K.i_33_0, K.o_33_1743, by decide⟩,
    ⟨33, 659, 0, 1767, 343, 2083, 1697, K.i_33_659, K.i_33_0, K.o_33_1767, by decide⟩,
    ⟨33, 659, 0, 2105, 343, 1689, 1762, K.i_33_659, K.i_33_0, K.o_33_2105, by decide⟩,
    ⟨33, 659, 0, 2127, 343, 1471, 1787, K.i_33_659, K.i_33_0, K.o_33_2127, by decide⟩,
    ⟨33, 659, 0, 2151, 343, 1495, 1811, K.i_33_659, K.i_33_0, K.o_33_2151, by decide⟩,
    ⟨33, 1535, 0, 343, 343, 1535, 1848, K.i_33_1535, K.i_33_0, K.o_33_343, by decide⟩,
    ⟨33, 1488, 284, 211, 343, 1550, 1863, K.i_33_1488, K.i_33_284, K.o_33_211, by decide⟩,
    ⟨33, 659, 0, 1965, 343, 1552, 1868, K.i_33_659, K.i_33_0, K.o_33_1965, by decide⟩,
    ⟨33, 659, 0, 2001, 343, 1615, 1931, K.i_33_659, K.i_33_0, K.o_33_2001, by decide⟩,
    ⟨33, 659, 0, 1563, 343, 1879, 1952, K.i_33_659, K.i_33_0, K.o_33_1563, by decide⟩,
    ⟨33, 659, 0, 1589, 343, 1902, 1975, K.i_33_659, K.i_33_0, K.o_33_1589, by decide⟩,
    ⟨33, 659, 0, 1587, 343, 1903, 1976, K.i_33_659, K.i_33_0, K.o_33_1587, by decide⟩,
    ⟨33, 659, 0, 1640, 343, 1710, 2026, K.i_33_659, K.i_33_0, K.o_33_1640, by decide⟩,
    ⟨33, 659, 0, 1632, 343, 1705, 2048, K.i_33_659, K.i_33_0, K.o_33_1632, by decide⟩,
    ⟨33, 659, 0, 1666, 343, 1739, 2052, K.i_33_659, K.i_33_0, K.o_33_1666, by decide⟩,
    ⟨33, 659, 0, 1471, 343, 1787, 2127, K.i_33_659, K.i_33_0, K.o_33_1471, by decide⟩,
    ⟨33, 659, 0, 1470, 343, 1786, 2129, K.i_33_659, K.i_33_0, K.o_33_1470, by decide⟩,
    ⟨33, 659, 0, 1511, 343, 1824, 2140, K.i_33_659, K.i_33_0, K.o_33_1511, by decide⟩,
    ⟨33, 659, 0, 1509, 343, 1825, 2141, K.i_33_659, K.i_33_0, K.o_33_1509, by decide⟩,
    ⟨33, 1488, 652, 23, 343, 1811, 2151, K.i_33_1488, K.i_33_652, K.o_33_23, by decide⟩,
    ⟨33, 659, 0, 1496, 343, 1809, 2152, K.i_33_659, K.i_33_0, K.o_33_1496, by decide⟩,
    ⟨33, 659, 0, 1534, 343, 1850, 2163, K.i_33_659, K.i_33_0, K.o_33_1534, by decide⟩,
    ⟨33, 1535, 652, 23, 343, 1855, 2171, K.i_33_1535, K.i_33_652, K.o_33_23, by decide⟩,
    ⟨33, 659, 0, 1524, 343, 1840, 2183, K.i_33_659, K.i_33_0, K.o_33_1524, by decide⟩,
    ⟨33, 659, 0, 1527, 343, 1843, 2186, K.i_33_659, K.i_33_0, K.o_33_1527, by decide⟩,
    ⟨33, 1488, 172, 243, 344, 1589, 1903, K.i_33_1488, K.i_33_172, K.o_33_243, by decide⟩,
    ⟨33, 1535, 0, 658, 344, 1849, 2163, K.i_33_1535, K.i_33_0, K.o_33_658, by decide⟩,
    ⟨33, 1488, 41, 359, 345, 1477, 1795, K.i_33_1488, K.i_33_41, K.o_33_359, by decide⟩,
    ⟨33, 1535, 659, 3, 346, 1848, 2167, K.i_33_1535, K.i_33_659, K.o_33_3, by decide⟩,
    ⟨33, 1535, 652, 1847, 348, 1415, 764, K.i_33_1535, K.i_33_652, K.o_33_1847, by decide⟩,
    ⟨33, 1535, 659, 1847, 348, 1428, 768, K.i_33_1535, K.i_33_659, K.o_33_1847, by decide⟩,
    ⟨33, 1488, 659, 8, 348, 1831, 2143, K.i_33_1488, K.i_33_659, K.o_33_8, by decide⟩,
    ⟨33, 1488, 0, 660, 348, 1827, 2148, K.i_33_1488, K.i_33_0, K.o_33_660, by decide⟩,
    ⟨33, 1535, 0, 660, 348, 1847, 2168, K.i_33_1535, K.i_33_0, K.o_33_660, by decide⟩,
    ⟨33, 1488, 172, 249, 350, 1589, 1900, K.i_33_1488, K.i_33_172, K.o_33_249, by decide⟩,
    ⟨33, 1535, 284, 1805, 351, 1044, 1314, K.i_33_1535, K.i_33_284, K.o_33_1805, by decide⟩,
    ⟨33, 1535, 0, 2156, 351, 1123, 1393, K.i_33_1535, K.i_33_0, K.o_33_2156, by decide⟩,
    ⟨33, 1488, 41, 662, 351, 1828, 2179, K.i_33_1488, K.i_33_41, K.o_33_662, by decide⟩]

private def labels19 : List (Nat × Nat) := [
  (343, 1651), (343, 1652), (343, 1673), (343, 1697), (343, 1762), (343, 1787),
  (343, 1811), (343, 1848), (343, 1863), (343, 1868), (343, 1931), (343, 1952),
  (343, 1975), (343, 1976), (343, 2026), (343, 2048), (343, 2052), (343, 2127),
  (343, 2129), (343, 2140), (343, 2141), (343, 2151), (343, 2152), (343, 2163),
  (343, 2171), (343, 2183), (343, 2186), (344, 1903), (344, 2163), (345, 1795),
  (346, 2167), (348, 764), (348, 768), (348, 2143), (348, 2148), (348, 2168),
  (350, 1900), (351, 1314), (351, 1393), (351, 2179)]

private def chunk20 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 652, 381, 352, 2126, 1503, K.i_33_1535, K.i_33_652, K.o_33_381, by decide⟩,
    ⟨33, 1488, 172, 281, 352, 1589, 1938, K.i_33_1488, K.i_33_172, K.o_33_281, by decide⟩,
    ⟨33, 1488, 41, 661, 352, 1829, 2178, K.i_33_1488, K.i_33_41, K.o_33_661, by decide⟩,
    ⟨33, 1535, 652, 383, 353, 2124, 1505, K.i_33_1535, K.i_33_652, K.o_33_383, by decide⟩,
    ⟨33, 1535, 652, 30, 353, 1855, 2124, K.i_33_1535, K.i_33_652, K.o_33_30, by decide⟩,
    ⟨33, 1488, 41, 660, 353, 1827, 2180, K.i_33_1488, K.i_33_41, K.o_33_660, by decide⟩,
    ⟨33, 1535, 652, 385, 357, 2131, 1507, K.i_33_1535, K.i_33_652, K.o_33_385, by decide⟩,
    ⟨33, 1535, 284, 179, 357, 1608, 1875, K.i_33_1535, K.i_33_284, K.o_33_179, by decide⟩,
    ⟨33, 1535, 659, 44, 357, 1848, 2115, K.i_33_1535, K.i_33_659, K.o_33_44, by decide⟩,
    ⟨33, 1535, 652, 28, 357, 1855, 2131, K.i_33_1535, K.i_33_652, K.o_33_28, by decide⟩,
    ⟨33, 1488, 284, 2114, 358, 1338, 958, K.i_33_1488, K.i_33_284, K.o_33_2114, by decide⟩,
    ⟨33, 1488, 659, 2114, 358, 741, 1090, K.i_33_1488, K.i_33_659, K.o_33_2114, by decide⟩,
    ⟨33, 1488, 172, 2114, 358, 986, 1332, K.i_33_1488, K.i_33_172, K.o_33_2114, by decide⟩,
    ⟨33, 1488, 0, 2114, 358, 1057, 1406, K.i_33_1488, K.i_33_0, K.o_33_2114, by decide⟩,
    ⟨33, 1535, 652, 384, 358, 2132, 1506, K.i_33_1535, K.i_33_652, K.o_33_384, by decide⟩,
    ⟨33, 1535, 652, 29, 358, 1855, 2132, K.i_33_1535, K.i_33_652, K.o_33_29, by decide⟩,
    ⟨33, 1488, 659, 42, 358, 1831, 2180, K.i_33_1488, K.i_33_659, K.o_33_42, by decide⟩,
    ⟨33, 1535, 652, 1801, 359, 1415, 799, K.i_33_1535, K.i_33_652, K.o_33_1801, by decide⟩,
    ⟨33, 1535, 659, 1801, 359, 1428, 806, K.i_33_1535, K.i_33_659, K.o_33_1801, by decide⟩,
    ⟨33, 1535, 0, 1801, 359, 772, 1119, K.i_33_1535, K.i_33_0, K.o_33_1801, by decide⟩,
    ⟨33, 1535, 284, 1801, 359, 1044, 1322, K.i_33_1535, K.i_33_284, K.o_33_1801, by decide⟩,
    ⟨33, 1535, 0, 359, 359, 1535, 1801, K.i_33_1535, K.i_33_0, K.o_33_359, by decide⟩,
    ⟨33, 1488, 0, 706, 359, 1838, 2113, K.i_33_1488, K.i_33_0, K.o_33_706, by decide⟩,
    ⟨33, 1535, 652, 27, 359, 1855, 2130, K.i_33_1535, K.i_33_652, K.o_33_27, by decide⟩,
    ⟨33, 1535, 659, 1784, 366, 1428, 786, K.i_33_1535, K.i_33_659, K.o_33_1784, by decide⟩,
    ⟨33, 1488, 659, 383, 366, 2161, 1474, K.i_33_1488, K.i_33_659, K.o_33_383, by decide⟩,
    ⟨591, 2145, 365, 8, 366, 2149, 1534, K.i_591_2145, K.i_591_365, K.o_591_8, by decide⟩,
    ⟨33, 1535, 659, 1782, 367, 1428, 787, K.i_33_1535, K.i_33_659, K.o_33_1782, by decide⟩,
    ⟨33, 1535, 659, 51, 367, 1848, 2125, K.i_33_1535, K.i_33_659, K.o_33_51, by decide⟩,
    ⟨33, 1488, 652, 38, 367, 1811, 2175, K.i_33_1488, K.i_33_652, K.o_33_38, by decide⟩,
    ⟨33, 1488, 172, 1847, 368, 961, 993, K.i_33_1488, K.i_33_172, K.o_33_1847, by decide⟩,
    ⟨33, 1488, 284, 1847, 368, 983, 1348, K.i_33_1488, K.i_33_284, K.o_33_1847, by decide⟩,
    ⟨33, 1488, 652, 404, 368, 2176, 1479, K.i_33_1488, K.i_33_652, K.o_33_404, by decide⟩,
    ⟨33, 1488, 284, 168, 368, 1572, 1931, K.i_33_1488, K.i_33_284, K.o_33_168, by decide⟩,
    ⟨33, 1488, 41, 654, 368, 1815, 2174, K.i_33_1488, K.i_33_41, K.o_33_654, by decide⟩,
    ⟨33, 652, 49, 1079, 369, 1399, 769, K.i_33_652, K.i_33_49, K.o_33_1079, by decide⟩,
    ⟨33, 652, 49, 1059, 369, 1382, 779, K.i_33_652, K.i_33_49, K.o_33_1059, by decide⟩,
    ⟨33, 652, 49, 1183, 369, 1260, 873, K.i_33_652, K.i_33_49, K.o_33_1183, by decide⟩,
    ⟨33, 652, 49, 1033, 369, 1353, 912, K.i_33_652, K.i_33_49, K.o_33_1033, by decide⟩,
    ⟨33, 652, 49, 1003, 369, 1323, 963, K.i_33_652, K.i_33_49, K.o_33_1003, by decide⟩]

private def labels20 : List (Nat × Nat) := [
  (352, 1503), (352, 1938), (352, 2178), (353, 1505), (353, 2124), (353, 2180),
  (357, 1507), (357, 1875), (357, 2115), (357, 2131), (358, 958), (358, 1090),
  (358, 1332), (358, 1406), (358, 1506), (358, 2132), (358, 2180), (359, 799),
  (359, 806), (359, 1119), (359, 1322), (359, 1801), (359, 2113), (359, 2130),
  (366, 786), (366, 1474), (366, 1534), (367, 787), (367, 2125), (367, 2175),
  (368, 993), (368, 1348), (368, 1479), (368, 1931), (368, 2174), (369, 769),
  (369, 779), (369, 873), (369, 912), (369, 963)]

private def chunk21 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 49, 841, 369, 1161, 1287, K.i_33_652, K.i_33_49, K.o_33_841, by decide⟩,
    ⟨33, 652, 49, 842, 369, 1162, 1288, K.i_33_652, K.i_33_49, K.o_33_842, by decide⟩,
    ⟨33, 652, 49, 843, 369, 1166, 1292, K.i_33_652, K.i_33_49, K.o_33_843, by decide⟩,
    ⟨33, 652, 49, 946, 369, 1032, 1320, K.i_33_652, K.i_33_49, K.o_33_946, by decide⟩,
    ⟨33, 652, 49, 800, 369, 1120, 1381, K.i_33_652, K.i_33_49, K.o_33_800, by decide⟩,
    ⟨33, 652, 49, 805, 369, 1125, 1386, K.i_33_652, K.i_33_49, K.o_33_805, by decide⟩,
    ⟨33, 652, 49, 791, 369, 1111, 1399, K.i_33_652, K.i_33_49, K.o_33_791, by decide⟩,
    ⟨33, 652, 49, 748, 369, 1077, 1419, K.i_33_652, K.i_33_49, K.o_33_748, by decide⟩,
    ⟨33, 652, 49, 735, 369, 1058, 1427, K.i_33_652, K.i_33_49, K.o_33_735, by decide⟩,
    ⟨33, 652, 49, 763, 369, 1083, 1452, K.i_33_652, K.i_33_49, K.o_33_763, by decide⟩,
    ⟨33, 652, 49, 1789, 369, 2109, 1506, K.i_33_652, K.i_33_49, K.o_33_1789, by decide⟩,
    ⟨33, 652, 49, 1767, 369, 2090, 1622, K.i_33_652, K.i_33_49, K.o_33_1767, by decide⟩,
    ⟨33, 652, 49, 1777, 369, 2097, 1629, K.i_33_652, K.i_33_49, K.o_33_1777, by decide⟩,
    ⟨33, 652, 49, 1776, 369, 2099, 1631, K.i_33_652, K.i_33_49, K.o_33_1776, by decide⟩,
    ⟨33, 652, 49, 1706, 369, 2026, 1666, K.i_33_652, K.i_33_49, K.o_33_1706, by decide⟩,
    ⟨33, 652, 49, 1704, 369, 2027, 1667, K.i_33_652, K.i_33_49, K.o_33_1704, by decide⟩,
    ⟨33, 652, 49, 1743, 369, 2066, 1679, K.i_33_652, K.i_33_49, K.o_33_1743, by decide⟩,
    ⟨33, 652, 49, 2105, 369, 1696, 1714, K.i_33_652, K.i_33_49, K.o_33_2105, by decide⟩,
    ⟨33, 652, 49, 2032, 369, 1623, 1749, K.i_33_652, K.i_33_49, K.o_33_2032, by decide⟩,
    ⟨33, 652, 49, 2171, 369, 1528, 1789, K.i_33_652, K.i_33_49, K.o_33_2171, by decide⟩,
    ⟨33, 652, 49, 2128, 369, 1476, 1818, K.i_33_652, K.i_33_49, K.o_33_2128, by decide⟩,
    ⟨33, 1488, 41, 383, 369, 1477, 1819, K.i_33_1488, K.i_33_41, K.o_33_383, by decide⟩,
    ⟨33, 652, 49, 2127, 369, 1478, 1820, K.i_33_652, K.i_33_49, K.o_33_2127, by decide⟩,
    ⟨33, 652, 49, 2156, 369, 1504, 1846, K.i_33_652, K.i_33_49, K.o_33_2156, by decide⟩,
    ⟨33, 652, 49, 2001, 369, 1595, 1883, K.i_33_652, K.i_33_49, K.o_33_2001, by decide⟩,
    ⟨33, 652, 49, 1563, 369, 1886, 1985, K.i_33_652, K.i_33_49, K.o_33_1563, by decide⟩,
    ⟨33, 652, 49, 1569, 369, 1892, 2018, K.i_33_652, K.i_33_49, K.o_33_1569, by decide⟩,
    ⟨33, 652, 49, 1632, 369, 1712, 2054, K.i_33_652, K.i_33_49, K.o_33_1632, by decide⟩,
    ⟨33, 652, 49, 1640, 369, 1726, 2068, K.i_33_652, K.i_33_49, K.o_33_1640, by decide⟩,
    ⟨33, 652, 49, 1666, 369, 1752, 2094, K.i_33_652, K.i_33_49, K.o_33_1666, by decide⟩,
    ⟨33, 1535, 659, 29, 369, 1848, 2109, K.i_33_1535, K.i_33_659, K.o_33_29, by decide⟩,
    ⟨33, 652, 49, 1527, 369, 1850, 2111, K.i_33_652, K.i_33_49, K.o_33_1527, by decide⟩,
    ⟨33, 652, 49, 1470, 369, 1793, 2135, K.i_33_652, K.i_33_49, K.o_33_1470, by decide⟩,
    ⟨33, 652, 49, 1481, 369, 1801, 2143, K.i_33_652, K.i_33_49, K.o_33_1481, by decide⟩,
    ⟨33, 652, 49, 1476, 369, 1808, 2150, K.i_33_652, K.i_33_49, K.o_33_1476, by decide⟩,
    ⟨33, 652, 49, 1496, 369, 1825, 2167, K.i_33_652, K.i_33_49, K.o_33_1496, by decide⟩,
    ⟨33, 1488, 41, 381, 370, 1477, 1820, K.i_33_1488, K.i_33_41, K.o_33_381, by decide⟩,
    ⟨33, 1488, 284, 2119, 371, 1324, 963, K.i_33_1488, K.i_33_284, K.o_33_2119, by decide⟩,
    ⟨33, 1488, 41, 2119, 371, 1081, 1449, K.i_33_1488, K.i_33_41, K.o_33_2119, by decide⟩,
    ⟨33, 1535, 659, 28, 371, 1848, 2111, K.i_33_1535, K.i_33_659, K.o_33_28, by decide⟩]

private def labels21 : List (Nat × Nat) := [
  (369, 1287), (369, 1288), (369, 1292), (369, 1320), (369, 1381), (369, 1386),
  (369, 1399), (369, 1419), (369, 1427), (369, 1452), (369, 1506), (369, 1622),
  (369, 1629), (369, 1631), (369, 1666), (369, 1667), (369, 1679), (369, 1714),
  (369, 1749), (369, 1789), (369, 1818), (369, 1819), (369, 1820), (369, 1846),
  (369, 1883), (369, 1985), (369, 2018), (369, 2054), (369, 2068), (369, 2094),
  (369, 2109), (369, 2111), (369, 2135), (369, 2143), (369, 2150), (369, 2167),
  (370, 1820), (371, 963), (371, 1449), (371, 2111)]

private def chunk22 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 659, 404, 372, 2176, 1459, K.i_33_1488, K.i_33_659, K.o_33_404, by decide⟩,
    ⟨33, 1488, 284, 629, 372, 1963, 1579, K.i_33_1488, K.i_33_284, K.o_33_629, by decide⟩,
    ⟨33, 1535, 284, 629, 372, 1980, 1596, K.i_33_1535, K.i_33_284, K.o_33_629, by decide⟩,
    ⟨33, 1535, 0, 717, 372, 1799, 2135, K.i_33_1535, K.i_33_0, K.o_33_717, by decide⟩,
    ⟨33, 1488, 172, 275, 373, 1589, 1932, K.i_33_1488, K.i_33_172, K.o_33_275, by decide⟩,
    ⟨33, 1535, 659, 30, 373, 1848, 2113, K.i_33_1535, K.i_33_659, K.o_33_30, by decide⟩,
    ⟨33, 1535, 659, 402, 374, 2114, 1504, K.i_33_1535, K.i_33_659, K.o_33_402, by decide⟩,
    ⟨33, 1488, 652, 51, 374, 1811, 2182, K.i_33_1488, K.i_33_652, K.o_33_51, by decide⟩,
    ⟨33, 1488, 41, 674, 375, 1825, 2164, K.i_33_1488, K.i_33_41, K.o_33_674, by decide⟩,
    ⟨33, 1488, 284, 621, 376, 1963, 1583, K.i_33_1488, K.i_33_284, K.o_33_621, by decide⟩,
    ⟨33, 1535, 284, 621, 376, 1980, 1600, K.i_33_1535, K.i_33_284, K.o_33_621, by decide⟩,
    ⟨33, 1535, 0, 716, 376, 1791, 2140, K.i_33_1535, K.i_33_0, K.o_33_716, by decide⟩,
    ⟨33, 1488, 652, 395, 377, 2185, 1470, K.i_33_1488, K.i_33_652, K.o_33_395, by decide⟩,
    ⟨33, 1488, 172, 644, 377, 1927, 1950, K.i_33_1488, K.i_33_172, K.o_33_644, by decide⟩,
    ⟨33, 1535, 652, 355, 378, 2152, 1477, K.i_33_1535, K.i_33_652, K.o_33_355, by decide⟩,
    ⟨33, 1488, 284, 581, 378, 1963, 1612, K.i_33_1488, K.i_33_284, K.o_33_581, by decide⟩,
    ⟨33, 1488, 284, 230, 378, 1612, 1909, K.i_33_1488, K.i_33_284, K.o_33_230, by decide⟩,
    ⟨33, 1535, 284, 230, 378, 1548, 1926, K.i_33_1535, K.i_33_284, K.o_33_230, by decide⟩,
    ⟨33, 1488, 41, 716, 378, 1855, 2152, K.i_33_1488, K.i_33_41, K.o_33_716, by decide⟩,
    ⟨33, 1488, 0, 675, 378, 1785, 2163, K.i_33_1488, K.i_33_0, K.o_33_675, by decide⟩,
    ⟨33, 1535, 284, 2128, 379, 1342, 911, K.i_33_1535, K.i_33_284, K.o_33_2128, by decide⟩,
    ⟨33, 1535, 652, 2128, 379, 738, 1117, K.i_33_1535, K.i_33_652, K.o_33_2128, by decide⟩,
    ⟨33, 1535, 0, 2128, 379, 1070, 1446, K.i_33_1535, K.i_33_0, K.o_33_2128, by decide⟩,
    ⟨33, 1535, 652, 354, 379, 2153, 1476, K.i_33_1535, K.i_33_652, K.o_33_354, by decide⟩,
    ⟨33, 1488, 652, 354, 379, 2106, 1513, K.i_33_1488, K.i_33_652, K.o_33_354, by decide⟩,
    ⟨33, 1488, 0, 379, 379, 1488, 1786, K.i_33_1488, K.i_33_0, K.o_33_379, by decide⟩,
    ⟨33, 1535, 0, 379, 379, 1535, 1830, K.i_33_1535, K.i_33_0, K.o_33_379, by decide⟩,
    ⟨33, 1488, 172, 308, 379, 1589, 1884, K.i_33_1488, K.i_33_172, K.o_33_308, by decide⟩,
    ⟨33, 1535, 0, 677, 379, 1830, 2128, K.i_33_1535, K.i_33_0, K.o_33_677, by decide⟩,
    ⟨33, 1488, 0, 677, 379, 1786, 2165, K.i_33_1488, K.i_33_0, K.o_33_677, by decide⟩,
    ⟨33, 1535, 284, 2127, 380, 1343, 910, K.i_33_1535, K.i_33_284, K.o_33_2127, by decide⟩,
    ⟨33, 1535, 652, 2127, 380, 739, 1116, K.i_33_1535, K.i_33_652, K.o_33_2127, by decide⟩,
    ⟨33, 1488, 284, 228, 380, 1611, 1910, K.i_33_1488, K.i_33_284, K.o_33_228, by decide⟩,
    ⟨33, 1535, 284, 228, 380, 1550, 1927, K.i_33_1535, K.i_33_284, K.o_33_228, by decide⟩,
    ⟨33, 1488, 659, 64, 380, 1831, 2127, K.i_33_1488, K.i_33_659, K.o_33_64, by decide⟩,
    ⟨33, 1535, 652, 57, 380, 1855, 2151, K.i_33_1535, K.i_33_652, K.o_33_57, by decide⟩,
    ⟨33, 1488, 0, 676, 380, 1787, 2164, K.i_33_1488, K.i_33_0, K.o_33_676, by decide⟩,
    ⟨33, 1488, 172, 1788, 381, 961, 1009, K.i_33_1488, K.i_33_172, K.o_33_1788, by decide⟩,
    ⟨33, 1488, 284, 1788, 381, 983, 1364, K.i_33_1488, K.i_33_284, K.o_33_1788, by decide⟩,
    ⟨33, 1535, 0, 381, 381, 1535, 1835, K.i_33_1535, K.i_33_0, K.o_33_381, by decide⟩]

private def labels22 : List (Nat × Nat) := [
  (372, 1459), (372, 1579), (372, 1596), (372, 2135), (373, 1932), (373, 2113),
  (374, 1504), (374, 2182), (375, 2164), (376, 1583), (376, 1600), (376, 2140),
  (377, 1470), (377, 1950), (378, 1477), (378, 1612), (378, 1909), (378, 1926),
  (378, 2152), (378, 2163), (379, 911), (379, 1117), (379, 1446), (379, 1476),
  (379, 1513), (379, 1786), (379, 1830), (379, 1884), (379, 2128), (379, 2165),
  (380, 910), (380, 1116), (380, 1910), (380, 1927), (380, 2127), (380, 2151),
  (380, 2164), (381, 1009), (381, 1364), (381, 1835)]

private def chunk23 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 659, 68, 381, 1831, 2131, K.i_33_1488, K.i_33_659, K.o_33_68, by decide⟩,
    ⟨33, 1488, 652, 1789, 382, 1432, 761, K.i_33_1488, K.i_33_652, K.o_33_1789, by decide⟩,
    ⟨33, 1488, 172, 1789, 382, 961, 1010, K.i_33_1488, K.i_33_172, K.o_33_1789, by decide⟩,
    ⟨33, 1488, 0, 1789, 382, 789, 1081, K.i_33_1488, K.i_33_0, K.o_33_1789, by decide⟩,
    ⟨33, 1488, 284, 1789, 382, 983, 1362, K.i_33_1488, K.i_33_284, K.o_33_1789, by decide⟩,
    ⟨33, 1488, 284, 226, 382, 1616, 1914, K.i_33_1488, K.i_33_284, K.o_33_226, by decide⟩,
    ⟨33, 1535, 284, 226, 382, 1552, 1934, K.i_33_1535, K.i_33_284, K.o_33_226, by decide⟩,
    ⟨33, 1488, 0, 383, 383, 1488, 1790, K.i_33_1488, K.i_33_0, K.o_33_383, by decide⟩,
    ⟨33, 1488, 652, 1782, 384, 1432, 763, K.i_33_1488, K.i_33_652, K.o_33_1782, by decide⟩,
    ⟨33, 1488, 172, 1782, 384, 961, 1012, K.i_33_1488, K.i_33_172, K.o_33_1782, by decide⟩,
    ⟨33, 1488, 0, 384, 384, 1488, 1782, K.i_33_1488, K.i_33_0, K.o_33_384, by decide⟩,
    ⟨33, 1535, 0, 384, 384, 1535, 1829, K.i_33_1535, K.i_33_0, K.o_33_384, by decide⟩,
    ⟨33, 1535, 0, 678, 384, 1829, 2132, K.i_33_1535, K.i_33_0, K.o_33_678, by decide⟩,
    ⟨33, 1488, 0, 678, 384, 1782, 2166, K.i_33_1488, K.i_33_0, K.o_33_678, by decide⟩,
    ⟨33, 1488, 652, 1783, 385, 1432, 764, K.i_33_1488, K.i_33_652, K.o_33_1783, by decide⟩,
    ⟨33, 1488, 659, 1783, 385, 1448, 768, K.i_33_1488, K.i_33_659, K.o_33_1783, by decide⟩,
    ⟨33, 1488, 172, 1783, 385, 961, 1013, K.i_33_1488, K.i_33_172, K.o_33_1783, by decide⟩,
    ⟨33, 1535, 0, 385, 385, 1535, 1827, K.i_33_1535, K.i_33_0, K.o_33_385, by decide⟩,
    ⟨33, 1488, 652, 1784, 386, 1432, 762, K.i_33_1488, K.i_33_652, K.o_33_1784, by decide⟩,
    ⟨33, 1488, 659, 1784, 386, 1448, 769, K.i_33_1488, K.i_33_659, K.o_33_1784, by decide⟩,
    ⟨33, 1488, 172, 1784, 386, 961, 1011, K.i_33_1488, K.i_33_172, K.o_33_1784, by decide⟩,
    ⟨33, 1535, 652, 359, 386, 2157, 1481, K.i_33_1535, K.i_33_652, K.o_33_359, by decide⟩,
    ⟨33, 1488, 659, 363, 386, 2124, 1538, K.i_33_1488, K.i_33_659, K.o_33_363, by decide⟩,
    ⟨33, 1488, 172, 608, 386, 1882, 2022, K.i_33_1488, K.i_33_172, K.o_33_608, by decide⟩,
    ⟨33, 1535, 0, 679, 386, 1828, 2130, K.i_33_1535, K.i_33_0, K.o_33_679, by decide⟩,
    ⟨33, 1488, 0, 679, 386, 1784, 2167, K.i_33_1488, K.i_33_0, K.o_33_679, by decide⟩,
    ⟨33, 1488, 659, 74, 387, 1831, 2110, K.i_33_1488, K.i_33_659, K.o_33_74, by decide⟩,
    ⟨33, 1488, 652, 67, 387, 1811, 2117, K.i_33_1488, K.i_33_652, K.o_33_67, by decide⟩,
    ⟨33, 1535, 284, 2119, 388, 1324, 902, K.i_33_1535, K.i_33_284, K.o_33_2119, by decide⟩,
    ⟨33, 1535, 0, 2119, 388, 1079, 1437, K.i_33_1535, K.i_33_0, K.o_33_2119, by decide⟩,
    ⟨33, 1488, 652, 68, 388, 1811, 2115, K.i_33_1488, K.i_33_652, K.o_33_68, by decide⟩,
    ⟨33, 1488, 41, 706, 388, 1838, 2142, K.i_33_1488, K.i_33_41, K.o_33_706, by decide⟩,
    ⟨33, 1535, 659, 359, 390, 2157, 1458, K.i_33_1535, K.i_33_659, K.o_33_359, by decide⟩,
    ⟨33, 1488, 659, 359, 390, 2113, 1522, K.i_33_1488, K.i_33_659, K.o_33_359, by decide⟩,
    ⟨33, 1488, 284, 2179, 392, 1372, 924, K.i_33_1488, K.i_33_284, K.o_33_2179, by decide⟩,
    ⟨33, 1535, 659, 355, 394, 2152, 1466, K.i_33_1535, K.i_33_659, K.o_33_355, by decide⟩,
    ⟨33, 1535, 284, 585, 394, 1980, 1564, K.i_33_1535, K.i_33_284, K.o_33_585, by decide⟩,
    ⟨33, 1488, 284, 585, 394, 1963, 1601, K.i_33_1488, K.i_33_284, K.o_33_585, by decide⟩,
    ⟨33, 1488, 172, 323, 394, 1589, 1863, K.i_33_1488, K.i_33_172, K.o_33_323, by decide⟩,
    ⟨33, 1535, 659, 78, 394, 1848, 2152, K.i_33_1535, K.i_33_659, K.o_33_78, by decide⟩]

private def labels23 : List (Nat × Nat) := [
  (381, 2131), (382, 761), (382, 1010), (382, 1081), (382, 1362), (382, 1914),
  (382, 1934), (383, 1790), (384, 763), (384, 1012), (384, 1782), (384, 1829),
  (384, 2132), (384, 2166), (385, 764), (385, 768), (385, 1013), (385, 1827),
  (386, 762), (386, 769), (386, 1011), (386, 1481), (386, 1538), (386, 2022),
  (386, 2130), (386, 2167), (387, 2110), (387, 2117), (388, 902), (388, 1437),
  (388, 2115), (388, 2142), (390, 1458), (390, 1522), (392, 924), (394, 1466),
  (394, 1564), (394, 1601), (394, 1863), (394, 2152)]

private def chunk24 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 0, 395, 395, 1535, 1810, K.i_33_1535, K.i_33_0, K.o_33_395, by decide⟩,
    ⟨33, 1488, 659, 79, 395, 1831, 2106, K.i_33_1488, K.i_33_659, K.o_33_79, by decide⟩,
    ⟨33, 1488, 652, 363, 397, 2124, 1522, K.i_33_1488, K.i_33_652, K.o_33_363, by decide⟩,
    ⟨33, 1488, 172, 1805, 398, 961, 1005, K.i_33_1488, K.i_33_172, K.o_33_1805, by decide⟩,
    ⟨33, 1488, 284, 237, 398, 1602, 1892, K.i_33_1488, K.i_33_284, K.o_33_237, by decide⟩,
    ⟨578, 886, 16, 1220, 398, 1715, 2083, K.i_578_886, K.i_578_16, K.o_578_1220, by decide⟩,
    ⟨578, 886, 0, 1220, 398, 1708, 2103, K.i_578_886, K.i_578_0, K.o_578_1220, by decide⟩,
    ⟨33, 1488, 652, 75, 398, 1811, 2125, K.i_33_1488, K.i_33_652, K.o_33_75, by decide⟩,
    ⟨33, 1488, 0, 399, 399, 1488, 1806, K.i_33_1488, K.i_33_0, K.o_33_399, by decide⟩,
    ⟨33, 1488, 652, 79, 399, 1811, 2129, K.i_33_1488, K.i_33_652, K.o_33_79, by decide⟩,
    ⟨33, 1488, 41, 722, 399, 1849, 2140, K.i_33_1488, K.i_33_41, K.o_33_722, by decide⟩,
    ⟨33, 1488, 659, 1807, 400, 1448, 756, K.i_33_1488, K.i_33_659, K.o_33_1807, by decide⟩,
    ⟨33, 1488, 652, 1807, 400, 1432, 779, K.i_33_1488, K.i_33_652, K.o_33_1807, by decide⟩,
    ⟨33, 1488, 284, 2171, 400, 1353, 943, K.i_33_1488, K.i_33_284, K.o_33_2171, by decide⟩,
    ⟨33, 1488, 172, 1807, 400, 961, 1001, K.i_33_1488, K.i_33_172, K.o_33_1807, by decide⟩,
    ⟨33, 1488, 652, 2171, 400, 779, 1068, K.i_33_1488, K.i_33_652, K.o_33_2171, by decide⟩,
    ⟨33, 1488, 0, 1807, 400, 789, 1099, K.i_33_1488, K.i_33_0, K.o_33_1807, by decide⟩,
    ⟨33, 1488, 0, 2171, 400, 1099, 1391, K.i_33_1488, K.i_33_0, K.o_33_2171, by decide⟩,
    ⟨33, 1488, 41, 2171, 400, 1110, 1429, K.i_33_1488, K.i_33_41, K.o_33_2171, by decide⟩,
    ⟨33, 1488, 659, 57, 400, 1831, 2123, K.i_33_1488, K.i_33_659, K.o_33_57, by decide⟩,
    ⟨33, 1488, 652, 80, 400, 1811, 2127, K.i_33_1488, K.i_33_652, K.o_33_80, by decide⟩,
    ⟨33, 1535, 659, 57, 400, 1848, 2140, K.i_33_1535, K.i_33_659, K.o_33_57, by decide⟩,
    ⟨33, 1535, 652, 80, 400, 1855, 2147, K.i_33_1535, K.i_33_652, K.o_33_80, by decide⟩,
    ⟨33, 1488, 652, 78, 401, 1811, 2128, K.i_33_1488, K.i_33_652, K.o_33_78, by decide⟩,
    ⟨33, 1488, 41, 720, 401, 1848, 2141, K.i_33_1488, K.i_33_41, K.o_33_720, by decide⟩,
    ⟨33, 1535, 0, 2114, 402, 1057, 1450, K.i_33_1535, K.i_33_0, K.o_33_2114, by decide⟩,
    ⟨33, 1488, 0, 402, 402, 1488, 1800, K.i_33_1488, K.i_33_0, K.o_33_402, by decide⟩,
    ⟨33, 1488, 659, 1801, 403, 1448, 759, K.i_33_1488, K.i_33_659, K.o_33_1801, by decide⟩,
    ⟨33, 1488, 652, 1801, 403, 1432, 782, K.i_33_1488, K.i_33_652, K.o_33_1801, by decide⟩,
    ⟨33, 1488, 172, 1801, 403, 961, 1004, K.i_33_1488, K.i_33_172, K.o_33_1801, by decide⟩,
    ⟨33, 1535, 0, 403, 403, 1535, 1818, K.i_33_1535, K.i_33_0, K.o_33_403, by decide⟩,
    ⟨33, 1535, 284, 568, 404, 1980, 1547, K.i_33_1535, K.i_33_284, K.o_33_568, by decide⟩,
    ⟨33, 1488, 284, 568, 404, 1963, 1608, K.i_33_1488, K.i_33_284, K.o_33_568, by decide⟩,
    ⟨33, 1535, 0, 404, 404, 1535, 1819, K.i_33_1535, K.i_33_0, K.o_33_404, by decide⟩,
    ⟨33, 1488, 284, 692, 408, 1963, 1642, K.i_33_1488, K.i_33_284, K.o_33_692, by decide⟩,
    ⟨33, 1535, 284, 692, 408, 1980, 1659, K.i_33_1535, K.i_33_284, K.o_33_692, by decide⟩,
    ⟨33, 1488, 284, 119, 408, 1642, 1807, K.i_33_1488, K.i_33_284, K.o_33_119, by decide⟩,
    ⟨33, 1535, 284, 119, 408, 1659, 1824, K.i_33_1535, K.i_33_284, K.o_33_119, by decide⟩,
    ⟨33, 1488, 659, 95, 408, 1831, 1996, K.i_33_1488, K.i_33_659, K.o_33_95, by decide⟩,
    ⟨33, 1535, 659, 95, 408, 1848, 2013, K.i_33_1535, K.i_33_659, K.o_33_95, by decide⟩]

private def labels24 : List (Nat × Nat) := [
  (395, 1810), (395, 2106), (397, 1522), (398, 1005), (398, 1892), (398, 2083),
  (398, 2103), (398, 2125), (399, 1806), (399, 2129), (399, 2140), (400, 756),
  (400, 779), (400, 943), (400, 1001), (400, 1068), (400, 1099), (400, 1391),
  (400, 1429), (400, 2123), (400, 2127), (400, 2140), (400, 2147), (401, 2128),
  (401, 2141), (402, 1450), (402, 1800), (403, 759), (403, 782), (403, 1004),
  (403, 1818), (404, 1547), (404, 1608), (404, 1819), (408, 1642), (408, 1659),
  (408, 1807), (408, 1824), (408, 1996), (408, 2013)]

private def chunk25 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 652, 243, 409, 1974, 1654, K.i_33_1488, K.i_33_652, K.o_33_243, by decide⟩,
    ⟨33, 1488, 284, 118, 409, 1643, 1806, K.i_33_1488, K.i_33_284, K.o_33_118, by decide⟩,
    ⟨33, 1488, 652, 89, 409, 1811, 1974, K.i_33_1488, K.i_33_652, K.o_33_89, by decide⟩,
    ⟨33, 1488, 172, 336, 410, 1589, 1753, K.i_33_1488, K.i_33_172, K.o_33_336, by decide⟩,
    ⟨33, 1488, 0, 410, 410, 1488, 1898, K.i_33_1488, K.i_33_0, K.o_33_410, by decide⟩,
    ⟨33, 1488, 41, 603, 410, 1884, 2051, K.i_33_1488, K.i_33_41, K.o_33_603, by decide⟩,
    ⟨33, 1535, 652, 2105, 411, 854, 1013, K.i_33_1535, K.i_33_652, K.o_33_2105, by decide⟩,
    ⟨33, 1535, 659, 2105, 411, 858, 1017, K.i_33_1535, K.i_33_659, K.o_33_2105, by decide⟩,
    ⟨33, 1488, 652, 249, 412, 1977, 1651, K.i_33_1488, K.i_33_652, K.o_33_249, by decide⟩,
    ⟨33, 1488, 659, 256, 412, 1991, 1671, K.i_33_1488, K.i_33_659, K.o_33_256, by decide⟩,
    ⟨33, 1535, 659, 256, 412, 2008, 1691, K.i_33_1535, K.i_33_659, K.o_33_256, by decide⟩,
    ⟨33, 1535, 652, 249, 412, 2024, 1695, K.i_33_1535, K.i_33_652, K.o_33_249, by decide⟩,
    ⟨33, 1535, 652, 83, 412, 1855, 2024, K.i_33_1535, K.i_33_652, K.o_33_83, by decide⟩,
    ⟨33, 1488, 284, 685, 413, 1963, 1644, K.i_33_1488, K.i_33_284, K.o_33_685, by decide⟩,
    ⟨33, 1488, 0, 414, 414, 1488, 1902, K.i_33_1488, K.i_33_0, K.o_33_414, by decide⟩,
    ⟨33, 1535, 0, 414, 414, 1535, 1922, K.i_33_1535, K.i_33_0, K.o_33_414, by decide⟩,
    ⟨33, 1535, 659, 101, 414, 1848, 2019, K.i_33_1535, K.i_33_659, K.o_33_101, by decide⟩,
    ⟨33, 1535, 0, 585, 414, 1922, 2093, K.i_33_1535, K.i_33_0, K.o_33_585, by decide⟩,
    ⟨33, 1488, 659, 1903, 415, 1448, 888, K.i_33_1488, K.i_33_659, K.o_33_1903, by decide⟩,
    ⟨33, 1488, 172, 1903, 415, 961, 1133, K.i_33_1488, K.i_33_172, K.o_33_1903, by decide⟩,
    ⟨33, 1488, 41, 1903, 415, 740, 1152, K.i_33_1488, K.i_33_41, K.o_33_1903, by decide⟩,
    ⟨33, 1488, 41, 453, 415, 1477, 1865, K.i_33_1488, K.i_33_41, K.o_33_453, by decide⟩,
    ⟨33, 1488, 652, 95, 415, 1811, 1980, K.i_33_1488, K.i_33_652, K.o_33_95, by decide⟩,
    ⟨33, 1535, 652, 95, 415, 1855, 2000, K.i_33_1535, K.i_33_652, K.o_33_95, by decide⟩,
    ⟨33, 1488, 172, 486, 415, 1731, 2146, K.i_33_1488, K.i_33_172, K.o_33_486, by decide⟩,
    ⟨33, 1488, 659, 243, 416, 1974, 1661, K.i_33_1488, K.i_33_659, K.o_33_243, by decide⟩,
    ⟨33, 1535, 659, 243, 416, 2021, 1678, K.i_33_1535, K.i_33_659, K.o_33_243, by decide⟩,
    ⟨33, 1488, 41, 454, 416, 1477, 1863, K.i_33_1488, K.i_33_41, K.o_33_454, by decide⟩,
    ⟨33, 1488, 172, 493, 417, 1736, 2144, K.i_33_1488, K.i_33_172, K.o_33_493, by decide⟩,
    ⟨33, 1488, 659, 249, 419, 1977, 1658, K.i_33_1488, K.i_33_659, K.o_33_249, by decide⟩,
    ⟨33, 1488, 652, 263, 419, 1984, 1671, K.i_33_1488, K.i_33_652, K.o_33_263, by decide⟩,
    ⟨33, 1535, 659, 249, 419, 2024, 1675, K.i_33_1535, K.i_33_659, K.o_33_249, by decide⟩,
    ⟨33, 1535, 652, 263, 419, 2001, 1691, K.i_33_1535, K.i_33_652, K.o_33_263, by decide⟩,
    ⟨33, 1535, 284, 2096, 420, 1437, 876, K.i_33_1535, K.i_33_284, K.o_33_2096, by decide⟩,
    ⟨33, 1535, 652, 2096, 420, 863, 1004, K.i_33_1535, K.i_33_652, K.o_33_2096, by decide⟩,
    ⟨33, 1535, 659, 2096, 420, 840, 1008, K.i_33_1535, K.i_33_659, K.o_33_2096, by decide⟩,
    ⟨33, 1535, 0, 2096, 420, 1183, 1324, K.i_33_1535, K.i_33_0, K.o_33_2096, by decide⟩,
    ⟨33, 1488, 172, 489, 421, 1728, 2149, K.i_33_1488, K.i_33_172, K.o_33_489, by decide⟩,
    ⟨33, 1488, 652, 269, 422, 1987, 1668, K.i_33_1488, K.i_33_652, K.o_33_269, by decide⟩,
    ⟨33, 1535, 652, 269, 422, 2004, 1688, K.i_33_1535, K.i_33_652, K.o_33_269, by decide⟩]

private def labels25 : List (Nat × Nat) := [
  (409, 1654), (409, 1806), (409, 1974), (410, 1753), (410, 1898), (410, 2051),
  (411, 1013), (411, 1017), (412, 1651), (412, 1671), (412, 1691), (412, 1695),
  (412, 2024), (413, 1644), (414, 1902), (414, 1922), (414, 2019), (414, 2093),
  (415, 888), (415, 1133), (415, 1152), (415, 1865), (415, 1980), (415, 2000),
  (415, 2146), (416, 1661), (416, 1678), (416, 1863), (417, 2144), (419, 1658),
  (419, 1671), (419, 1675), (419, 1691), (420, 876), (420, 1004), (420, 1008),
  (420, 1324), (421, 2149), (422, 1668), (422, 1688)]

private def chunk26 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 172, 491, 422, 1729, 2148, K.i_33_1488, K.i_33_172, K.o_33_491, by decide⟩,
    ⟨33, 1535, 284, 680, 423, 1980, 1647, K.i_33_1535, K.i_33_284, K.o_33_680, by decide⟩,
    ⟨33, 1488, 652, 256, 423, 1991, 1658, K.i_33_1488, K.i_33_652, K.o_33_256, by decide⟩,
    ⟨33, 1535, 652, 256, 423, 2008, 1675, K.i_33_1535, K.i_33_652, K.o_33_256, by decide⟩,
    ⟨33, 1535, 659, 263, 423, 2001, 1695, K.i_33_1535, K.i_33_659, K.o_33_263, by decide⟩,
    ⟨33, 1488, 659, 83, 423, 1831, 1984, K.i_33_1488, K.i_33_659, K.o_33_83, by decide⟩,
    ⟨33, 1535, 659, 83, 423, 1848, 2001, K.i_33_1535, K.i_33_659, K.o_33_83, by decide⟩,
    ⟨33, 1488, 284, 2066, 424, 1377, 829, K.i_33_1488, K.i_33_284, K.o_33_2066, by decide⟩,
    ⟨33, 1488, 652, 2066, 424, 884, 1035, K.i_33_1488, K.i_33_652, K.o_33_2066, by decide⟩,
    ⟨33, 1488, 172, 2066, 424, 1115, 1293, K.i_33_1488, K.i_33_172, K.o_33_2066, by decide⟩,
    ⟨33, 1488, 41, 2066, 424, 1134, 1315, K.i_33_1488, K.i_33_41, K.o_33_2066, by decide⟩,
    ⟨578, 2152, 361, 1579, 426, 1395, 822, K.i_578_2152, K.i_578_361, K.o_578_1579, by decide⟩,
    ⟨578, 2152, 0, 1579, 426, 1118, 1274, K.i_578_2152, K.i_578_0, K.o_578_1579, by decide⟩,
    ⟨33, 1535, 659, 269, 426, 2004, 1692, K.i_33_1535, K.i_33_659, K.o_33_269, by decide⟩,
    ⟨33, 1488, 652, 252, 427, 1992, 1663, K.i_33_1488, K.i_33_652, K.o_33_252, by decide⟩,
    ⟨33, 1535, 652, 252, 427, 2012, 1680, K.i_33_1535, K.i_33_652, K.o_33_252, by decide⟩,
    ⟨33, 1488, 659, 84, 427, 1831, 1988, K.i_33_1488, K.i_33_659, K.o_33_84, by decide⟩,
    ⟨33, 1535, 659, 84, 427, 1848, 2005, K.i_33_1535, K.i_33_659, K.o_33_84, by decide⟩,
    ⟨33, 1488, 284, 677, 429, 1963, 1636, K.i_33_1488, K.i_33_284, K.o_33_677, by decide⟩,
    ⟨33, 1535, 284, 677, 429, 1980, 1653, K.i_33_1535, K.i_33_284, K.o_33_677, by decide⟩,
    ⟨33, 1488, 659, 89, 429, 1831, 1981, K.i_33_1488, K.i_33_659, K.o_33_89, by decide⟩,
    ⟨33, 1488, 284, 675, 430, 1963, 1637, K.i_33_1488, K.i_33_284, K.o_33_675, by decide⟩,
    ⟨33, 1535, 284, 675, 430, 1980, 1654, K.i_33_1535, K.i_33_284, K.o_33_675, by decide⟩,
    ⟨33, 1488, 0, 430, 430, 1488, 1909, K.i_33_1488, K.i_33_0, K.o_33_430, by decide⟩,
    ⟨33, 1535, 0, 430, 430, 1535, 1926, K.i_33_1535, K.i_33_0, K.o_33_430, by decide⟩,
    ⟨33, 1488, 652, 101, 430, 1811, 1995, K.i_33_1488, K.i_33_652, K.o_33_101, by decide⟩,
    ⟨33, 1535, 652, 101, 430, 1855, 2015, K.i_33_1535, K.i_33_652, K.o_33_101, by decide⟩,
    ⟨33, 1488, 0, 581, 430, 1909, 2069, K.i_33_1488, K.i_33_0, K.o_33_581, by decide⟩,
    ⟨33, 1535, 0, 581, 430, 1926, 2086, K.i_33_1535, K.i_33_0, K.o_33_581, by decide⟩,
    ⟨33, 1488, 172, 507, 430, 1737, 2140, K.i_33_1488, K.i_33_172, K.o_33_507, by decide⟩,
    ⟨33, 1488, 284, 676, 431, 1963, 1635, K.i_33_1488, K.i_33_284, K.o_33_676, by decide⟩,
    ⟨33, 1535, 284, 676, 431, 1980, 1655, K.i_33_1535, K.i_33_284, K.o_33_676, by decide⟩,
    ⟨33, 1488, 659, 308, 432, 2020, 1642, K.i_33_1488, K.i_33_659, K.o_33_308, by decide⟩,
    ⟨33, 1535, 659, 308, 432, 1956, 1659, K.i_33_1535, K.i_33_659, K.o_33_308, by decide⟩,
    ⟨33, 1488, 284, 716, 432, 1963, 1666, K.i_33_1488, K.i_33_284, K.o_33_716, by decide⟩,
    ⟨33, 1535, 284, 716, 432, 1980, 1683, K.i_33_1535, K.i_33_284, K.o_33_716, by decide⟩,
    ⟨33, 1535, 284, 95, 432, 1683, 1791, K.i_33_1535, K.i_33_284, K.o_33_95, by decide⟩,
    ⟨33, 1488, 659, 119, 432, 1831, 2020, K.i_33_1488, K.i_33_659, K.o_33_119, by decide⟩,
    ⟨33, 1488, 0, 621, 432, 1920, 2028, K.i_33_1488, K.i_33_0, K.o_33_621, by decide⟩,
    ⟨33, 1535, 0, 621, 432, 1886, 2075, K.i_33_1535, K.i_33_0, K.o_33_621, by decide⟩]

private def labels26 : List (Nat × Nat) := [
  (422, 2148), (423, 1647), (423, 1658), (423, 1675), (423, 1695), (423, 1984),
  (423, 2001), (424, 829), (424, 1035), (424, 1293), (424, 1315), (426, 822),
  (426, 1274), (426, 1692), (427, 1663), (427, 1680), (427, 1988), (427, 2005),
  (429, 1636), (429, 1653), (429, 1981), (430, 1637), (430, 1654), (430, 1909),
  (430, 1926), (430, 1995), (430, 2015), (430, 2069), (430, 2086), (430, 2140),
  (431, 1635), (431, 1655), (432, 1642), (432, 1659), (432, 1666), (432, 1683),
  (432, 1791), (432, 2020), (432, 2028), (432, 2075)]

private def chunk27 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 41, 472, 434, 1477, 1908, K.i_33_1488, K.i_33_41, K.o_33_472, by decide⟩,
    ⟨33, 1488, 659, 118, 434, 1831, 2019, K.i_33_1488, K.i_33_659, K.o_33_118, by decide⟩,
    ⟨33, 1535, 659, 122, 435, 1848, 1959, K.i_33_1535, K.i_33_659, K.o_33_122, by decide⟩,
    ⟨33, 1488, 659, 122, 435, 1831, 2023, K.i_33_1488, K.i_33_659, K.o_33_122, by decide⟩,
    ⟨33, 1535, 284, 717, 436, 1980, 1687, K.i_33_1535, K.i_33_284, K.o_33_717, by decide⟩,
    ⟨33, 1535, 659, 120, 436, 1848, 1960, K.i_33_1535, K.i_33_659, K.o_33_120, by decide⟩,
    ⟨33, 1488, 659, 120, 436, 1831, 2024, K.i_33_1488, K.i_33_659, K.o_33_120, by decide⟩,
    ⟨33, 1488, 0, 629, 436, 1924, 2027, K.i_33_1488, K.i_33_0, K.o_33_629, by decide⟩,
    ⟨33, 1535, 0, 629, 436, 1887, 2071, K.i_33_1535, K.i_33_0, K.o_33_629, by decide⟩,
    ⟨33, 1488, 172, 363, 437, 1589, 1780, K.i_33_1488, K.i_33_172, K.o_33_363, by decide⟩,
    ⟨33, 1535, 659, 121, 437, 1848, 1961, K.i_33_1535, K.i_33_659, K.o_33_121, by decide⟩,
    ⟨33, 1488, 659, 121, 437, 1831, 2022, K.i_33_1488, K.i_33_659, K.o_33_121, by decide⟩,
    ⟨578, 2152, 361, 1617, 440, 1395, 863, K.i_578_2152, K.i_578_361, K.o_578_1617, by decide⟩,
    ⟨33, 1488, 652, 2032, 440, 816, 1004, K.i_33_1488, K.i_33_652, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 659, 2032, 440, 823, 1008, K.i_33_1488, K.i_33_659, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 172, 2032, 440, 1065, 1253, K.i_33_1488, K.i_33_172, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 41, 2032, 440, 1177, 1362, K.i_33_1488, K.i_33_41, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 652, 305, 440, 2005, 1623, K.i_33_1488, K.i_33_652, K.o_33_305, by decide⟩,
    ⟨33, 1535, 652, 305, 440, 1968, 1670, K.i_33_1535, K.i_33_652, K.o_33_305, by decide⟩,
    ⟨578, 2152, 886, 1617, 440, 1893, 2081, K.i_578_2152, K.i_578_886, K.o_578_1617, by decide⟩,
    ⟨33, 1535, 284, 2066, 441, 1377, 846, K.i_33_1535, K.i_33_284, K.o_33_2066, by decide⟩,
    ⟨33, 1535, 659, 2066, 441, 870, 987, K.i_33_1535, K.i_33_659, K.o_33_2066, by decide⟩,
    ⟨33, 1535, 0, 2066, 441, 1213, 1303, K.i_33_1535, K.i_33_0, K.o_33_2066, by decide⟩,
    ⟨33, 1535, 652, 121, 441, 1855, 1945, K.i_33_1535, K.i_33_652, K.o_33_121, by decide⟩,
    ⟨33, 1488, 652, 121, 441, 1811, 2009, K.i_33_1488, K.i_33_652, K.o_33_121, by decide⟩,
    ⟨33, 1535, 652, 122, 442, 1855, 1946, K.i_33_1535, K.i_33_652, K.o_33_122, by decide⟩,
    ⟨33, 1488, 652, 122, 442, 1811, 2007, K.i_33_1488, K.i_33_652, K.o_33_122, by decide⟩,
    ⟨33, 1535, 284, 84, 443, 1694, 1783, K.i_33_1535, K.i_33_284, K.o_33_84, by decide⟩,
    ⟨33, 1488, 652, 120, 443, 1811, 2008, K.i_33_1488, K.i_33_652, K.o_33_120, by decide⟩,
    ⟨33, 1488, 659, 2043, 444, 830, 1004, K.i_33_1488, K.i_33_659, K.o_33_2043, by decide⟩,
    ⟨33, 1488, 652, 2043, 444, 823, 1024, K.i_33_1488, K.i_33_652, K.o_33_2043, by decide⟩,
    ⟨33, 1488, 172, 2043, 444, 1072, 1246, K.i_33_1488, K.i_33_172, K.o_33_2043, by decide⟩,
    ⟨33, 1488, 659, 305, 444, 2005, 1630, K.i_33_1488, K.i_33_659, K.o_33_305, by decide⟩,
    ⟨33, 1535, 659, 305, 444, 1968, 1647, K.i_33_1535, K.i_33_659, K.o_33_305, by decide⟩,
    ⟨33, 1535, 0, 444, 444, 1535, 1871, K.i_33_1535, K.i_33_0, K.o_33_444, by decide⟩,
    ⟨33, 1488, 0, 444, 444, 1488, 1932, K.i_33_1488, K.i_33_0, K.o_33_444, by decide⟩,
    ⟨33, 1488, 659, 2045, 445, 828, 1003, K.i_33_1488, K.i_33_659, K.o_33_2045, by decide⟩,
    ⟨33, 1488, 652, 2045, 445, 824, 1023, K.i_33_1488, K.i_33_652, K.o_33_2045, by decide⟩,
    ⟨33, 1488, 172, 2045, 445, 1073, 1245, K.i_33_1488, K.i_33_172, K.o_33_2045, by decide⟩,
    ⟨33, 1488, 0, 2045, 445, 1144, 1346, K.i_33_1488, K.i_33_0, K.o_33_2045, by decide⟩]

private def labels27 : List (Nat × Nat) := [
  (434, 1908), (434, 2019), (435, 1959), (435, 2023), (436, 1687), (436, 1960),
  (436, 2024), (436, 2027), (436, 2071), (437, 1780), (437, 1961), (437, 2022),
  (440, 863), (440, 1004), (440, 1008), (440, 1253), (440, 1362), (440, 1623),
  (440, 1670), (440, 2081), (441, 846), (441, 987), (441, 1303), (441, 1945),
  (441, 2009), (442, 1946), (442, 2007), (443, 1783), (443, 2008), (444, 1004),
  (444, 1024), (444, 1246), (444, 1630), (444, 1647), (444, 1871), (444, 1932),
  (445, 1003), (445, 1023), (445, 1245), (445, 1346)]

private def chunk28 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 41, 568, 445, 1895, 2094, K.i_33_1488, K.i_33_41, K.o_33_568, by decide⟩,
    ⟨33, 1488, 284, 722, 447, 1963, 1654, K.i_33_1488, K.i_33_284, K.o_33_722, by decide⟩,
    ⟨33, 1535, 284, 722, 447, 1980, 1698, K.i_33_1535, K.i_33_284, K.o_33_722, by decide⟩,
    ⟨33, 1488, 284, 89, 447, 1654, 1849, K.i_33_1488, K.i_33_284, K.o_33_89, by decide⟩,
    ⟨33, 1535, 652, 118, 447, 1855, 1951, K.i_33_1535, K.i_33_652, K.o_33_118, by decide⟩,
    ⟨33, 1488, 652, 118, 447, 1811, 2015, K.i_33_1488, K.i_33_652, K.o_33_118, by decide⟩,
    ⟨33, 1488, 172, 544, 447, 1757, 2123, K.i_33_1488, K.i_33_172, K.o_33_544, by decide⟩,
    ⟨33, 1535, 284, 720, 448, 1980, 1699, K.i_33_1535, K.i_33_284, K.o_33_720, by decide⟩,
    ⟨33, 1488, 652, 119, 448, 1811, 2013, K.i_33_1488, K.i_33_652, K.o_33_119, by decide⟩,
    ⟨33, 1488, 0, 644, 448, 1927, 2051, K.i_33_1488, K.i_33_0, K.o_33_644, by decide⟩,
    ⟨33, 1535, 0, 644, 448, 1863, 2068, K.i_33_1535, K.i_33_0, K.o_33_644, by decide⟩,
    ⟨33, 1488, 172, 543, 448, 1755, 2122, K.i_33_1488, K.i_33_172, K.o_33_543, by decide⟩,
    ⟨33, 1488, 652, 323, 449, 2014, 1641, K.i_33_1488, K.i_33_652, K.o_33_323, by decide⟩,
    ⟨33, 1535, 652, 323, 449, 1950, 1661, K.i_33_1535, K.i_33_652, K.o_33_323, by decide⟩,
    ⟨33, 1535, 659, 323, 453, 1950, 1665, K.i_33_1535, K.i_33_659, K.o_33_323, by decide⟩,
    ⟨33, 1535, 284, 710, 453, 1980, 1677, K.i_33_1535, K.i_33_284, K.o_33_710, by decide⟩,
    ⟨33, 1535, 284, 101, 453, 1677, 1806, K.i_33_1535, K.i_33_284, K.o_33_101, by decide⟩,
    ⟨33, 1535, 0, 453, 453, 1535, 1880, K.i_33_1535, K.i_33_0, K.o_33_453, by decide⟩,
    ⟨33, 1535, 0, 636, 453, 1880, 2054, K.i_33_1535, K.i_33_0, K.o_33_636, by decide⟩,
    ⟨33, 1535, 284, 708, 454, 1980, 1678, K.i_33_1535, K.i_33_284, K.o_33_708, by decide⟩,
    ⟨33, 1535, 0, 454, 454, 1535, 1878, K.i_33_1535, K.i_33_0, K.o_33_454, by decide⟩,
    ⟨33, 1488, 0, 454, 454, 1488, 1942, K.i_33_1488, K.i_33_0, K.o_33_454, by decide⟩,
    ⟨33, 1488, 652, 308, 455, 2020, 1635, K.i_33_1488, K.i_33_652, K.o_33_308, by decide⟩,
    ⟨33, 1535, 652, 308, 455, 1956, 1655, K.i_33_1535, K.i_33_652, K.o_33_308, by decide⟩,
    ⟨33, 1488, 172, 354, 455, 1589, 1771, K.i_33_1488, K.i_33_172, K.o_33_354, by decide⟩,
    ⟨33, 1535, 0, 637, 455, 1879, 2052, K.i_33_1535, K.i_33_0, K.o_33_637, by decide⟩,
    ⟨33, 1488, 41, 585, 455, 1902, 2087, K.i_33_1488, K.i_33_41, K.o_33_585, by decide⟩,
    ⟨33, 1488, 172, 359, 457, 1589, 1764, K.i_33_1488, K.i_33_172, K.o_33_359, by decide⟩,
    ⟨33, 1488, 659, 281, 459, 1966, 1696, K.i_33_1488, K.i_33_659, K.o_33_281, by decide⟩,
    ⟨33, 1535, 652, 273, 460, 1991, 1638, K.i_33_1535, K.i_33_652, K.o_33_273, by decide⟩,
    ⟨33, 1535, 652, 275, 461, 1989, 1640, K.i_33_1535, K.i_33_652, K.o_33_275, by decide⟩,
    ⟨33, 1488, 652, 275, 461, 1945, 1674, K.i_33_1488, K.i_33_652, K.o_33_275, by decide⟩,
    ⟨33, 1535, 652, 2045, 462, 824, 1043, K.i_33_1535, K.i_33_652, K.o_33_2045, by decide⟩,
    ⟨33, 1535, 659, 2045, 462, 828, 1047, K.i_33_1535, K.i_33_659, K.o_33_2045, by decide⟩,
    ⟨33, 1535, 0, 2045, 462, 1144, 1363, K.i_33_1535, K.i_33_0, K.o_33_2045, by decide⟩,
    ⟨33, 1488, 652, 142, 462, 1811, 1949, K.i_33_1488, K.i_33_652, K.o_33_142, by decide⟩,
    ⟨33, 1535, 652, 142, 462, 1855, 1993, K.i_33_1535, K.i_33_652, K.o_33_142, by decide⟩,
    ⟨33, 1488, 172, 529, 462, 1727, 2180, K.i_33_1488, K.i_33_172, K.o_33_529, by decide⟩,
    ⟨33, 1488, 652, 143, 463, 1811, 1947, K.i_33_1488, K.i_33_652, K.o_33_143, by decide⟩,
    ⟨33, 1535, 652, 143, 463, 1855, 1994, K.i_33_1535, K.i_33_652, K.o_33_143, by decide⟩]

private def labels28 : List (Nat × Nat) := [
  (445, 2094), (447, 1654), (447, 1698), (447, 1849), (447, 1951), (447, 2015),
  (447, 2123), (448, 1699), (448, 2013), (448, 2051), (448, 2068), (448, 2122),
  (449, 1641), (449, 1661), (453, 1665), (453, 1677), (453, 1806), (453, 1880),
  (453, 2054), (454, 1678), (454, 1878), (454, 1942), (455, 1635), (455, 1655),
  (455, 1771), (455, 2052), (455, 2087), (457, 1764), (459, 1696), (460, 1638),
  (461, 1640), (461, 1674), (462, 1043), (462, 1047), (462, 1363), (462, 1949),
  (462, 1993), (462, 2180), (463, 1947), (463, 1994)]

private def chunk29 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 652, 2043, 464, 823, 1041, K.i_33_1535, K.i_33_652, K.o_33_2043, by decide⟩,
    ⟨33, 1535, 659, 2043, 464, 830, 1048, K.i_33_1535, K.i_33_659, K.o_33_2043, by decide⟩,
    ⟨33, 1535, 0, 2043, 464, 1143, 1364, K.i_33_1535, K.i_33_0, K.o_33_2043, by decide⟩,
    ⟨33, 659, 284, 843, 465, 1318, 802, K.i_33_659, K.i_33_284, K.o_33_843, by decide⟩,
    ⟨33, 659, 284, 799, 465, 1247, 893, K.i_33_659, K.i_33_284, K.o_33_799, by decide⟩,
    ⟨33, 659, 284, 802, 465, 1259, 905, K.i_33_659, K.i_33_284, K.o_33_802, by decide⟩,
    ⟨33, 659, 284, 805, 465, 1253, 908, K.i_33_659, K.i_33_284, K.o_33_805, by decide⟩,
    ⟨33, 659, 284, 787, 465, 1262, 917, K.i_33_659, K.i_33_284, K.o_33_787, by decide⟩,
    ⟨33, 659, 284, 748, 465, 1286, 932, K.i_33_659, K.i_33_284, K.o_33_748, by decide⟩,
    ⟨33, 659, 284, 750, 465, 1279, 934, K.i_33_659, K.i_33_284, K.o_33_750, by decide⟩,
    ⟨33, 659, 284, 735, 465, 1291, 937, K.i_33_659, K.i_33_284, K.o_33_735, by decide⟩,
    ⟨33, 659, 284, 734, 465, 1287, 942, K.i_33_659, K.i_33_284, K.o_33_734, by decide⟩,
    ⟨33, 659, 284, 774, 465, 1231, 958, K.i_33_659, K.i_33_284, K.o_33_774, by decide⟩,
    ⟨33, 659, 284, 763, 465, 1238, 965, K.i_33_659, K.i_33_284, K.o_33_763, by decide⟩,
    ⟨33, 659, 284, 1063, 465, 872, 1004, K.i_33_659, K.i_33_284, K.o_33_1063, by decide⟩,
    ⟨33, 659, 284, 1059, 465, 886, 1018, K.i_33_659, K.i_33_284, K.o_33_1059, by decide⟩,
    ⟨33, 659, 284, 1096, 465, 815, 1028, K.i_33_659, K.i_33_284, K.o_33_1096, by decide⟩,
    ⟨33, 659, 284, 1089, 465, 817, 1030, K.i_33_659, K.i_33_284, K.o_33_1089, by decide⟩,
    ⟨33, 659, 284, 1090, 465, 818, 1031, K.i_33_659, K.i_33_284, K.o_33_1090, by decide⟩,
    ⟨33, 659, 284, 1176, 465, 895, 1108, K.i_33_659, K.i_33_284, K.o_33_1176, by decide⟩,
    ⟨33, 659, 284, 1443, 465, 1162, 1303, K.i_33_659, K.i_33_284, K.o_33_1443, by decide⟩,
    ⟨33, 659, 284, 1563, 465, 2092, 1495, K.i_33_659, K.i_33_284, K.o_33_1563, by decide⟩,
    ⟨33, 659, 284, 1589, 465, 2034, 1527, K.i_33_659, K.i_33_284, K.o_33_1589, by decide⟩,
    ⟨33, 659, 284, 1587, 465, 2035, 1528, K.i_33_659, K.i_33_284, K.o_33_1587, by decide⟩,
    ⟨33, 659, 284, 1569, 465, 2044, 1537, K.i_33_659, K.i_33_284, K.o_33_1569, by decide⟩,
    ⟨33, 659, 284, 1632, 465, 2161, 1573, K.i_33_659, K.i_33_284, K.o_33_1632, by decide⟩,
    ⟨33, 659, 284, 1640, 465, 2175, 1578, K.i_33_659, K.i_33_284, K.o_33_1640, by decide⟩,
    ⟨33, 659, 284, 1666, 465, 2123, 1607, K.i_33_659, K.i_33_284, K.o_33_1666, by decide⟩,
    ⟨33, 659, 284, 1533, 465, 1981, 1636, K.i_33_659, K.i_33_284, K.o_33_1533, by decide⟩,
    ⟨33, 659, 284, 1476, 465, 2014, 1660, K.i_33_659, K.i_33_284, K.o_33_1476, by decide⟩,
    ⟨33, 659, 284, 1481, 465, 2007, 1662, K.i_33_659, K.i_33_284, K.o_33_1481, by decide⟩,
    ⟨33, 659, 284, 1496, 465, 1950, 1677, K.i_33_659, K.i_33_284, K.o_33_1496, by decide⟩,
    ⟨33, 659, 284, 1511, 465, 1956, 1683, K.i_33_659, K.i_33_284, K.o_33_1511, by decide⟩,
    ⟨33, 659, 284, 1509, 465, 1957, 1684, K.i_33_659, K.i_33_284, K.o_33_1509, by decide⟩,
    ⟨33, 659, 284, 1487, 465, 1968, 1695, K.i_33_659, K.i_33_284, K.o_33_1487, by decide⟩,
    ⟨33, 659, 284, 1490, 465, 1962, 1698, K.i_33_659, K.i_33_284, K.o_33_1490, by decide⟩,
    ⟨33, 659, 284, 1489, 465, 1964, 1700, K.i_33_659, K.i_33_284, K.o_33_1489, by decide⟩,
    ⟨33, 659, 284, 1850, 465, 1566, 1707, K.i_33_659, K.i_33_284, K.o_33_1850, by decide⟩,
    ⟨33, 659, 284, 1844, 465, 1587, 1719, K.i_33_659, K.i_33_284, K.o_33_1844, by decide⟩,
    ⟨33, 659, 284, 1842, 465, 1588, 1720, K.i_33_659, K.i_33_284, K.o_33_1842, by decide⟩]

private def labels29 : List (Nat × Nat) := [
  (464, 1041), (464, 1048), (464, 1364), (465, 802), (465, 893), (465, 905),
  (465, 908), (465, 917), (465, 932), (465, 934), (465, 937), (465, 942),
  (465, 958), (465, 965), (465, 1004), (465, 1018), (465, 1028), (465, 1030),
  (465, 1031), (465, 1108), (465, 1303), (465, 1495), (465, 1527), (465, 1528),
  (465, 1537), (465, 1573), (465, 1578), (465, 1607), (465, 1636), (465, 1660),
  (465, 1662), (465, 1677), (465, 1683), (465, 1684), (465, 1695), (465, 1698),
  (465, 1700), (465, 1707), (465, 1719), (465, 1720)]

private def chunk30 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 659, 284, 1807, 465, 1607, 1739, K.i_33_659, K.i_33_284, K.o_33_1807, by decide⟩,
    ⟨33, 659, 284, 1789, 465, 1616, 1748, K.i_33_659, K.i_33_284, K.o_33_1789, by decide⟩,
    ⟨33, 659, 284, 1776, 465, 1495, 1879, K.i_33_659, K.i_33_284, K.o_33_1776, by decide⟩,
    ⟨33, 659, 284, 1777, 465, 1496, 1880, K.i_33_659, K.i_33_284, K.o_33_1777, by decide⟩,
    ⟨33, 659, 284, 1704, 465, 1531, 1915, K.i_33_659, K.i_33_284, K.o_33_1704, by decide⟩,
    ⟨33, 659, 284, 2171, 465, 1896, 2028, K.i_33_659, K.i_33_284, K.o_33_2171, by decide⟩,
    ⟨33, 659, 284, 2127, 465, 1927, 2068, K.i_33_659, K.i_33_284, K.o_33_2127, by decide⟩,
    ⟨33, 659, 284, 2128, 465, 1928, 2069, K.i_33_659, K.i_33_284, K.o_33_2128, by decide⟩,
    ⟨33, 659, 284, 2151, 465, 1879, 2092, K.i_33_659, K.i_33_284, K.o_33_2151, by decide⟩,
    ⟨33, 659, 284, 2001, 465, 1747, 2131, K.i_33_659, K.i_33_284, K.o_33_2001, by decide⟩,
    ⟨33, 659, 284, 1965, 465, 1765, 2149, K.i_33_659, K.i_33_284, K.o_33_1965, by decide⟩,
    ⟨33, 1535, 659, 283, 466, 1981, 1637, K.i_33_1535, K.i_33_659, K.o_33_283, by decide⟩,
    ⟨33, 1488, 659, 283, 466, 1964, 1698, K.i_33_1488, K.i_33_659, K.o_33_283, by decide⟩,
    ⟨33, 1488, 284, 657, 466, 1963, 1700, K.i_33_1488, K.i_33_284, K.o_33_657, by decide⟩,
    ⟨33, 1488, 172, 395, 466, 1589, 1719, K.i_33_1488, K.i_33_172, K.o_33_395, by decide⟩,
    ⟨33, 1488, 659, 150, 466, 1831, 1964, K.i_33_1488, K.i_33_659, K.o_33_150, by decide⟩,
    ⟨33, 1535, 659, 150, 466, 1848, 1981, K.i_33_1535, K.i_33_659, K.o_33_150, by decide⟩,
    ⟨578, 2152, 361, 503, 466, 1791, 2014, K.i_578_2152, K.i_578_361, K.o_578_503, by decide⟩,
    ⟨33, 1535, 659, 282, 467, 1982, 1636, K.i_33_1535, K.i_33_659, K.o_33_282, by decide⟩,
    ⟨33, 1535, 284, 658, 467, 1980, 1637, K.i_33_1535, K.i_33_284, K.o_33_658, by decide⟩,
    ⟨33, 1488, 284, 658, 467, 1963, 1698, K.i_33_1488, K.i_33_284, K.o_33_658, by decide⟩,
    ⟨33, 1488, 659, 282, 467, 1962, 1700, K.i_33_1488, K.i_33_659, K.o_33_282, by decide⟩,
    ⟨33, 1535, 284, 150, 467, 1637, 1849, K.i_33_1535, K.i_33_284, K.o_33_150, by decide⟩,
    ⟨33, 1488, 172, 527, 467, 1720, 2184, K.i_33_1488, K.i_33_172, K.o_33_527, by decide⟩,
    ⟨33, 1535, 652, 292, 468, 1972, 1630, K.i_33_1535, K.i_33_652, K.o_33_292, by decide⟩,
    ⟨33, 1488, 172, 514, 468, 1706, 2174, K.i_33_1488, K.i_33_172, K.o_33_514, by decide⟩,
    ⟨33, 1535, 652, 291, 469, 1973, 1629, K.i_33_1535, K.i_33_652, K.o_33_291, by decide⟩,
    ⟨33, 1488, 652, 291, 469, 1953, 1693, K.i_33_1488, K.i_33_652, K.o_33_291, by decide⟩,
    ⟨33, 1488, 172, 513, 469, 1704, 2173, K.i_33_1488, K.i_33_172, K.o_33_513, by decide⟩,
    ⟨33, 1535, 652, 289, 471, 1975, 1636, K.i_33_1535, K.i_33_652, K.o_33_289, by decide⟩,
    ⟨33, 1488, 284, 674, 471, 1963, 1678, K.i_33_1488, K.i_33_284, K.o_33_674, by decide⟩,
    ⟨33, 1488, 652, 289, 471, 1958, 1700, K.i_33_1488, K.i_33_652, K.o_33_289, by decide⟩,
    ⟨33, 1488, 172, 400, 471, 1589, 1709, K.i_33_1488, K.i_33_172, K.o_33_400, by decide⟩,
    ⟨33, 1535, 284, 672, 472, 1980, 1642, K.i_33_1535, K.i_33_284, K.o_33_672, by decide⟩,
    ⟨33, 1488, 284, 672, 472, 1963, 1679, K.i_33_1488, K.i_33_284, K.o_33_672, by decide⟩,
    ⟨33, 1535, 0, 472, 472, 1535, 1896, K.i_33_1535, K.i_33_0, K.o_33_472, by decide⟩,
    ⟨33, 1488, 172, 399, 473, 1589, 1708, K.i_33_1488, K.i_33_172, K.o_33_399, by decide⟩,
    ⟨33, 1488, 41, 430, 473, 1477, 1920, K.i_33_1488, K.i_33_41, K.o_33_430, by decide⟩,
    ⟨33, 1488, 652, 150, 473, 1811, 1957, K.i_33_1488, K.i_33_652, K.o_33_150, by decide⟩,
    ⟨33, 1535, 652, 150, 473, 1855, 1974, K.i_33_1535, K.i_33_652, K.o_33_150, by decide⟩]

private def labels30 : List (Nat × Nat) := [
  (465, 1739), (465, 1748), (465, 1879), (465, 1880), (465, 1915), (465, 2028),
  (465, 2068), (465, 2069), (465, 2092), (465, 2131), (465, 2149), (466, 1637),
  (466, 1698), (466, 1700), (466, 1719), (466, 1964), (466, 1981), (466, 2014),
  (467, 1636), (467, 1637), (467, 1698), (467, 1700), (467, 1849), (467, 2184),
  (468, 1630), (468, 2174), (469, 1629), (469, 1693), (469, 2173), (471, 1636),
  (471, 1678), (471, 1700), (471, 1709), (472, 1642), (472, 1679), (472, 1896),
  (473, 1708), (473, 1920), (473, 1957), (473, 1974)]

private def chunk31 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 41, 621, 473, 1920, 2069, K.i_33_1488, K.i_33_41, K.o_33_621, by decide⟩,
    ⟨33, 1535, 659, 275, 474, 1989, 1626, K.i_33_1535, K.i_33_659, K.o_33_275, by decide⟩,
    ⟨33, 1535, 284, 668, 474, 1980, 1644, K.i_33_1535, K.i_33_284, K.o_33_668, by decide⟩,
    ⟨33, 1488, 659, 275, 474, 1945, 1690, K.i_33_1488, K.i_33_659, K.o_33_275, by decide⟩,
    ⟨33, 1488, 284, 143, 474, 1681, 1822, K.i_33_1488, K.i_33_284, K.o_33_143, by decide⟩,
    ⟨33, 1535, 284, 143, 474, 1644, 1839, K.i_33_1535, K.i_33_284, K.o_33_143, by decide⟩,
    ⟨33, 1488, 659, 2105, 475, 858, 973, K.i_33_1488, K.i_33_659, K.o_33_2105, by decide⟩,
    ⟨33, 1488, 652, 2105, 475, 854, 993, K.i_33_1488, K.i_33_652, K.o_33_2105, by decide⟩,
    ⟨33, 1488, 172, 2105, 475, 1103, 1215, K.i_33_1488, K.i_33_172, K.o_33_2105, by decide⟩,
    ⟨33, 1488, 0, 2105, 475, 1174, 1316, K.i_33_1488, K.i_33_0, K.o_33_2105, by decide⟩,
    ⟨33, 1535, 284, 666, 475, 1980, 1645, K.i_33_1535, K.i_33_284, K.o_33_666, by decide⟩,
    ⟨33, 1488, 172, 404, 475, 1589, 1701, K.i_33_1488, K.i_33_172, K.o_33_404, by decide⟩,
    ⟨33, 1535, 284, 142, 475, 1645, 1841, K.i_33_1535, K.i_33_284, K.o_33_142, by decide⟩,
    ⟨33, 1535, 659, 273, 476, 1991, 1627, K.i_33_1535, K.i_33_659, K.o_33_273, by decide⟩,
    ⟨33, 1535, 284, 667, 476, 1980, 1646, K.i_33_1535, K.i_33_284, K.o_33_667, by decide⟩,
    ⟨33, 1488, 284, 653, 477, 1963, 1684, K.i_33_1488, K.i_33_284, K.o_33_653, by decide⟩,
    ⟨33, 1488, 652, 283, 477, 1964, 1685, K.i_33_1488, K.i_33_652, K.o_33_283, by decide⟩,
    ⟨33, 1488, 172, 379, 477, 1589, 1715, K.i_33_1488, K.i_33_172, K.o_33_379, by decide⟩,
    ⟨33, 1488, 41, 410, 477, 1477, 1927, K.i_33_1488, K.i_33_41, K.o_33_410, by decide⟩,
    ⟨33, 1488, 41, 644, 477, 1927, 2053, K.i_33_1488, K.i_33_41, K.o_33_644, by decide⟩,
    ⟨33, 1488, 0, 603, 477, 1884, 2091, K.i_33_1488, K.i_33_0, K.o_33_603, by decide⟩,
    ⟨33, 1535, 659, 289, 478, 1975, 1643, K.i_33_1535, K.i_33_659, K.o_33_289, by decide⟩,
    ⟨33, 1488, 652, 282, 478, 1962, 1684, K.i_33_1488, K.i_33_652, K.o_33_282, by decide⟩,
    ⟨33, 1488, 284, 651, 478, 1963, 1685, K.i_33_1488, K.i_33_284, K.o_33_651, by decide⟩,
    ⟨33, 652, 284, 842, 479, 1314, 794, K.i_33_652, K.i_33_284, K.o_33_842, by decide⟩,
    ⟨33, 652, 284, 843, 479, 1318, 795, K.i_33_652, K.i_33_284, K.o_33_843, by decide⟩,
    ⟨33, 652, 284, 946, 479, 1430, 826, K.i_33_652, K.i_33_284, K.o_33_946, by decide⟩,
    ⟨33, 1535, 659, 1903, 479, 1428, 827, K.i_33_1535, K.i_33_659, K.o_33_1903, by decide⟩,
    ⟨33, 652, 284, 787, 479, 1262, 901, K.i_33_652, K.i_33_284, K.o_33_787, by decide⟩,
    ⟨33, 652, 284, 791, 479, 1263, 905, K.i_33_652, K.i_33_284, K.o_33_791, by decide⟩,
    ⟨33, 652, 284, 799, 479, 1247, 913, K.i_33_652, K.i_33_284, K.o_33_799, by decide⟩,
    ⟨33, 652, 284, 800, 479, 1245, 914, K.i_33_652, K.i_33_284, K.o_33_800, by decide⟩,
    ⟨33, 652, 284, 750, 479, 1279, 918, K.i_33_652, K.i_33_284, K.o_33_750, by decide⟩,
    ⟨33, 652, 284, 748, 479, 1286, 925, K.i_33_652, K.i_33_284, K.o_33_748, by decide⟩,
    ⟨33, 652, 284, 774, 479, 1231, 951, K.i_33_652, K.i_33_284, K.o_33_774, by decide⟩,
    ⟨33, 652, 284, 763, 479, 1238, 958, K.i_33_652, K.i_33_284, K.o_33_763, by decide⟩,
    ⟨33, 652, 284, 1079, 479, 876, 1004, K.i_33_652, K.i_33_284, K.o_33_1079, by decide⟩,
    ⟨33, 652, 284, 1059, 479, 886, 1011, K.i_33_652, K.i_33_284, K.o_33_1059, by decide⟩,
    ⟨33, 652, 284, 1062, 479, 871, 1023, K.i_33_652, K.i_33_284, K.o_33_1062, by decide⟩,
    ⟨33, 652, 284, 1063, 479, 872, 1024, K.i_33_652, K.i_33_284, K.o_33_1063, by decide⟩]

private def labels31 : List (Nat × Nat) := [
  (473, 2069), (474, 1626), (474, 1644), (474, 1690), (474, 1822), (474, 1839),
  (475, 973), (475, 993), (475, 1215), (475, 1316), (475, 1645), (475, 1701),
  (475, 1841), (476, 1627), (476, 1646), (477, 1684), (477, 1685), (477, 1715),
  (477, 1927), (477, 2053), (477, 2091), (478, 1643), (478, 1684), (478, 1685),
  (479, 794), (479, 795), (479, 826), (479, 827), (479, 901), (479, 905),
  (479, 913), (479, 914), (479, 918), (479, 925), (479, 951), (479, 958),
  (479, 1004), (479, 1011), (479, 1023), (479, 1024)]

private def chunk32 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 284, 1064, 479, 870, 1025, K.i_33_652, K.i_33_284, K.o_33_1064, by decide⟩,
    ⟨33, 652, 284, 1183, 479, 902, 1108, K.i_33_652, K.i_33_284, K.o_33_1183, by decide⟩,
    ⟨33, 1535, 0, 1903, 479, 772, 1140, K.i_33_1535, K.i_33_0, K.o_33_1903, by decide⟩,
    ⟨33, 652, 284, 1033, 479, 779, 1147, K.i_33_652, K.i_33_284, K.o_33_1033, by decide⟩,
    ⟨33, 652, 284, 1443, 479, 1162, 1314, K.i_33_652, K.i_33_284, K.o_33_1443, by decide⟩,
    ⟨33, 652, 284, 1563, 479, 2092, 1488, K.i_33_652, K.i_33_284, K.o_33_1563, by decide⟩,
    ⟨33, 652, 284, 1587, 479, 2035, 1512, K.i_33_652, K.i_33_284, K.o_33_1587, by decide⟩,
    ⟨33, 652, 284, 1588, 479, 2036, 1513, K.i_33_652, K.i_33_284, K.o_33_1588, by decide⟩,
    ⟨33, 652, 284, 1569, 479, 2044, 1521, K.i_33_652, K.i_33_284, K.o_33_1569, by decide⟩,
    ⟨591, 2145, 245, 117, 479, 2028, 1535, K.i_591_2145, K.i_591_245, K.o_591_117, by decide⟩,
    ⟨33, 652, 284, 1640, 479, 2175, 1574, K.i_33_652, K.i_33_284, K.o_33_1640, by decide⟩,
    ⟨33, 652, 284, 1632, 479, 2161, 1584, K.i_33_652, K.i_33_284, K.o_33_1632, by decide⟩,
    ⟨33, 652, 284, 1666, 479, 2123, 1600, K.i_33_652, K.i_33_284, K.o_33_1666, by decide⟩,
    ⟨33, 652, 284, 1524, 479, 1972, 1638, K.i_33_652, K.i_33_284, K.o_33_1524, by decide⟩,
    ⟨33, 652, 284, 1527, 479, 1975, 1641, K.i_33_652, K.i_33_284, K.o_33_1527, by decide⟩,
    ⟨33, 652, 284, 1481, 479, 2007, 1649, K.i_33_652, K.i_33_284, K.o_33_1481, by decide⟩,
    ⟨33, 652, 284, 1476, 479, 2014, 1653, K.i_33_652, K.i_33_284, K.o_33_1476, by decide⟩,
    ⟨33, 652, 284, 1470, 479, 1999, 1665, K.i_33_652, K.i_33_284, K.o_33_1470, by decide⟩,
    ⟨33, 652, 284, 1471, 479, 2000, 1666, K.i_33_652, K.i_33_284, K.o_33_1471, by decide⟩,
    ⟨33, 652, 284, 1508, 479, 1953, 1676, K.i_33_652, K.i_33_284, K.o_33_1508, by decide⟩,
    ⟨33, 652, 284, 1509, 479, 1957, 1677, K.i_33_652, K.i_33_284, K.o_33_1509, by decide⟩,
    ⟨33, 652, 284, 1511, 479, 1956, 1679, K.i_33_652, K.i_33_284, K.o_33_1511, by decide⟩,
    ⟨33, 652, 284, 1489, 479, 1964, 1684, K.i_33_652, K.i_33_284, K.o_33_1489, by decide⟩,
    ⟨33, 652, 284, 1490, 479, 1962, 1685, K.i_33_652, K.i_33_284, K.o_33_1490, by decide⟩,
    ⟨33, 652, 284, 1487, 479, 1968, 1691, K.i_33_652, K.i_33_284, K.o_33_1487, by decide⟩,
    ⟨33, 652, 284, 1496, 479, 1950, 1700, K.i_33_652, K.i_33_284, K.o_33_1496, by decide⟩,
    ⟨33, 652, 284, 1842, 479, 1588, 1713, K.i_33_652, K.i_33_284, K.o_33_1842, by decide⟩,
    ⟨33, 652, 284, 1843, 479, 1589, 1714, K.i_33_652, K.i_33_284, K.o_33_1843, by decide⟩,
    ⟨33, 652, 284, 1844, 479, 1587, 1715, K.i_33_652, K.i_33_284, K.o_33_1844, by decide⟩,
    ⟨33, 652, 284, 1850, 479, 1566, 1721, K.i_33_652, K.i_33_284, K.o_33_1850, by decide⟩,
    ⟨33, 652, 284, 1807, 479, 1607, 1732, K.i_33_652, K.i_33_284, K.o_33_1807, by decide⟩,
    ⟨33, 652, 284, 1789, 479, 1616, 1741, K.i_33_652, K.i_33_284, K.o_33_1789, by decide⟩,
    ⟨33, 652, 284, 1776, 479, 1495, 1863, K.i_33_652, K.i_33_284, K.o_33_1776, by decide⟩,
    ⟨33, 652, 284, 1777, 479, 1496, 1864, K.i_33_652, K.i_33_284, K.o_33_1777, by decide⟩,
    ⟨33, 652, 284, 1704, 479, 1531, 1899, K.i_33_652, K.i_33_284, K.o_33_1704, by decide⟩,
    ⟨33, 652, 284, 1706, 479, 1530, 1901, K.i_33_652, K.i_33_284, K.o_33_1706, by decide⟩,
    ⟨33, 652, 284, 2171, 479, 1896, 2051, K.i_33_652, K.i_33_284, K.o_33_2171, by decide⟩,
    ⟨33, 652, 284, 2127, 479, 1927, 2052, K.i_33_652, K.i_33_284, K.o_33_2127, by decide⟩,
    ⟨33, 652, 284, 2128, 479, 1928, 2053, K.i_33_652, K.i_33_284, K.o_33_2128, by decide⟩,
    ⟨33, 652, 284, 2156, 479, 1872, 2081, K.i_33_652, K.i_33_284, K.o_33_2156, by decide⟩]

private def labels32 : List (Nat × Nat) := [
  (479, 1025), (479, 1108), (479, 1140), (479, 1147), (479, 1314), (479, 1488),
  (479, 1512), (479, 1513), (479, 1521), (479, 1535), (479, 1574), (479, 1584),
  (479, 1600), (479, 1638), (479, 1641), (479, 1649), (479, 1653), (479, 1665),
  (479, 1666), (479, 1676), (479, 1677), (479, 1679), (479, 1684), (479, 1685),
  (479, 1691), (479, 1700), (479, 1713), (479, 1714), (479, 1715), (479, 1721),
  (479, 1732), (479, 1741), (479, 1863), (479, 1864), (479, 1899), (479, 1901),
  (479, 2051), (479, 2052), (479, 2053), (479, 2081)]

private def chunk33 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 652, 284, 2151, 479, 1879, 2085, K.i_33_652, K.i_33_284, K.o_33_2151, by decide⟩,
    ⟨33, 652, 284, 2153, 479, 1878, 2087, K.i_33_652, K.i_33_284, K.o_33_2153, by decide⟩,
    ⟨33, 652, 284, 2001, 479, 1747, 2115, K.i_33_652, K.i_33_284, K.o_33_2001, by decide⟩,
    ⟨33, 652, 284, 1965, 479, 1765, 2133, K.i_33_652, K.i_33_284, K.o_33_1965, by decide⟩,
    ⟨33, 1488, 284, 654, 481, 1963, 1688, K.i_33_1488, K.i_33_284, K.o_33_654, by decide⟩,
    ⟨33, 1488, 172, 383, 481, 1589, 1716, K.i_33_1488, K.i_33_172, K.o_33_383, by decide⟩,
    ⟨33, 1488, 284, 655, 482, 1963, 1686, K.i_33_1488, K.i_33_284, K.o_33_655, by decide⟩,
    ⟨33, 1488, 652, 281, 482, 1966, 1689, K.i_33_1488, K.i_33_652, K.o_33_281, by decide⟩,
    ⟨33, 1488, 172, 381, 482, 1589, 1717, K.i_33_1488, K.i_33_172, K.o_33_381, by decide⟩,
    ⟨33, 1488, 659, 143, 483, 1831, 1954, K.i_33_1488, K.i_33_659, K.o_33_143, by decide⟩,
    ⟨33, 1488, 284, 2096, 484, 1437, 859, K.i_33_1488, K.i_33_284, K.o_33_2096, by decide⟩,
    ⟨33, 1488, 652, 2096, 484, 863, 984, K.i_33_1488, K.i_33_652, K.o_33_2096, by decide⟩,
    ⟨33, 1488, 659, 2096, 484, 840, 991, K.i_33_1488, K.i_33_659, K.o_33_2096, by decide⟩,
    ⟨33, 1535, 659, 2032, 484, 823, 1028, K.i_33_1535, K.i_33_659, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 172, 2096, 484, 1085, 1233, K.i_33_1488, K.i_33_172, K.o_33_2096, by decide⟩,
    ⟨33, 1535, 0, 2032, 484, 1139, 1368, K.i_33_1535, K.i_33_0, K.o_33_2032, by decide⟩,
    ⟨33, 1488, 659, 292, 484, 1955, 1680, K.i_33_1488, K.i_33_659, K.o_33_292, by decide⟩,
    ⟨33, 1488, 284, 648, 484, 1963, 1691, K.i_33_1488, K.i_33_284, K.o_33_648, by decide⟩,
    ⟨33, 1488, 41, 405, 484, 1477, 1934, K.i_33_1488, K.i_33_41, K.o_33_405, by decide⟩,
    ⟨33, 1535, 0, 608, 484, 1899, 2032, K.i_33_1535, K.i_33_0, K.o_33_608, by decide⟩,
    ⟨33, 1488, 0, 608, 484, 1882, 2096, K.i_33_1488, K.i_33_0, K.o_33_608, by decide⟩,
    ⟨33, 1535, 0, 802, 733, 1496, 39, K.i_33_1535, K.i_33_0, K.o_33_802, by decide⟩,
    ⟨33, 1535, 284, 802, 733, 1777, 323, K.i_33_1535, K.i_33_284, K.o_33_802, by decide⟩,
    ⟨33, 1535, 659, 802, 733, 2152, 698, K.i_33_1535, K.i_33_659, K.o_33_802, by decide⟩,
    ⟨578, 886, 16, 1617, 734, 1668, 215, K.i_578_886, K.i_578_16, K.o_578_1617, by decide⟩,
    ⟨33, 1488, 41, 808, 740, 1507, 30, K.i_33_1488, K.i_33_41, K.o_33_808, by decide⟩,
    ⟨33, 1488, 41, 791, 740, 1490, 40, K.i_33_1488, K.i_33_41, K.o_33_791, by decide⟩,
    ⟨33, 1488, 0, 740, 740, 1488, 41, K.i_33_1488, K.i_33_0, K.o_33_740, by decide⟩,
    ⟨33, 1488, 41, 748, 740, 1537, 60, K.i_33_1488, K.i_33_41, K.o_33_748, by decide⟩,
    ⟨33, 1488, 41, 740, 740, 1529, 79, K.i_33_1488, K.i_33_41, K.o_33_740, by decide⟩,
    ⟨33, 1488, 41, 963, 740, 1671, 197, K.i_33_1488, K.i_33_41, K.o_33_963, by decide⟩,
    ⟨33, 1488, 41, 952, 740, 1651, 201, K.i_33_1488, K.i_33_41, K.o_33_952, by decide⟩,
    ⟨33, 1488, 41, 892, 740, 1681, 231, K.i_33_1488, K.i_33_41, K.o_33_892, by decide⟩,
    ⟨33, 1488, 41, 893, 740, 1682, 232, K.i_33_1488, K.i_33_41, K.o_33_893, by decide⟩,
    ⟨33, 1488, 41, 1009, 740, 1717, 267, K.i_33_1488, K.i_33_41, K.o_33_1009, by decide⟩,
    ⟨33, 1488, 41, 1033, 740, 1732, 282, K.i_33_1488, K.i_33_41, K.o_33_1033, by decide⟩,
    ⟨33, 1488, 41, 1106, 740, 1805, 328, K.i_33_1488, K.i_33_41, K.o_33_1106, by decide⟩,
    ⟨33, 1488, 41, 1096, 740, 1795, 345, K.i_33_1488, K.i_33_41, K.o_33_1096, by decide⟩,
    ⟨33, 1488, 41, 1090, 740, 1798, 348, K.i_33_1488, K.i_33_41, K.o_33_1090, by decide⟩,
    ⟨33, 1488, 41, 1089, 740, 1797, 350, K.i_33_1488, K.i_33_41, K.o_33_1089, by decide⟩]

private def labels33 : List (Nat × Nat) := [
  (479, 2085), (479, 2087), (479, 2115), (479, 2133), (481, 1688), (481, 1716),
  (482, 1686), (482, 1689), (482, 1717), (483, 1954), (484, 859), (484, 984),
  (484, 991), (484, 1028), (484, 1233), (484, 1368), (484, 1680), (484, 1691),
  (484, 1934), (484, 2032), (484, 2096), (733, 39), (733, 323), (733, 698),
  (734, 215), (740, 30), (740, 40), (740, 41), (740, 60), (740, 79),
  (740, 197), (740, 201), (740, 231), (740, 232), (740, 267), (740, 282),
  (740, 328), (740, 345), (740, 348), (740, 350)]

private def chunk34 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨20, 1833, 786, 76, 740, 1841, 391, K.i_20_1833, K.i_20_786, K.o_20_76, by decide⟩,
    ⟨33, 1488, 41, 1184, 740, 1883, 406, K.i_33_1488, K.i_33_41, K.o_33_1184, by decide⟩,
    ⟨33, 1488, 41, 1176, 740, 1875, 428, K.i_33_1488, K.i_33_41, K.o_33_1176, by decide⟩,
    ⟨33, 1488, 41, 1135, 740, 1924, 474, K.i_33_1488, K.i_33_41, K.o_33_1135, by decide⟩,
    ⟨33, 1488, 41, 1270, 740, 1978, 528, K.i_33_1488, K.i_33_41, K.o_33_1270, by decide⟩,
    ⟨33, 1488, 41, 1216, 740, 2005, 555, K.i_33_1488, K.i_33_41, K.o_33_1216, by decide⟩,
    ⟨33, 1488, 41, 1215, 740, 2004, 557, K.i_33_1488, K.i_33_41, K.o_33_1215, by decide⟩,
    ⟨33, 1488, 41, 1344, 740, 2043, 569, K.i_33_1488, K.i_33_41, K.o_33_1344, by decide⟩,
    ⟨33, 1488, 41, 1347, 740, 2046, 572, K.i_33_1488, K.i_33_41, K.o_33_1347, by decide⟩,
    ⟨33, 1488, 41, 1339, 740, 2038, 588, K.i_33_1488, K.i_33_41, K.o_33_1339, by decide⟩,
    ⟨33, 1488, 41, 1340, 740, 2039, 589, K.i_33_1488, K.i_33_41, K.o_33_1340, by decide⟩,
    ⟨33, 1488, 41, 1405, 740, 2113, 663, K.i_33_1488, K.i_33_41, K.o_33_1405, by decide⟩,
    ⟨33, 1488, 41, 1434, 740, 2133, 686, K.i_33_1488, K.i_33_41, K.o_33_1434, by decide⟩,
    ⟨33, 1488, 41, 1443, 740, 2142, 695, K.i_33_1488, K.i_33_41, K.o_33_1443, by decide⟩,
    ⟨33, 1488, 41, 1441, 740, 2149, 699, K.i_33_1488, K.i_33_41, K.o_33_1441, by decide⟩,
    ⟨33, 1488, 41, 1380, 740, 2160, 713, K.i_33_1488, K.i_33_41, K.o_33_1380, by decide⟩,
    ⟨33, 1488, 172, 774, 741, 1693, 220, K.i_33_1488, K.i_33_172, K.o_33_774, by decide⟩,
    ⟨33, 1488, 652, 774, 741, 2173, 727, K.i_33_1488, K.i_33_652, K.o_33_774, by decide⟩,
    ⟨33, 1488, 172, 775, 743, 1692, 221, K.i_33_1488, K.i_33_172, K.o_33_775, by decide⟩,
    ⟨33, 1488, 659, 1399, 743, 1831, 357, K.i_33_1488, K.i_33_659, K.o_33_1399, by decide⟩,
    ⟨33, 1488, 659, 775, 743, 2179, 705, K.i_33_1488, K.i_33_659, K.o_33_775, by decide⟩,
    ⟨33, 1535, 284, 800, 744, 1761, 309, K.i_33_1535, K.i_33_284, K.o_33_800, by decide⟩,
    ⟨33, 1535, 652, 1387, 744, 1855, 385, K.i_33_1535, K.i_33_652, K.o_33_1387, by decide⟩,
    ⟨33, 1535, 652, 800, 744, 2159, 680, K.i_33_1535, K.i_33_652, K.o_33_800, by decide⟩,
    ⟨33, 1535, 284, 799, 745, 1762, 311, K.i_33_1535, K.i_33_284, K.o_33_799, by decide⟩,
    ⟨33, 1535, 652, 1388, 745, 1855, 386, K.i_33_1535, K.i_33_652, K.o_33_1388, by decide⟩,
    ⟨33, 1535, 652, 799, 745, 2157, 679, K.i_33_1535, K.i_33_652, K.o_33_799, by decide⟩,
    ⟨33, 1535, 652, 1386, 746, 1855, 384, K.i_33_1535, K.i_33_652, K.o_33_1386, by decide⟩,
    ⟨33, 1488, 172, 765, 750, 1675, 238, K.i_33_1488, K.i_33_172, K.o_33_765, by decide⟩,
    ⟨33, 1535, 284, 785, 750, 1767, 303, K.i_33_1535, K.i_33_284, K.o_33_785, by decide⟩,
    ⟨33, 1535, 652, 785, 750, 2138, 701, K.i_33_1535, K.i_33_652, K.o_33_785, by decide⟩,
    ⟨33, 1488, 652, 765, 750, 2182, 718, K.i_33_1488, K.i_33_652, K.o_33_765, by decide⟩,
    ⟨33, 1488, 659, 1380, 751, 1831, 368, K.i_33_1488, K.i_33_659, K.o_33_1380, by decide⟩,
    ⟨33, 1535, 652, 791, 753, 2141, 698, K.i_33_1535, K.i_33_652, K.o_33_791, by decide⟩,
    ⟨33, 1488, 172, 734, 757, 1637, 204, K.i_33_1488, K.i_33_172, K.o_33_734, by decide⟩,
    ⟨33, 1488, 284, 734, 757, 1737, 307, K.i_33_1488, K.i_33_284, K.o_33_734, by decide⟩,
    ⟨33, 1488, 659, 734, 757, 2121, 691, K.i_33_1488, K.i_33_659, K.o_33_734, by decide⟩,
    ⟨33, 1535, 0, 776, 759, 1522, 13, K.i_33_1535, K.i_33_0, K.o_33_776, by decide⟩,
    ⟨33, 1535, 284, 776, 759, 1722, 294, K.i_33_1535, K.i_33_284, K.o_33_776, by decide⟩,
    ⟨578, 2152, 886, 127, 759, 2025, 597, K.i_578_2152, K.i_578_886, K.o_578_127, by decide⟩]

private def labels34 : List (Nat × Nat) := [
  (740, 391), (740, 406), (740, 428), (740, 474), (740, 528), (740, 555),
  (740, 557), (740, 569), (740, 572), (740, 588), (740, 589), (740, 663),
  (740, 686), (740, 695), (740, 699), (740, 713), (741, 220), (741, 727),
  (743, 221), (743, 357), (743, 705), (744, 309), (744, 385), (744, 680),
  (745, 311), (745, 386), (745, 679), (746, 384), (750, 238), (750, 303),
  (750, 701), (750, 718), (751, 368), (753, 698), (757, 204), (757, 307),
  (757, 691), (759, 13), (759, 294), (759, 597)]

private def chunk35 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 652, 776, 759, 2174, 665, K.i_33_1535, K.i_33_652, K.o_33_776, by decide⟩,
    ⟨33, 1535, 0, 775, 760, 1523, 12, K.i_33_1535, K.i_33_0, K.o_33_775, by decide⟩,
    ⟨33, 1535, 659, 1416, 760, 1848, 340, K.i_33_1535, K.i_33_659, K.o_33_1416, by decide⟩,
    ⟨33, 1488, 659, 1416, 760, 1831, 404, K.i_33_1488, K.i_33_659, K.o_33_1416, by decide⟩,
    ⟨33, 1535, 652, 775, 760, 2172, 664, K.i_33_1535, K.i_33_652, K.o_33_775, by decide⟩,
    ⟨33, 1535, 659, 775, 760, 2179, 671, K.i_33_1535, K.i_33_659, K.o_33_775, by decide⟩,
    ⟨33, 1488, 172, 930, 761, 1589, 160, K.i_33_1488, K.i_33_172, K.o_33_930, by decide⟩,
    ⟨33, 1535, 284, 774, 761, 1724, 295, K.i_33_1535, K.i_33_284, K.o_33_774, by decide⟩,
    ⟨33, 1535, 652, 774, 761, 2173, 663, K.i_33_1535, K.i_33_652, K.o_33_774, by decide⟩,
    ⟨33, 1535, 659, 774, 761, 2180, 670, K.i_33_1535, K.i_33_659, K.o_33_774, by decide⟩,
    ⟨33, 1488, 284, 735, 762, 1745, 311, K.i_33_1488, K.i_33_284, K.o_33_735, by decide⟩,
    ⟨578, 2152, 886, 121, 765, 2040, 618, K.i_578_2152, K.i_578_886, K.o_578_121, by decide⟩,
    ⟨33, 1535, 652, 1416, 767, 1855, 324, K.i_33_1535, K.i_33_652, K.o_33_1416, by decide⟩,
    ⟨33, 1488, 652, 1416, 767, 1811, 388, K.i_33_1488, K.i_33_652, K.o_33_1416, by decide⟩,
    ⟨33, 1535, 652, 768, 767, 2179, 648, K.i_33_1535, K.i_33_652, K.o_33_768, by decide⟩,
    ⟨33, 1535, 284, 765, 770, 1706, 286, K.i_33_1535, K.i_33_284, K.o_33_765, by decide⟩,
    ⟨33, 1488, 652, 748, 770, 2118, 701, K.i_33_1488, K.i_33_652, K.o_33_748, by decide⟩,
    ⟨20, 1833, 730, 76, 771, 1841, 335, K.i_20_1833, K.i_20_730, K.o_20_76, by decide⟩,
    ⟨33, 1535, 0, 841, 772, 1604, 105, K.i_33_1535, K.i_33_0, K.o_33_841, by decide⟩,
    ⟨33, 1535, 0, 842, 772, 1602, 106, K.i_33_1535, K.i_33_0, K.o_33_842, by decide⟩,
    ⟨33, 1535, 0, 940, 772, 1676, 177, K.i_33_1535, K.i_33_0, K.o_33_940, by decide⟩,
    ⟨33, 1535, 0, 939, 772, 1675, 179, K.i_33_1535, K.i_33_0, K.o_33_939, by decide⟩,
    ⟨33, 1535, 0, 969, 772, 1624, 200, K.i_33_1535, K.i_33_0, K.o_33_969, by decide⟩,
    ⟨33, 1535, 0, 964, 772, 1628, 201, K.i_33_1535, K.i_33_0, K.o_33_964, by decide⟩,
    ⟨33, 1535, 0, 963, 772, 1627, 203, K.i_33_1535, K.i_33_0, K.o_33_963, by decide⟩,
    ⟨33, 1535, 0, 952, 772, 1634, 207, K.i_33_1535, K.i_33_0, K.o_33_952, by decide⟩,
    ⟨33, 1535, 0, 946, 772, 1637, 210, K.i_33_1535, K.i_33_0, K.o_33_946, by decide⟩,
    ⟨33, 1535, 0, 1003, 772, 1766, 267, K.i_33_1535, K.i_33_0, K.o_33_1003, by decide⟩,
    ⟨33, 1535, 0, 1105, 772, 1841, 333, K.i_33_1535, K.i_33_0, K.o_33_1105, by decide⟩,
    ⟨33, 1535, 0, 1106, 772, 1839, 334, K.i_33_1535, K.i_33_0, K.o_33_1106, by decide⟩,
    ⟨33, 1535, 0, 1084, 772, 1847, 348, K.i_33_1535, K.i_33_0, K.o_33_1084, by decide⟩,
    ⟨33, 1535, 0, 1122, 772, 1804, 353, K.i_33_1535, K.i_33_0, K.o_33_1122, by decide⟩,
    ⟨33, 1535, 0, 1079, 772, 1812, 388, K.i_33_1535, K.i_33_0, K.o_33_1079, by decide⟩,
    ⟨33, 1535, 0, 1183, 772, 1919, 420, K.i_33_1535, K.i_33_0, K.o_33_1183, by decide⟩,
    ⟨33, 1535, 0, 1184, 772, 1917, 421, K.i_33_1535, K.i_33_0, K.o_33_1184, by decide⟩,
    ⟨33, 1535, 0, 1135, 772, 1907, 480, K.i_33_1535, K.i_33_0, K.o_33_1135, by decide⟩,
    ⟨33, 1535, 0, 1270, 772, 1961, 534, K.i_33_1535, K.i_33_0, K.o_33_1270, by decide⟩,
    ⟨33, 1535, 0, 1339, 772, 2102, 567, K.i_33_1535, K.i_33_0, K.o_33_1339, by decide⟩,
    ⟨33, 1535, 0, 1347, 772, 2083, 578, K.i_33_1535, K.i_33_0, K.o_33_1347, by decide⟩,
    ⟨33, 1535, 0, 1344, 772, 2080, 584, K.i_33_1535, K.i_33_0, K.o_33_1344, by decide⟩]

private def labels35 : List (Nat × Nat) := [
  (759, 665), (760, 12), (760, 340), (760, 404), (760, 664), (760, 671),
  (761, 160), (761, 295), (761, 663), (761, 670), (762, 311), (765, 618),
  (767, 324), (767, 388), (767, 648), (770, 286), (770, 701), (771, 335),
  (772, 105), (772, 106), (772, 177), (772, 179), (772, 200), (772, 201),
  (772, 203), (772, 207), (772, 210), (772, 267), (772, 333), (772, 334),
  (772, 348), (772, 353), (772, 388), (772, 420), (772, 421), (772, 480),
  (772, 534), (772, 567), (772, 578), (772, 584)]

private def chunk36 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 0, 1434, 772, 2116, 701, K.i_33_1535, K.i_33_0, K.o_33_1434, by decide⟩,
    ⟨33, 1535, 0, 1387, 772, 2159, 705, K.i_33_1535, K.i_33_0, K.o_33_1387, by decide⟩,
    ⟨33, 1535, 0, 1399, 772, 2135, 717, K.i_33_1535, K.i_33_0, K.o_33_1399, by decide⟩,
    ⟨33, 1535, 0, 1378, 772, 2150, 723, K.i_33_1535, K.i_33_0, K.o_33_1378, by decide⟩,
    ⟨33, 1535, 0, 1377, 772, 2149, 725, K.i_33_1535, K.i_33_0, K.o_33_1377, by decide⟩,
    ⟨33, 1535, 652, 1425, 776, 1855, 333, K.i_33_1535, K.i_33_652, K.o_33_1425, by decide⟩,
    ⟨33, 1488, 652, 1425, 776, 1811, 397, K.i_33_1488, K.i_33_652, K.o_33_1425, by decide⟩,
    ⟨33, 1488, 284, 740, 778, 1731, 322, K.i_33_1488, K.i_33_284, K.o_33_740, by decide⟩,
    ⟨33, 1488, 652, 740, 778, 2129, 690, K.i_33_1488, K.i_33_652, K.o_33_740, by decide⟩,
    ⟨33, 1488, 659, 740, 778, 2106, 697, K.i_33_1488, K.i_33_659, K.o_33_740, by decide⟩,
    ⟨33, 1488, 284, 1033, 779, 1963, 525, K.i_33_1488, K.i_33_284, K.o_33_1033, by decide⟩,
    ⟨578, 786, 0, 1579, 786, 1579, 97, K.i_578_786, K.i_578_0, K.o_578_1579, by decide⟩,
    ⟨33, 1488, 659, 1443, 787, 1831, 350, K.i_33_1488, K.i_33_659, K.o_33_1443, by decide⟩,
    ⟨33, 1535, 659, 1443, 787, 1848, 367, K.i_33_1535, K.i_33_659, K.o_33_1443, by decide⟩,
    ⟨33, 1488, 0, 969, 789, 1668, 180, K.i_33_1488, K.i_33_0, K.o_33_969, by decide⟩,
    ⟨33, 1488, 0, 963, 789, 1671, 183, K.i_33_1488, K.i_33_0, K.o_33_963, by decide⟩,
    ⟨33, 1488, 0, 964, 789, 1672, 184, K.i_33_1488, K.i_33_0, K.o_33_964, by decide⟩,
    ⟨33, 1488, 0, 940, 789, 1639, 241, K.i_33_1488, K.i_33_0, K.o_33_940, by decide⟩,
    ⟨33, 1488, 0, 1009, 789, 1717, 310, K.i_33_1488, K.i_33_0, K.o_33_1009, by decide⟩,
    ⟨33, 1488, 0, 1059, 789, 1839, 351, K.i_33_1488, K.i_33_0, K.o_33_1059, by decide⟩,
    ⟨33, 1488, 0, 1096, 789, 1795, 388, K.i_33_1488, K.i_33_0, K.o_33_1096, by decide⟩,
    ⟨33, 1488, 0, 1105, 789, 1804, 397, K.i_33_1488, K.i_33_0, K.o_33_1105, by decide⟩,
    ⟨33, 1488, 0, 1135, 789, 1924, 436, K.i_33_1488, K.i_33_0, K.o_33_1135, by decide⟩,
    ⟨33, 1488, 0, 1176, 789, 1875, 468, K.i_33_1488, K.i_33_0, K.o_33_1176, by decide⟩,
    ⟨33, 1488, 0, 1183, 789, 1882, 484, K.i_33_1488, K.i_33_0, K.o_33_1183, by decide⟩,
    ⟨33, 1488, 0, 1270, 789, 1978, 490, K.i_33_1488, K.i_33_0, K.o_33_1270, by decide⟩,
    ⟨33, 1488, 0, 1339, 789, 2038, 631, K.i_33_1488, K.i_33_0, K.o_33_1339, by decide⟩,
    ⟨33, 1488, 0, 1340, 789, 2039, 632, K.i_33_1488, K.i_33_0, K.o_33_1340, by decide⟩,
    ⟨33, 1488, 0, 1347, 789, 2046, 639, K.i_33_1488, K.i_33_0, K.o_33_1347, by decide⟩,
    ⟨33, 1488, 0, 1344, 789, 2043, 645, K.i_33_1488, K.i_33_0, K.o_33_1344, by decide⟩,
    ⟨33, 1488, 0, 1451, 789, 2159, 671, K.i_33_1488, K.i_33_0, K.o_33_1451, by decide⟩,
    ⟨33, 1488, 0, 1387, 789, 2176, 688, K.i_33_1488, K.i_33_0, K.o_33_1387, by decide⟩,
    ⟨33, 1488, 0, 1405, 789, 2113, 706, K.i_33_1488, K.i_33_0, K.o_33_1405, by decide⟩,
    ⟨33, 1488, 652, 791, 790, 2141, 651, K.i_33_1488, K.i_33_652, K.o_33_791, by decide⟩,
    ⟨591, 791, 0, 2014, 791, 2014, 525, K.i_591_791, K.i_591_0, K.o_591_2014, by decide⟩,
    ⟨591, 791, 0, 2036, 791, 2036, 637, K.i_591_791, K.i_591_0, K.o_591_2036, by decide⟩,
    ⟨33, 1488, 172, 964, 792, 1589, 86, K.i_33_1488, K.i_33_172, K.o_33_964, by decide⟩,
    ⟨33, 1488, 659, 1451, 792, 1831, 328, K.i_33_1488, K.i_33_659, K.o_33_1451, by decide⟩,
    ⟨33, 1535, 659, 1451, 792, 1848, 372, K.i_33_1535, K.i_33_659, K.o_33_1451, by decide⟩,
    ⟨33, 1488, 172, 805, 794, 1671, 170, K.i_33_1488, K.i_33_172, K.o_33_805, by decide⟩]

private def labels36 : List (Nat × Nat) := [
  (772, 701), (772, 705), (772, 717), (772, 723), (772, 725), (776, 333),
  (776, 397), (778, 322), (778, 690), (778, 697), (779, 525), (786, 97),
  (787, 350), (787, 367), (789, 180), (789, 183), (789, 184), (789, 241),
  (789, 310), (789, 351), (789, 388), (789, 397), (789, 436), (789, 468),
  (789, 484), (789, 490), (789, 631), (789, 632), (789, 639), (789, 645),
  (789, 671), (789, 688), (789, 706), (790, 651), (791, 525), (791, 637),
  (792, 86), (792, 328), (792, 372), (794, 170)]

private def chunk37 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 284, 805, 794, 1774, 270, K.i_33_1488, K.i_33_284, K.o_33_805, by decide⟩,
    ⟨33, 1488, 652, 1443, 794, 1811, 334, K.i_33_1488, K.i_33_652, K.o_33_1443, by decide⟩,
    ⟨33, 1535, 652, 1443, 794, 1855, 351, K.i_33_1535, K.i_33_652, K.o_33_1443, by decide⟩,
    ⟨33, 1488, 652, 805, 794, 2142, 668, K.i_33_1488, K.i_33_652, K.o_33_805, by decide⟩,
    ⟨33, 1535, 284, 740, 795, 1731, 258, K.i_33_1535, K.i_33_284, K.o_33_740, by decide⟩,
    ⟨33, 1535, 652, 740, 795, 2129, 710, K.i_33_1535, K.i_33_652, K.o_33_740, by decide⟩,
    ⟨33, 1488, 172, 802, 797, 1665, 167, K.i_33_1488, K.i_33_172, K.o_33_802, by decide⟩,
    ⟨33, 1488, 284, 802, 797, 1777, 276, K.i_33_1488, K.i_33_284, K.o_33_802, by decide⟩,
    ⟨33, 1488, 659, 802, 797, 2152, 651, K.i_33_1488, K.i_33_659, K.o_33_802, by decide⟩,
    ⟨33, 1535, 652, 1441, 798, 1855, 358, K.i_33_1535, K.i_33_652, K.o_33_1441, by decide⟩,
    ⟨33, 1488, 172, 809, 799, 1670, 162, K.i_33_1488, K.i_33_172, K.o_33_809, by decide⟩,
    ⟨33, 1488, 659, 809, 799, 2154, 649, K.i_33_1488, K.i_33_659, K.o_33_809, by decide⟩,
    ⟨33, 1488, 652, 809, 799, 2150, 669, K.i_33_1488, K.i_33_652, K.o_33_809, by decide⟩,
    ⟨33, 1488, 659, 808, 800, 2155, 648, K.i_33_1488, K.i_33_659, K.o_33_808, by decide⟩,
    ⟨33, 1488, 652, 808, 800, 2148, 671, K.i_33_1488, K.i_33_652, K.o_33_808, by decide⟩,
    ⟨33, 1488, 659, 1434, 805, 1831, 341, K.i_33_1488, K.i_33_659, K.o_33_1434, by decide⟩,
    ⟨33, 1535, 659, 964, 814, 1990, 617, K.i_33_1535, K.i_33_659, K.o_33_964, by decide⟩,
    ⟨33, 1488, 284, 1096, 815, 1963, 588, K.i_33_1488, K.i_33_284, K.o_33_1096, by decide⟩,
    ⟨33, 1535, 652, 963, 815, 1984, 609, K.i_33_1535, K.i_33_652, K.o_33_963, by decide⟩,
    ⟨33, 1535, 659, 963, 815, 1991, 616, K.i_33_1535, K.i_33_659, K.o_33_963, by decide⟩,
    ⟨33, 1488, 652, 1216, 816, 1811, 440, K.i_33_1488, K.i_33_652, K.o_33_1216, by decide⟩,
    ⟨33, 1535, 652, 1216, 816, 1855, 484, K.i_33_1535, K.i_33_652, K.o_33_1216, by decide⟩,
    ⟨33, 1488, 284, 1089, 817, 1963, 593, K.i_33_1488, K.i_33_284, K.o_33_1089, by decide⟩,
    ⟨33, 1488, 652, 1215, 818, 1811, 439, K.i_33_1488, K.i_33_652, K.o_33_1215, by decide⟩,
    ⟨33, 1488, 284, 1090, 818, 1963, 591, K.i_33_1488, K.i_33_284, K.o_33_1090, by decide⟩,
    ⟨33, 1488, 652, 939, 819, 2008, 640, K.i_33_1488, K.i_33_652, K.o_33_939, by decide⟩,
    ⟨33, 1488, 652, 940, 821, 2007, 641, K.i_33_1488, K.i_33_652, K.o_33_940, by decide⟩,
    ⟨33, 1488, 284, 1106, 822, 1963, 571, K.i_33_1488, K.i_33_284, K.o_33_1106, by decide⟩,
    ⟨33, 1535, 284, 1106, 822, 1980, 615, K.i_33_1535, K.i_33_284, K.o_33_1106, by decide⟩,
    ⟨33, 1488, 652, 930, 828, 2017, 631, K.i_33_1488, K.i_33_652, K.o_33_930, by decide⟩,
    ⟨33, 1488, 659, 930, 828, 2006, 647, K.i_33_1488, K.i_33_659, K.o_33_930, by decide⟩,
    ⟨33, 1488, 659, 1215, 829, 1831, 446, K.i_33_1488, K.i_33_659, K.o_33_1215, by decide⟩,
    ⟨33, 1488, 659, 1216, 830, 1831, 444, K.i_33_1488, K.i_33_659, K.o_33_1216, by decide⟩,
    ⟨33, 1535, 659, 1216, 830, 1848, 464, K.i_33_1535, K.i_33_659, K.o_33_1216, by decide⟩,
    ⟨33, 1535, 284, 1084, 830, 1980, 596, K.i_33_1535, K.i_33_284, K.o_33_1084, by decide⟩,
    ⟨33, 1535, 652, 946, 832, 1974, 619, K.i_33_1535, K.i_33_652, K.o_33_946, by decide⟩,
    ⟨33, 1535, 652, 952, 835, 1977, 616, K.i_33_1535, K.i_33_652, K.o_33_952, by decide⟩,
    ⟨33, 1535, 652, 940, 838, 2007, 577, K.i_33_1535, K.i_33_652, K.o_33_940, by decide⟩,
    ⟨33, 1535, 652, 939, 839, 2008, 576, K.i_33_1535, K.i_33_652, K.o_33_939, by decide⟩,
    ⟨33, 1488, 652, 891, 840, 1948, 601, K.i_33_1488, K.i_33_652, K.o_33_891, by decide⟩]

private def labels37 : List (Nat × Nat) := [
  (794, 270), (794, 334), (794, 351), (794, 668), (795, 258), (795, 710),
  (797, 167), (797, 276), (797, 651), (798, 358), (799, 162), (799, 649),
  (799, 669), (800, 648), (800, 671), (805, 341), (814, 617), (815, 588),
  (815, 609), (815, 616), (816, 440), (816, 484), (817, 593), (818, 439),
  (818, 591), (819, 640), (821, 641), (822, 571), (822, 615), (828, 631),
  (828, 647), (829, 446), (830, 444), (830, 464), (830, 596), (832, 619),
  (835, 616), (838, 577), (839, 576), (840, 601)]

private def chunk38 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 659, 891, 840, 1955, 608, K.i_33_1488, K.i_33_659, K.o_33_891, by decide⟩,
    ⟨33, 1488, 652, 893, 841, 1949, 600, K.i_33_1488, K.i_33_652, K.o_33_893, by decide⟩,
    ⟨33, 1535, 659, 1255, 842, 1848, 422, K.i_33_1535, K.i_33_659, K.o_33_1255, by decide⟩,
    ⟨33, 1488, 652, 1255, 846, 1811, 470, K.i_33_1488, K.i_33_652, K.o_33_1255, by decide⟩,
    ⟨33, 1535, 284, 930, 848, 1784, 442, K.i_33_1535, K.i_33_284, K.o_33_930, by decide⟩,
    ⟨33, 1535, 659, 930, 848, 2006, 583, K.i_33_1535, K.i_33_659, K.o_33_930, by decide⟩,
    ⟨33, 1535, 284, 1133, 849, 1980, 642, K.i_33_1535, K.i_33_284, K.o_33_1133, by decide⟩,
    ⟨33, 1488, 284, 946, 869, 1849, 447, K.i_33_1488, K.i_33_284, K.o_33_946, by decide⟩,
    ⟨33, 1488, 659, 946, 869, 1981, 579, K.i_33_1488, K.i_33_659, K.o_33_946, by decide⟩,
    ⟨33, 1488, 652, 1270, 870, 1811, 413, K.i_33_1488, K.i_33_652, K.o_33_1270, by decide⟩,
    ⟨33, 1488, 652, 952, 872, 1977, 572, K.i_33_1488, K.i_33_652, K.o_33_952, by decide⟩,
    ⟨33, 1488, 659, 952, 872, 1984, 576, K.i_33_1488, K.i_33_659, K.o_33_952, by decide⟩,
    ⟨33, 1488, 659, 963, 876, 1991, 572, K.i_33_1488, K.i_33_659, K.o_33_963, by decide⟩,
    ⟨33, 1535, 284, 1079, 876, 1980, 588, K.i_33_1535, K.i_33_284, K.o_33_1079, by decide⟩,
    ⟨33, 1488, 652, 963, 876, 1984, 592, K.i_33_1488, K.i_33_652, K.o_33_963, by decide⟩,
    ⟨33, 1488, 659, 964, 878, 1990, 570, K.i_33_1488, K.i_33_659, K.o_33_964, by decide⟩,
    ⟨33, 1488, 659, 969, 879, 1994, 569, K.i_33_1488, K.i_33_659, K.o_33_969, by decide⟩,
    ⟨33, 1488, 659, 1270, 884, 1831, 417, K.i_33_1488, K.i_33_659, K.o_33_1270, by decide⟩,
    ⟨33, 1535, 659, 893, 885, 1953, 624, K.i_33_1535, K.i_33_659, K.o_33_893, by decide⟩,
    ⟨33, 1535, 652, 893, 885, 1949, 647, K.i_33_1535, K.i_33_652, K.o_33_893, by decide⟩,
    ⟨33, 1535, 659, 892, 886, 1954, 626, K.i_33_1535, K.i_33_659, K.o_33_892, by decide⟩,
    ⟨33, 1535, 652, 892, 886, 1947, 646, K.i_33_1535, K.i_33_652, K.o_33_892, by decide⟩,
    ⟨33, 1535, 659, 891, 887, 1955, 625, K.i_33_1535, K.i_33_659, K.o_33_891, by decide⟩,
    ⟨33, 1535, 652, 891, 887, 1948, 645, K.i_33_1535, K.i_33_652, K.o_33_891, by decide⟩,
    ⟨33, 1488, 284, 1176, 895, 1963, 671, K.i_33_1488, K.i_33_284, K.o_33_1176, by decide⟩,
    ⟨33, 1488, 652, 843, 897, 2086, 544, K.i_33_1488, K.i_33_652, K.o_33_843, by decide⟩,
    ⟨33, 1488, 659, 843, 897, 2093, 551, K.i_33_1488, K.i_33_659, K.o_33_843, by decide⟩,
    ⟨33, 1488, 284, 1184, 900, 1963, 649, K.i_33_1488, K.i_33_284, K.o_33_1184, by decide⟩,
    ⟨33, 1535, 284, 1184, 900, 1980, 693, K.i_33_1535, K.i_33_284, K.o_33_1184, by decide⟩,
    ⟨33, 1488, 284, 1183, 902, 1963, 648, K.i_33_1488, K.i_33_284, K.o_33_1183, by decide⟩,
    ⟨33, 1535, 284, 1183, 902, 1980, 695, K.i_33_1535, K.i_33_284, K.o_33_1183, by decide⟩,
    ⟨33, 1488, 659, 1340, 924, 1831, 316, K.i_33_1488, K.i_33_659, K.o_33_1340, by decide⟩,
    ⟨33, 1488, 659, 1339, 926, 1831, 315, K.i_33_1488, K.i_33_659, K.o_33_1339, by decide⟩,
    ⟨33, 1488, 659, 1347, 934, 1831, 299, K.i_33_1488, K.i_33_659, K.o_33_1347, by decide⟩,
    ⟨33, 1535, 284, 842, 936, 1872, 351, K.i_33_1535, K.i_33_284, K.o_33_842, by decide⟩,
    ⟨33, 1535, 659, 842, 936, 2094, 492, K.i_33_1535, K.i_33_659, K.o_33_842, by decide⟩,
    ⟨33, 1535, 652, 1344, 938, 1855, 252, K.i_33_1535, K.i_33_652, K.o_33_1344, by decide⟩,
    ⟨33, 1488, 652, 1344, 938, 1811, 316, K.i_33_1488, K.i_33_652, K.o_33_1344, by decide⟩,
    ⟨33, 1488, 652, 1347, 941, 1811, 319, K.i_33_1488, K.i_33_652, K.o_33_1347, by decide⟩,
    ⟨591, 791, 245, 1657, 959, 1731, 422, K.i_591_791, K.i_591_245, K.o_591_1657, by decide⟩]

private def labels38 : List (Nat × Nat) := [
  (840, 608), (841, 600), (842, 422), (846, 470), (848, 442), (848, 583),
  (849, 642), (869, 447), (869, 579), (870, 413), (872, 572), (872, 576),
  (876, 572), (876, 588), (876, 592), (878, 570), (879, 569), (884, 417),
  (885, 624), (885, 647), (886, 626), (886, 646), (887, 625), (887, 645),
  (895, 671), (897, 544), (897, 551), (900, 649), (900, 693), (902, 648),
  (902, 695), (924, 316), (926, 315), (934, 299), (936, 351), (936, 492),
  (938, 252), (938, 316), (941, 319), (959, 422)]

private def chunk39 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1488, 172, 1059, 961, 1839, 280, K.i_33_1488, K.i_33_172, K.o_33_1059, by decide⟩,
    ⟨33, 1488, 172, 1106, 961, 1805, 297, K.i_33_1488, K.i_33_172, K.o_33_1106, by decide⟩,
    ⟨33, 1488, 172, 1081, 961, 1789, 311, K.i_33_1488, K.i_33_172, K.o_33_1081, by decide⟩,
    ⟨33, 1488, 172, 1084, 961, 1783, 314, K.i_33_1488, K.i_33_172, K.o_33_1084, by decide⟩,
    ⟨33, 1488, 172, 1096, 961, 1795, 317, K.i_33_1488, K.i_33_172, K.o_33_1096, by decide⟩,
    ⟨33, 1488, 172, 1089, 961, 1797, 319, K.i_33_1488, K.i_33_172, K.o_33_1089, by decide⟩,
    ⟨33, 1488, 172, 1090, 961, 1798, 320, K.i_33_1488, K.i_33_172, K.o_33_1090, by decide⟩,
    ⟨33, 1488, 172, 1176, 961, 1875, 397, K.i_33_1488, K.i_33_172, K.o_33_1176, by decide⟩,
    ⟨33, 1488, 172, 1009, 961, 1717, 482, K.i_33_1488, K.i_33_172, K.o_33_1009, by decide⟩,
    ⟨33, 1488, 172, 1340, 961, 2039, 558, K.i_33_1488, K.i_33_172, K.o_33_1340, by decide⟩,
    ⟨33, 1488, 172, 1339, 961, 2038, 560, K.i_33_1488, K.i_33_172, K.o_33_1339, by decide⟩,
    ⟨33, 1488, 172, 1451, 961, 2159, 570, K.i_33_1488, K.i_33_172, K.o_33_1451, by decide⟩,
    ⟨33, 1488, 172, 1434, 961, 2133, 583, K.i_33_1488, K.i_33_172, K.o_33_1434, by decide⟩,
    ⟨33, 1488, 172, 1441, 961, 2149, 590, K.i_33_1488, K.i_33_172, K.o_33_1441, by decide⟩,
    ⟨33, 1488, 172, 1443, 961, 2142, 592, K.i_33_1488, K.i_33_172, K.o_33_1443, by decide⟩,
    ⟨33, 1488, 172, 1399, 961, 2179, 602, K.i_33_1488, K.i_33_172, K.o_33_1399, by decide⟩,
    ⟨33, 1488, 172, 1378, 961, 2167, 608, K.i_33_1488, K.i_33_172, K.o_33_1378, by decide⟩,
    ⟨33, 1488, 172, 1380, 961, 2160, 610, K.i_33_1488, K.i_33_172, K.o_33_1380, by decide⟩,
    ⟨33, 1488, 172, 1416, 961, 2115, 646, K.i_33_1488, K.i_33_172, K.o_33_1416, by decide⟩,
    ⟨33, 1488, 172, 1215, 961, 2004, 688, K.i_33_1488, K.i_33_172, K.o_33_1215, by decide⟩,
    ⟨33, 1488, 172, 1216, 961, 2005, 689, K.i_33_1488, K.i_33_172, K.o_33_1216, by decide⟩,
    ⟨20, 1833, 68, 924, 967, 1849, 278, K.i_20_1833, K.i_20_68, K.o_20_924, by decide⟩,
    ⟨591, 809, 245, 1657, 968, 1740, 413, K.i_591_809, K.i_591_245, K.o_591_1657, by decide⟩,
    ⟨33, 1535, 284, 1255, 974, 1980, 38, K.i_33_1535, K.i_33_284, K.o_33_1255, by decide⟩,
    ⟨33, 1488, 284, 1270, 983, 1978, 42, K.i_33_1488, K.i_33_284, K.o_33_1270, by decide⟩,
    ⟨33, 1488, 284, 1216, 983, 2005, 69, K.i_33_1488, K.i_33_284, K.o_33_1216, by decide⟩,
    ⟨33, 1488, 284, 1215, 983, 2004, 71, K.i_33_1488, K.i_33_284, K.o_33_1215, by decide⟩,
    ⟨33, 1488, 284, 1347, 983, 2046, 86, K.i_33_1488, K.i_33_284, K.o_33_1347, by decide⟩,
    ⟨33, 1488, 284, 1339, 983, 2038, 102, K.i_33_1488, K.i_33_284, K.o_33_1339, by decide⟩,
    ⟨33, 1488, 284, 1340, 983, 2039, 103, K.i_33_1488, K.i_33_284, K.o_33_1340, by decide⟩,
    ⟨33, 1488, 284, 1416, 983, 2115, 182, K.i_33_1488, K.i_33_284, K.o_33_1416, by decide⟩,
    ⟨33, 1488, 284, 1434, 983, 2133, 200, K.i_33_1488, K.i_33_284, K.o_33_1434, by decide⟩,
    ⟨33, 1488, 284, 1443, 983, 2142, 209, K.i_33_1488, K.i_33_284, K.o_33_1443, by decide⟩,
    ⟨33, 1488, 284, 1441, 983, 2149, 213, K.i_33_1488, K.i_33_284, K.o_33_1441, by decide⟩,
    ⟨33, 1488, 284, 1380, 983, 2160, 227, K.i_33_1488, K.i_33_284, K.o_33_1380, by decide⟩,
    ⟨33, 1488, 284, 1378, 983, 2167, 231, K.i_33_1488, K.i_33_284, K.o_33_1378, by decide⟩,
    ⟨33, 1488, 284, 1377, 983, 2166, 233, K.i_33_1488, K.i_33_284, K.o_33_1377, by decide⟩,
    ⟨33, 1488, 284, 1386, 983, 2175, 242, K.i_33_1488, K.i_33_284, K.o_33_1386, by decide⟩,
    ⟨33, 1535, 284, 1270, 994, 2011, 62, K.i_33_1535, K.i_33_284, K.o_33_1270, by decide⟩,
    ⟨33, 1535, 284, 1339, 1044, 2102, 122, K.i_33_1535, K.i_33_284, K.o_33_1339, by decide⟩]

private def labels39 : List (Nat × Nat) := [
  (961, 280), (961, 297), (961, 311), (961, 314), (961, 317), (961, 319),
  (961, 320), (961, 397), (961, 482), (961, 558), (961, 560), (961, 570),
  (961, 583), (961, 590), (961, 592), (961, 602), (961, 608), (961, 610),
  (961, 646), (961, 688), (961, 689), (967, 278), (968, 413), (974, 38),
  (983, 42), (983, 69), (983, 71), (983, 86), (983, 102), (983, 103),
  (983, 182), (983, 200), (983, 209), (983, 213), (983, 227), (983, 231),
  (983, 233), (983, 242), (994, 62), (1044, 122)]

private def chunk40 {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {P : Nat → Plane} (K : Known I P) : List (Obstruction I P) := [
    ⟨33, 1535, 284, 1344, 1044, 2080, 127, K.i_33_1535, K.i_33_284, K.o_33_1344, by decide⟩,
    ⟨33, 1535, 284, 1380, 1044, 2143, 163, K.i_33_1535, K.i_33_284, K.o_33_1380, by decide⟩,
    ⟨33, 1535, 284, 1379, 1044, 2148, 168, K.i_33_1535, K.i_33_284, K.o_33_1379, by decide⟩,
    ⟨33, 1535, 284, 1377, 1044, 2149, 169, K.i_33_1535, K.i_33_284, K.o_33_1377, by decide⟩,
    ⟨33, 1535, 284, 1378, 1044, 2150, 170, K.i_33_1535, K.i_33_284, K.o_33_1378, by decide⟩,
    ⟨33, 1535, 284, 1388, 1044, 2157, 177, K.i_33_1535, K.i_33_284, K.o_33_1388, by decide⟩,
    ⟨33, 1535, 284, 1386, 1044, 2158, 178, K.i_33_1535, K.i_33_284, K.o_33_1386, by decide⟩,
    ⟨33, 1535, 284, 1387, 1044, 2159, 179, K.i_33_1535, K.i_33_284, K.o_33_1387, by decide⟩,
    ⟨33, 1535, 284, 1399, 1044, 2135, 182, K.i_33_1535, K.i_33_284, K.o_33_1399, by decide⟩,
    ⟨33, 1535, 284, 1425, 1044, 2161, 208, K.i_33_1535, K.i_33_284, K.o_33_1425, by decide⟩,
    ⟨33, 1535, 284, 1434, 1044, 2116, 217, K.i_33_1535, K.i_33_284, K.o_33_1434, by decide⟩,
    ⟨33, 1535, 284, 1443, 1044, 2125, 226, K.i_33_1535, K.i_33_284, K.o_33_1443, by decide⟩,
    ⟨33, 1535, 284, 1441, 1044, 2132, 233, K.i_33_1535, K.i_33_284, K.o_33_1441, by decide⟩,
    ⟨33, 1488, 652, 1135, 1221, 1811, 116, K.i_33_1488, K.i_33_652, K.o_33_1135, by decide⟩,
    ⟨33, 1535, 652, 1135, 1221, 1855, 160, K.i_33_1535, K.i_33_652, K.o_33_1135, by decide⟩,
    ⟨591, 791, 245, 2014, 1226, 1731, 41, K.i_591_791, K.i_591_245, K.o_591_2014, by decide⟩,
    ⟨33, 1535, 659, 1135, 1235, 1848, 140, K.i_33_1535, K.i_33_659, K.o_33_1135, by decide⟩,
    ⟨33, 1488, 652, 1009, 1238, 1938, 233, K.i_33_1488, K.i_33_652, K.o_33_1009, by decide⟩,
    ⟨33, 1488, 659, 1009, 1238, 1918, 237, K.i_33_1488, K.i_33_659, K.o_33_1009, by decide⟩,
    ⟨591, 2145, 365, 944, 1240, 1887, 175, K.i_591_2145, K.i_591_365, K.o_591_944, by decide⟩,
    ⟨33, 1488, 659, 1176, 1249, 1831, 155, K.i_33_1488, K.i_33_659, K.o_33_1176, by decide⟩,
    ⟨33, 1535, 652, 1183, 1260, 1855, 91, K.i_33_1535, K.i_33_652, K.o_33_1183, by decide⟩,
    ⟨33, 1488, 652, 1183, 1260, 1811, 155, K.i_33_1488, K.i_33_652, K.o_33_1183, by decide⟩,
    ⟨33, 1488, 652, 1184, 1261, 1811, 153, K.i_33_1488, K.i_33_652, K.o_33_1184, by decide⟩,
    ⟨591, 791, 245, 2036, 1275, 1791, 150, K.i_591_791, K.i_591_245, K.o_591_2036, by decide⟩,
    ⟨33, 1488, 652, 1033, 1277, 1896, 167, K.i_33_1488, K.i_33_652, K.o_33_1033, by decide⟩,
    ⟨591, 809, 245, 2036, 1293, 1791, 141, K.i_591_809, K.i_591_245, K.o_591_2036, by decide⟩,
    ⟨33, 1488, 652, 1059, 1382, 1811, 31, K.i_33_1488, K.i_33_652, K.o_33_1059, by decide⟩,
    ⟨33, 1488, 659, 1081, 1382, 1846, 66, K.i_33_1488, K.i_33_659, K.o_33_1081, by decide⟩,
    ⟨33, 1535, 652, 1133, 1383, 1826, 41, K.i_33_1535, K.i_33_652, K.o_33_1133, by decide⟩,
    ⟨33, 1535, 659, 1079, 1392, 1848, 72, K.i_33_1535, K.i_33_659, K.o_33_1079, by decide⟩,
    ⟨33, 1535, 659, 1122, 1394, 1814, 37, K.i_33_1535, K.i_33_659, K.o_33_1122, by decide⟩,
    ⟨33, 1535, 652, 1079, 1399, 1855, 68, K.i_33_1535, K.i_33_652, K.o_33_1079, by decide⟩,
    ⟨33, 1488, 659, 1059, 1402, 1831, 38, K.i_33_1488, K.i_33_659, K.o_33_1059, by decide⟩,
    ⟨33, 1488, 659, 1096, 1403, 1840, 72, K.i_33_1488, K.i_33_659, K.o_33_1096, by decide⟩]

private def labels40 : List (Nat × Nat) := [
  (1044, 127), (1044, 163), (1044, 168), (1044, 169), (1044, 170), (1044, 177),
  (1044, 178), (1044, 179), (1044, 182), (1044, 208), (1044, 217), (1044, 226),
  (1044, 233), (1221, 116), (1221, 160), (1226, 41), (1235, 140), (1238, 233),
  (1238, 237), (1240, 175), (1249, 155), (1260, 91), (1260, 155), (1261, 153),
  (1275, 150), (1277, 167), (1293, 141), (1382, 31), (1382, 66), (1383, 41),
  (1392, 72), (1394, 37), (1399, 68), (1402, 38), (1403, 72)]

private def witnesses {Plane : Type} {I : Incidence (Fin 2187) Plane} {P : Nat → Plane}
    (K : Known I P) : List (Obstruction I P) :=
  [chunk0 K, chunk1 K, chunk2 K, chunk3 K, chunk4 K, chunk5 K, chunk6 K, chunk7 K, chunk8 K, chunk9 K, chunk10 K, chunk11 K, chunk12 K, chunk13 K, chunk14 K, chunk15 K, chunk16 K, chunk17 K, chunk18 K, chunk19 K, chunk20 K, chunk21 K, chunk22 K, chunk23 K, chunk24 K, chunk25 K, chunk26 K, chunk27 K, chunk28 K, chunk29 K, chunk30 K, chunk31 K, chunk32 K, chunk33 K, chunk34 K, chunk35 K, chunk36 K, chunk37 K, chunk38 K, chunk39 K, chunk40 K].flatten

/-- Normalized signed families recorded in the original-coordinate ambient census. -/
def excludedLabels : List (Nat × Nat) :=
  [labels0, labels1, labels2, labels3, labels4, labels5, labels6, labels7, labels8, labels9, labels10, labels11, labels12, labels13, labels14, labels15, labels16, labels17, labels18, labels19, labels20, labels21, labels22, labels23, labels24, labels25, labels26, labels27, labels28, labels29, labels30, labels31, labels32, labels33, labels34, labels35, labels36, labels37, labels38, labels39, labels40].flatten

private def label {Plane : Type} {I : Incidence (Fin 2187) Plane} {P : Nat → Plane}
    (w : Obstruction I P) : Nat × Nat := (w.axis.val, w.total)

set_option maxHeartbeats 8000000 in
private theorem image {Plane : Type} {I : Incidence (Fin 2187) Plane} {P : Nat → Plane}
    (K : Known I P) : (witnesses K).map label = excludedLabels := by rfl

theorem original_count : excludedLabels.length = 1635 := by decide

/-- All 1,635 encoded line sums violate a marked incidence if D(112)=1637. -/
theorem excluded_under_112 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (A : Initial I D P) (root : D 112 = 1637)
    (t : Nat × Nat) (member : t ∈ excludedLabels) : D t.1 ≠ t.2 := by
  let K := close_marks I D C E P A root
  rw [← image K] at member
  obtain ⟨w, _, hw⟩ := List.mem_map.mp member
  rw [← hw]
  exact outside_excludes I D C E P w

end PlaneTranslateCertificate.JunctionFamily.Ambient112

#print axioms PlaneTranslateCertificate.JunctionFamily.Ambient112.original_count
#print axioms PlaneTranslateCertificate.JunctionFamily.Ambient112.excluded_under_112
