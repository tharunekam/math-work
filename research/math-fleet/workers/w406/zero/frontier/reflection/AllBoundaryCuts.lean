import MathFleet.W406.Forest47.SmallFrontier
import MathFleet.W406.Forest47.AdaptiveFrontier
import MathFleet.W406.Certified.Boundary0000
import MathFleet.W406.Certified.Boundary0005
import MathFleet.W406.Certified.Boundary0010
import MathFleet.W406.Certified.Boundary0011
import MathFleet.W406.Certified.Boundary0022
import MathFleet.W406.Certified.Boundary0030
import MathFleet.W406.Certified.Boundary0192
import MathFleet.W406.Certified.Boundary0207
import MathFleet.W406.Certified.Boundary0210
import MathFleet.W406.Certified.Boundary0218
import MathFleet.W406.Certified.Boundary0236
import MathFleet.W406.Certified.Boundary0325
import MathFleet.W406.Certified.Boundary0335
import MathFleet.W406.Certified.Boundary0416
import MathFleet.W406.Certified.Boundary0819
import MathFleet.W406.Certified.Boundary0868
import MathFleet.W406.Certified.Boundary0871
import MathFleet.W406.Certified.Boundary0971
import MathFleet.W406.Certified.Boundary0972
import MathFleet.W406.Certified.Boundary1147
import MathFleet.W406.Certified.Boundary1166
import MathFleet.W406.Certified.Boundary1167
import MathFleet.W406.Certified.Boundary1168
import MathFleet.W406.Certified.Boundary1170
import MathFleet.W406.Certified.Boundary1264
import MathFleet.W406.Certified.Boundary1265
import MathFleet.W406.Certified.Boundary1335
import MathFleet.W406.Certified.Boundary1537
import MathFleet.W406.Certified.Boundary1539
import MathFleet.W406.Certified.Boundary1752
import MathFleet.W406.Certified.Boundary1761
import MathFleet.W406.Certified.Boundary2224
import MathFleet.W406.Certified.Boundary2314
import MathFleet.W406.Certified.Boundary2337
import MathFleet.W406.Certified.Boundary2401
import MathFleet.W406.Certified.Boundary2428
import MathFleet.W406.Certified.Boundary2526
import MathFleet.W406.Certified.Boundary2528
import MathFleet.W406.Certified.Boundary2670
import MathFleet.W406.Certified.Boundary2850
import MathFleet.W406.Certified.Boundary2852
import MathFleet.W406.Certified.Boundary3034
import MathFleet.W406.Certified.Boundary3045
import MathFleet.W406.Certified.Boundary3046
import MathFleet.W406.Certified.Boundary3099
import MathFleet.W406.Certified.Boundary3105
import MathFleet.W406.Certified.Boundary3106
import MathFleet.W406.Certified.Boundary3107
import MathFleet.W406.Certified.Boundary3501
import MathFleet.W406.Certified.Boundary3701
import MathFleet.W406.Certified.Boundary3721
import MathFleet.W406.Certified.Boundary3739
import MathFleet.W406.Certified.Boundary3745
import MathFleet.W406.Certified.Boundary3746
import MathFleet.W406.Certified.Boundary3785
import MathFleet.W406.Certified.Boundary3800
import MathFleet.W406.Certified.Boundary3897
import MathFleet.W406.Certified.Boundary3935
import MathFleet.W406.Certified.Boundary4260
import MathFleet.W406.Certified.Boundary4261
import MathFleet.W406.Certified.Boundary4263
import MathFleet.W406.Certified.Boundary4289
import MathFleet.W406.Certified.Boundary4290
import MathFleet.W406.Certified.Boundary4355
import MathFleet.W406.Certified.Boundary4359
import MathFleet.W406.Certified.Boundary4396
import MathFleet.W406.Certified.Boundary4397
import MathFleet.W406.Certified.Boundary4401
import MathFleet.W406.Certified.Boundary4402
import MathFleet.W406.Certified.Boundary4404
import MathFleet.W406.Certified.Boundary4406
import MathFleet.W406.Certified.Boundary4491
import MathFleet.W406.Certified.Boundary4492
import MathFleet.W406.Certified.Boundary4493
import MathFleet.W406.Certified.Boundary4494
import MathFleet.W406.Certified.Boundary4607
import MathFleet.W406.Certified.Boundary4620
import MathFleet.W406.Certified.Boundary4622
import MathFleet.W406.Certified.Boundary4637
import MathFleet.W406.Certified.Boundary4638
import MathFleet.W406.Certified.Boundary4644
import MathFleet.W406.Certified.Boundary4652
import MathFleet.W406.Certified.Boundary4653
import MathFleet.W406.Certified.Boundary4667
import MathFleet.W406.Certified.Boundary4668
import MathFleet.W406.Certified.Boundary4669
import MathFleet.W406.Certified.Boundary4670
import MathFleet.W406.Certified.Boundary4671
import MathFleet.W406.Certified.Boundary4737
import MathFleet.W406.Certified.Boundary4811
import MathFleet.W406.Certified.Boundary4812
import MathFleet.W406.Certified.Boundary4832
import MathFleet.W406.Certified.Boundary4833
import MathFleet.W406.Certified.Boundary4834
import MathFleet.W406.Certified.Boundary4841
import MathFleet.W406.Certified.Boundary4843
import MathFleet.W406.Certified.Boundary4852
import MathFleet.W406.Certified.Boundary4853
import MathFleet.W406.Certified.Boundary4854
import MathFleet.W406.Certified.Boundary4855
import MathFleet.W406.Certified.Boundary4856
import MathFleet.W406.Certified.Boundary4858
import MathFleet.W406.Certified.Boundary4859
import MathFleet.W406.Certified.Boundary4883
import MathFleet.W406.Certified.Boundary4895
import MathFleet.W406.Certified.Boundary4896
import MathFleet.W406.Certified.Boundary4897
import MathFleet.W406.Certified.Boundary4913
import MathFleet.W406.Certified.Boundary4922
import MathFleet.W406.Certified.Boundary4923
import MathFleet.W406.Certified.Boundary4924
import MathFleet.W406.Certified.Boundary4925
import MathFleet.W406.Certified.Boundary4927

namespace MathFleet.W406.Forest47

/-- All 4,958 original zero boundary requests from the positive certificate. -/
theorem allBoundaryCuts : CutProofs :=
  supplySmallCuts {
    g000 := {
      z0000 := MathFleet.W406.Certified.Boundary0000
      z0005 := MathFleet.W406.Certified.Boundary0005
      z0009 := provedAdaptiveCuts.z0009
      z0010 := MathFleet.W406.Certified.Boundary0010
      z0011 := MathFleet.W406.Certified.Boundary0011
      z0022 := MathFleet.W406.Certified.Boundary0022
      z0030 := MathFleet.W406.Certified.Boundary0030
    }
    g001 := {
      z0050 := provedAdaptiveCuts.z0050
      z0054 := provedAdaptiveCuts.z0054
      z0063 := provedAdaptiveCuts.z0063
    }
    g002 := {
      z0080 := provedAdaptiveCuts.z0080
    }
    g003 := {
      z0115 := provedAdaptiveCuts.z0115
      z0117 := provedAdaptiveCuts.z0117
      z0118 := provedAdaptiveCuts.z0118
      z0126 := provedAdaptiveCuts.z0126
    }
    g006 := {
      z0192 := MathFleet.W406.Certified.Boundary0192
      z0197 := provedAdaptiveCuts.z0197
      z0204 := provedAdaptiveCuts.z0204
      z0205 := provedAdaptiveCuts.z0205
      z0207 := MathFleet.W406.Certified.Boundary0207
      z0208 := provedAdaptiveCuts.z0208
      z0210 := MathFleet.W406.Certified.Boundary0210
      z0215 := provedAdaptiveCuts.z0215
      z0218 := MathFleet.W406.Certified.Boundary0218
      z0220 := provedAdaptiveCuts.z0220
    }
    g007 := {
      z0236 := MathFleet.W406.Certified.Boundary0236
      z0237 := provedAdaptiveCuts.z0237
      z0243 := provedAdaptiveCuts.z0243
      z0244 := provedAdaptiveCuts.z0244
    }
    g010 := {
      z0325 := MathFleet.W406.Certified.Boundary0325
      z0329 := provedAdaptiveCuts.z0329
      z0332 := provedAdaptiveCuts.z0332
      z0333 := provedAdaptiveCuts.z0333
      z0334 := provedAdaptiveCuts.z0334
      z0335 := MathFleet.W406.Certified.Boundary0335
    }
    g011 := {
      z0363 := provedAdaptiveCuts.z0363
    }
    g012 := {
      z0386 := provedAdaptiveCuts.z0386
      z0407 := provedAdaptiveCuts.z0407
      z0412 := provedAdaptiveCuts.z0412
    }
    g013 := {
      z0416 := MathFleet.W406.Certified.Boundary0416
      z0417 := provedAdaptiveCuts.z0417
      z0442 := provedAdaptiveCuts.z0442
      z0445 := provedAdaptiveCuts.z0445
    }
    g014 := {
      z0467 := provedAdaptiveCuts.z0467
      z0468 := provedAdaptiveCuts.z0468
    }
    g015 := {
      z0482 := provedAdaptiveCuts.z0482
    }
    g017 := {
      z0560 := provedAdaptiveCuts.z0560
    }
    g021 := {
      z0700 := provedAdaptiveCuts.z0700
    }
    g023 := {
      z0765 := provedAdaptiveCuts.z0765
    }
    g024 := {
      z0775 := provedAdaptiveCuts.z0775
      z0792 := provedAdaptiveCuts.z0792
    }
    g025 := {
      z0819 := MathFleet.W406.Certified.Boundary0819
      z0827 := provedAdaptiveCuts.z0827
    }
    g026 := {
      z0848 := provedAdaptiveCuts.z0848
      z0849 := provedAdaptiveCuts.z0849
    }
    g027 := {
      z0868 := MathFleet.W406.Certified.Boundary0868
      z0869 := provedAdaptiveCuts.z0869
      z0871 := MathFleet.W406.Certified.Boundary0871
    }
    g028 := {
      z0912 := provedAdaptiveCuts.z0912
    }
    g030 := {
      z0971 := MathFleet.W406.Certified.Boundary0971
      z0972 := MathFleet.W406.Certified.Boundary0972
    }
    g031 := {
      z1022 := provedAdaptiveCuts.z1022
    }
    g032 := {
      z1026 := provedAdaptiveCuts.z1026
      z1048 := provedAdaptiveCuts.z1048
    }
    g034 := {
      z1104 := provedAdaptiveCuts.z1104
      z1109 := provedAdaptiveCuts.z1109
    }
    g035 := {
      z1121 := provedAdaptiveCuts.z1121
      z1123 := provedAdaptiveCuts.z1123
      z1147 := MathFleet.W406.Certified.Boundary1147
    }
    g036 := {
      z1157 := provedAdaptiveCuts.z1157
      z1158 := provedAdaptiveCuts.z1158
      z1166 := MathFleet.W406.Certified.Boundary1166
      z1167 := MathFleet.W406.Certified.Boundary1167
      z1168 := MathFleet.W406.Certified.Boundary1168
      z1169 := provedAdaptiveCuts.z1169
      z1170 := MathFleet.W406.Certified.Boundary1170
      z1181 := provedAdaptiveCuts.z1181
    }
    g037 := {
      z1186 := provedAdaptiveCuts.z1186
    }
    g039 := {
      z1264 := MathFleet.W406.Certified.Boundary1264
      z1265 := MathFleet.W406.Certified.Boundary1265
      z1267 := provedAdaptiveCuts.z1267
    }
    g041 := {
      z1335 := MathFleet.W406.Certified.Boundary1335
      z1336 := provedAdaptiveCuts.z1336
      z1338 := provedAdaptiveCuts.z1338
    }
    g042 := {
      z1356 := provedAdaptiveCuts.z1356
    }
    g043 := {
      z1392 := provedAdaptiveCuts.z1392
      z1393 := provedAdaptiveCuts.z1393
    }
    g044 := {
      z1426 := provedAdaptiveCuts.z1426
    }
    g048 := {
      z1537 := MathFleet.W406.Certified.Boundary1537
      z1538 := provedAdaptiveCuts.z1538
      z1539 := MathFleet.W406.Certified.Boundary1539
    }
    g054 := {
      z1751 := provedAdaptiveCuts.z1751
      z1752 := MathFleet.W406.Certified.Boundary1752
    }
    g055 := {
      z1760 := provedAdaptiveCuts.z1760
      z1761 := MathFleet.W406.Certified.Boundary1761
    }
    g064 := {
      z2065 := provedAdaptiveCuts.z2065
      z2071 := provedAdaptiveCuts.z2071
      z2072 := provedAdaptiveCuts.z2072
    }
    g065 := {
      z2102 := provedAdaptiveCuts.z2102
    }
    g069 := {
      z2224 := MathFleet.W406.Certified.Boundary2224
    }
    g071 := {
      z2286 := provedAdaptiveCuts.z2286
      z2287 := provedAdaptiveCuts.z2287
      z2289 := provedAdaptiveCuts.z2289
      z2301 := provedAdaptiveCuts.z2301
    }
    g072 := {
      z2304 := provedAdaptiveCuts.z2304
      z2314 := MathFleet.W406.Certified.Boundary2314
      z2320 := provedAdaptiveCuts.z2320
      z2323 := provedAdaptiveCuts.z2323
    }
    g073 := {
      z2337 := MathFleet.W406.Certified.Boundary2337
      z2344 := provedAdaptiveCuts.z2344
      z2346 := provedAdaptiveCuts.z2346
      z2366 := provedAdaptiveCuts.z2366
      z2367 := provedAdaptiveCuts.z2367
    }
    g075 := {
      z2400 := provedAdaptiveCuts.z2400
      z2401 := MathFleet.W406.Certified.Boundary2401
      z2428 := MathFleet.W406.Certified.Boundary2428
    }
    g076 := {
      z2438 := provedAdaptiveCuts.z2438
      z2442 := provedAdaptiveCuts.z2442
      z2459 := provedAdaptiveCuts.z2459
      z2460 := provedAdaptiveCuts.z2460
      z2462 := provedAdaptiveCuts.z2462
      z2463 := provedAdaptiveCuts.z2463
    }
    g077 := {
      z2465 := provedAdaptiveCuts.z2465
      z2466 := provedAdaptiveCuts.z2466
    }
    g078 := {
      z2526 := MathFleet.W406.Certified.Boundary2526
      z2527 := provedAdaptiveCuts.z2527
    }
    g079 := {
      z2528 := MathFleet.W406.Certified.Boundary2528
      z2533 := provedAdaptiveCuts.z2533
      z2534 := provedAdaptiveCuts.z2534
      z2543 := provedAdaptiveCuts.z2543
    }
    g080 := {
      z2572 := provedAdaptiveCuts.z2572
      z2586 := provedAdaptiveCuts.z2586
      z2587 := provedAdaptiveCuts.z2587
    }
    g081 := {
      z2596 := provedAdaptiveCuts.z2596
      z2611 := provedAdaptiveCuts.z2611
      z2612 := provedAdaptiveCuts.z2612
      z2613 := provedAdaptiveCuts.z2613
    }
    g083 := {
      z2656 := provedAdaptiveCuts.z2656
      z2669 := provedAdaptiveCuts.z2669
      z2670 := MathFleet.W406.Certified.Boundary2670
    }
    g086 := {
      z2769 := provedAdaptiveCuts.z2769
    }
    g087 := {
      z2790 := provedAdaptiveCuts.z2790
    }
    g089 := {
      z2850 := MathFleet.W406.Certified.Boundary2850
      z2852 := MathFleet.W406.Certified.Boundary2852
    }
    g090 := {
      z2897 := provedAdaptiveCuts.z2897
      z2900 := provedAdaptiveCuts.z2900
    }
    g091 := {
      z2928 := provedAdaptiveCuts.z2928
      z2936 := provedAdaptiveCuts.z2936
      z2937 := provedAdaptiveCuts.z2937
      z2941 := provedAdaptiveCuts.z2941
      z2942 := provedAdaptiveCuts.z2942
    }
    g092 := {
      z2944 := provedAdaptiveCuts.z2944
      z2950 := provedAdaptiveCuts.z2950
      z2952 := provedAdaptiveCuts.z2952
      z2954 := provedAdaptiveCuts.z2954
    }
    g093 := {
      z2989 := provedAdaptiveCuts.z2989
      z3006 := provedAdaptiveCuts.z3006
    }
    g094 := {
      z3019 := provedAdaptiveCuts.z3019
      z3020 := provedAdaptiveCuts.z3020
      z3034 := MathFleet.W406.Certified.Boundary3034
      z3035 := provedAdaptiveCuts.z3035
      z3036 := provedAdaptiveCuts.z3036
    }
    g095 := {
      z3043 := provedAdaptiveCuts.z3043
      z3045 := MathFleet.W406.Certified.Boundary3045
      z3046 := MathFleet.W406.Certified.Boundary3046
      z3061 := provedAdaptiveCuts.z3061
    }
    g096 := {
      z3080 := provedAdaptiveCuts.z3080
      z3099 := MathFleet.W406.Certified.Boundary3099
      z3102 := provedAdaptiveCuts.z3102
      z3103 := provedAdaptiveCuts.z3103
    }
    g097 := {
      z3104 := provedAdaptiveCuts.z3104
      z3105 := MathFleet.W406.Certified.Boundary3105
      z3106 := MathFleet.W406.Certified.Boundary3106
      z3107 := MathFleet.W406.Certified.Boundary3107
    }
    g100 := {
      z3216 := provedAdaptiveCuts.z3216
      z3217 := provedAdaptiveCuts.z3217
    }
    g101 := {
      z3235 := provedAdaptiveCuts.z3235
      z3236 := provedAdaptiveCuts.z3236
      z3259 := provedAdaptiveCuts.z3259
      z3260 := provedAdaptiveCuts.z3260
    }
    g102 := {
      z3267 := provedAdaptiveCuts.z3267
      z3268 := provedAdaptiveCuts.z3268
    }
    g103 := {
      z3312 := provedAdaptiveCuts.z3312
    }
    g104 := {
      z3340 := provedAdaptiveCuts.z3340
      z3341 := provedAdaptiveCuts.z3341
      z3342 := provedAdaptiveCuts.z3342
      z3345 := provedAdaptiveCuts.z3345
      z3355 := provedAdaptiveCuts.z3355
      z3356 := provedAdaptiveCuts.z3356
      z3357 := provedAdaptiveCuts.z3357
      z3359 := provedAdaptiveCuts.z3359
    }
    g109 := {
      z3501 := MathFleet.W406.Certified.Boundary3501
      z3502 := provedAdaptiveCuts.z3502
      z3503 := provedAdaptiveCuts.z3503
      z3504 := provedAdaptiveCuts.z3504
      z3511 := provedAdaptiveCuts.z3511
    }
    g112 := {
      z3590 := provedAdaptiveCuts.z3590
    }
    g113 := {
      z3620 := provedAdaptiveCuts.z3620
      z3640 := provedAdaptiveCuts.z3640
    }
    g114 := {
      z3675 := provedAdaptiveCuts.z3675
      z3679 := provedAdaptiveCuts.z3679
    }
    g115 := {
      z3701 := MathFleet.W406.Certified.Boundary3701
    }
    g116 := {
      z3721 := MathFleet.W406.Certified.Boundary3721
      z3739 := MathFleet.W406.Certified.Boundary3739
      z3743 := provedAdaptiveCuts.z3743
    }
    g117 := {
      z3744 := provedAdaptiveCuts.z3744
      z3745 := MathFleet.W406.Certified.Boundary3745
      z3746 := MathFleet.W406.Certified.Boundary3746
      z3773 := provedAdaptiveCuts.z3773
    }
    g118 := {
      z3781 := provedAdaptiveCuts.z3781
      z3782 := provedAdaptiveCuts.z3782
      z3783 := provedAdaptiveCuts.z3783
      z3785 := MathFleet.W406.Certified.Boundary3785
      z3786 := provedAdaptiveCuts.z3786
      z3787 := provedAdaptiveCuts.z3787
      z3790 := provedAdaptiveCuts.z3790
      z3794 := provedAdaptiveCuts.z3794
      z3800 := MathFleet.W406.Certified.Boundary3800
      z3801 := provedAdaptiveCuts.z3801
    }
    g119 := {
      z3839 := provedAdaptiveCuts.z3839
    }
    g120 := {
      z3855 := provedAdaptiveCuts.z3855
    }
    g121 := {
      z3897 := MathFleet.W406.Certified.Boundary3897
    }
    g122 := {
      z3908 := provedAdaptiveCuts.z3908
      z3935 := MathFleet.W406.Certified.Boundary3935
    }
    g126 := {
      z4051 := provedAdaptiveCuts.z4051
    }
    g128 := {
      z4097 := provedAdaptiveCuts.z4097
      z4105 := provedAdaptiveCuts.z4105
    }
    g129 := {
      z4132 := provedAdaptiveCuts.z4132
      z4143 := provedAdaptiveCuts.z4143
    }
    g130 := {
      z4183 := provedAdaptiveCuts.z4183
    }
    g131 := {
      z4194 := provedAdaptiveCuts.z4194
    }
    g132 := {
      z4227 := provedAdaptiveCuts.z4227
    }
    g133 := {
      z4260 := MathFleet.W406.Certified.Boundary4260
      z4261 := MathFleet.W406.Certified.Boundary4261
      z4262 := provedAdaptiveCuts.z4262
      z4263 := MathFleet.W406.Certified.Boundary4263
    }
    g134 := {
      z4289 := MathFleet.W406.Certified.Boundary4289
      z4290 := MathFleet.W406.Certified.Boundary4290
    }
    g135 := {
      z4323 := provedAdaptiveCuts.z4323
      z4339 := provedAdaptiveCuts.z4339
      z4340 := provedAdaptiveCuts.z4340
    }
    g136 := {
      z4355 := MathFleet.W406.Certified.Boundary4355
      z4356 := provedAdaptiveCuts.z4356
      z4359 := MathFleet.W406.Certified.Boundary4359
    }
    g137 := {
      z4396 := MathFleet.W406.Certified.Boundary4396
      z4397 := MathFleet.W406.Certified.Boundary4397
      z4401 := MathFleet.W406.Certified.Boundary4401
      z4402 := MathFleet.W406.Certified.Boundary4402
      z4403 := provedAdaptiveCuts.z4403
      z4404 := MathFleet.W406.Certified.Boundary4404
      z4406 := MathFleet.W406.Certified.Boundary4406
      z4407 := provedAdaptiveCuts.z4407
    }
    g140 := {
      z4491 := MathFleet.W406.Certified.Boundary4491
      z4492 := MathFleet.W406.Certified.Boundary4492
      z4493 := MathFleet.W406.Certified.Boundary4493
      z4494 := MathFleet.W406.Certified.Boundary4494
      z4495 := provedAdaptiveCuts.z4495
    }
    g143 := {
      z4589 := provedAdaptiveCuts.z4589
      z4607 := MathFleet.W406.Certified.Boundary4607
    }
    g144 := {
      z4608 := provedAdaptiveCuts.z4608
      z4609 := provedAdaptiveCuts.z4609
      z4620 := MathFleet.W406.Certified.Boundary4620
      z4621 := provedAdaptiveCuts.z4621
      z4622 := MathFleet.W406.Certified.Boundary4622
      z4637 := MathFleet.W406.Certified.Boundary4637
      z4638 := MathFleet.W406.Certified.Boundary4638
    }
    g145 := {
      z4641 := provedAdaptiveCuts.z4641
      z4644 := MathFleet.W406.Certified.Boundary4644
      z4652 := MathFleet.W406.Certified.Boundary4652
      z4653 := MathFleet.W406.Certified.Boundary4653
      z4656 := provedAdaptiveCuts.z4656
      z4667 := MathFleet.W406.Certified.Boundary4667
      z4668 := MathFleet.W406.Certified.Boundary4668
      z4669 := MathFleet.W406.Certified.Boundary4669
      z4670 := MathFleet.W406.Certified.Boundary4670
      z4671 := MathFleet.W406.Certified.Boundary4671
    }
    g146 := {
      z4672 := provedAdaptiveCuts.z4672
      z4673 := provedAdaptiveCuts.z4673
      z4681 := provedAdaptiveCuts.z4681
    }
    g148 := {
      z4737 := MathFleet.W406.Certified.Boundary4737
    }
    g149 := {
      z4797 := provedAdaptiveCuts.z4797
    }
    g150 := {
      z4801 := provedAdaptiveCuts.z4801
      z4811 := MathFleet.W406.Certified.Boundary4811
      z4812 := MathFleet.W406.Certified.Boundary4812
      z4813 := provedAdaptiveCuts.z4813
      z4814 := provedAdaptiveCuts.z4814
      z4815 := provedAdaptiveCuts.z4815
      z4823 := provedAdaptiveCuts.z4823
    }
    g151 := {
      z4832 := MathFleet.W406.Certified.Boundary4832
      z4833 := MathFleet.W406.Certified.Boundary4833
      z4834 := MathFleet.W406.Certified.Boundary4834
      z4841 := MathFleet.W406.Certified.Boundary4841
      z4843 := MathFleet.W406.Certified.Boundary4843
      z4852 := MathFleet.W406.Certified.Boundary4852
      z4853 := MathFleet.W406.Certified.Boundary4853
      z4854 := MathFleet.W406.Certified.Boundary4854
      z4855 := MathFleet.W406.Certified.Boundary4855
      z4856 := MathFleet.W406.Certified.Boundary4856
      z4858 := MathFleet.W406.Certified.Boundary4858
      z4859 := MathFleet.W406.Certified.Boundary4859
      z4862 := provedAdaptiveCuts.z4862
      z4863 := provedAdaptiveCuts.z4863
    }
    g152 := {
      z4864 := provedAdaptiveCuts.z4864
      z4883 := MathFleet.W406.Certified.Boundary4883
      z4895 := MathFleet.W406.Certified.Boundary4895
    }
    g153 := {
      z4896 := MathFleet.W406.Certified.Boundary4896
      z4897 := MathFleet.W406.Certified.Boundary4897
      z4913 := MathFleet.W406.Certified.Boundary4913
      z4915 := provedAdaptiveCuts.z4915
      z4917 := provedAdaptiveCuts.z4917
      z4922 := MathFleet.W406.Certified.Boundary4922
      z4923 := MathFleet.W406.Certified.Boundary4923
      z4924 := MathFleet.W406.Certified.Boundary4924
      z4925 := MathFleet.W406.Certified.Boundary4925
      z4927 := MathFleet.W406.Certified.Boundary4927
    }
    g154 := {
      z4929 := provedAdaptiveCuts.z4929
    }
  }

#print axioms allBoundaryCuts
end MathFleet.W406.Forest47
