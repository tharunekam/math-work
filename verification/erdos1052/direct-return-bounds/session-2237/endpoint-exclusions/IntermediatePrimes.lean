module
prelude
public import EndpointSieve
public section

namespace EndpointIntermediate
open DirectReturnEndpointSieve

private theorem from_block {n bound h : Nat} (hn : 2 ≤ n)
    (sq : n < (bound + 1) * (bound + 1)) (cover : bound < 2 + 2 ^ h)
    (ok : free n 2 h = true) : PrimeDivisors n :=
  prime_by_sieve hn sq (fun d hd hb =>
    free_sound n 2 h d ok hd (Nat.lt_of_le_of_lt hb cover))

theorem p5 : PrimeDivisors 5 := from_block (bound := 2) (h := 0)
  (by decide) (by decide) (by decide) (by decide +kernel)

theorem p11 : PrimeDivisors 11 := from_block (bound := 3) (h := 1)
  (by decide) (by decide) (by decide) (by decide +kernel)

theorem p17 : PrimeDivisors 17 := from_block (bound := 4) (h := 2)
  (by decide) (by decide) (by decide) (by decide +kernel)

theorem p109 : PrimeDivisors 109 := from_block (bound := 10) (h := 4)
  (by decide) (by decide) (by decide) (by decide +kernel)

/- Each certificate covers 256 consecutive divisors. Adjacent certificates
are joined using the sound binary sieve. Exactly 97 blocks cover the bound. -/
private theorem b8_2 : free 614766409 2 8 = true := by decide +kernel
private theorem b8_258 : free 614766409 258 8 = true := by decide +kernel
private theorem b8_514 : free 614766409 514 8 = true := by decide +kernel
private theorem b8_770 : free 614766409 770 8 = true := by decide +kernel
private theorem b8_1026 : free 614766409 1026 8 = true := by decide +kernel
private theorem b8_1282 : free 614766409 1282 8 = true := by decide +kernel
private theorem b8_1538 : free 614766409 1538 8 = true := by decide +kernel
private theorem b8_1794 : free 614766409 1794 8 = true := by decide +kernel
private theorem b8_2050 : free 614766409 2050 8 = true := by decide +kernel
private theorem b8_2306 : free 614766409 2306 8 = true := by decide +kernel
private theorem b8_2562 : free 614766409 2562 8 = true := by decide +kernel
private theorem b8_2818 : free 614766409 2818 8 = true := by decide +kernel
private theorem b8_3074 : free 614766409 3074 8 = true := by decide +kernel
private theorem b8_3330 : free 614766409 3330 8 = true := by decide +kernel
private theorem b8_3586 : free 614766409 3586 8 = true := by decide +kernel
private theorem b8_3842 : free 614766409 3842 8 = true := by decide +kernel
private theorem b8_4098 : free 614766409 4098 8 = true := by decide +kernel
private theorem b8_4354 : free 614766409 4354 8 = true := by decide +kernel
private theorem b8_4610 : free 614766409 4610 8 = true := by decide +kernel
private theorem b8_4866 : free 614766409 4866 8 = true := by decide +kernel
private theorem b8_5122 : free 614766409 5122 8 = true := by decide +kernel
private theorem b8_5378 : free 614766409 5378 8 = true := by decide +kernel
private theorem b8_5634 : free 614766409 5634 8 = true := by decide +kernel
private theorem b8_5890 : free 614766409 5890 8 = true := by decide +kernel
private theorem b8_6146 : free 614766409 6146 8 = true := by decide +kernel
private theorem b8_6402 : free 614766409 6402 8 = true := by decide +kernel
private theorem b8_6658 : free 614766409 6658 8 = true := by decide +kernel
private theorem b8_6914 : free 614766409 6914 8 = true := by decide +kernel
private theorem b8_7170 : free 614766409 7170 8 = true := by decide +kernel
private theorem b8_7426 : free 614766409 7426 8 = true := by decide +kernel
private theorem b8_7682 : free 614766409 7682 8 = true := by decide +kernel
private theorem b8_7938 : free 614766409 7938 8 = true := by decide +kernel
private theorem b8_8194 : free 614766409 8194 8 = true := by decide +kernel
private theorem b8_8450 : free 614766409 8450 8 = true := by decide +kernel
private theorem b8_8706 : free 614766409 8706 8 = true := by decide +kernel
private theorem b8_8962 : free 614766409 8962 8 = true := by decide +kernel
private theorem b8_9218 : free 614766409 9218 8 = true := by decide +kernel
private theorem b8_9474 : free 614766409 9474 8 = true := by decide +kernel
private theorem b8_9730 : free 614766409 9730 8 = true := by decide +kernel
private theorem b8_9986 : free 614766409 9986 8 = true := by decide +kernel
private theorem b8_10242 : free 614766409 10242 8 = true := by decide +kernel
private theorem b8_10498 : free 614766409 10498 8 = true := by decide +kernel
private theorem b8_10754 : free 614766409 10754 8 = true := by decide +kernel
private theorem b8_11010 : free 614766409 11010 8 = true := by decide +kernel
private theorem b8_11266 : free 614766409 11266 8 = true := by decide +kernel
private theorem b8_11522 : free 614766409 11522 8 = true := by decide +kernel
private theorem b8_11778 : free 614766409 11778 8 = true := by decide +kernel
private theorem b8_12034 : free 614766409 12034 8 = true := by decide +kernel
private theorem b8_12290 : free 614766409 12290 8 = true := by decide +kernel
private theorem b8_12546 : free 614766409 12546 8 = true := by decide +kernel
private theorem b8_12802 : free 614766409 12802 8 = true := by decide +kernel
private theorem b8_13058 : free 614766409 13058 8 = true := by decide +kernel
private theorem b8_13314 : free 614766409 13314 8 = true := by decide +kernel
private theorem b8_13570 : free 614766409 13570 8 = true := by decide +kernel
private theorem b8_13826 : free 614766409 13826 8 = true := by decide +kernel
private theorem b8_14082 : free 614766409 14082 8 = true := by decide +kernel
private theorem b8_14338 : free 614766409 14338 8 = true := by decide +kernel
private theorem b8_14594 : free 614766409 14594 8 = true := by decide +kernel
private theorem b8_14850 : free 614766409 14850 8 = true := by decide +kernel
private theorem b8_15106 : free 614766409 15106 8 = true := by decide +kernel
private theorem b8_15362 : free 614766409 15362 8 = true := by decide +kernel
private theorem b8_15618 : free 614766409 15618 8 = true := by decide +kernel
private theorem b8_15874 : free 614766409 15874 8 = true := by decide +kernel
private theorem b8_16130 : free 614766409 16130 8 = true := by decide +kernel
private theorem b8_16386 : free 614766409 16386 8 = true := by decide +kernel
private theorem b8_16642 : free 614766409 16642 8 = true := by decide +kernel
private theorem b8_16898 : free 614766409 16898 8 = true := by decide +kernel
private theorem b8_17154 : free 614766409 17154 8 = true := by decide +kernel
private theorem b8_17410 : free 614766409 17410 8 = true := by decide +kernel
private theorem b8_17666 : free 614766409 17666 8 = true := by decide +kernel
private theorem b8_17922 : free 614766409 17922 8 = true := by decide +kernel
private theorem b8_18178 : free 614766409 18178 8 = true := by decide +kernel
private theorem b8_18434 : free 614766409 18434 8 = true := by decide +kernel
private theorem b8_18690 : free 614766409 18690 8 = true := by decide +kernel
private theorem b8_18946 : free 614766409 18946 8 = true := by decide +kernel
private theorem b8_19202 : free 614766409 19202 8 = true := by decide +kernel
private theorem b8_19458 : free 614766409 19458 8 = true := by decide +kernel
private theorem b8_19714 : free 614766409 19714 8 = true := by decide +kernel
private theorem b8_19970 : free 614766409 19970 8 = true := by decide +kernel
private theorem b8_20226 : free 614766409 20226 8 = true := by decide +kernel
private theorem b8_20482 : free 614766409 20482 8 = true := by decide +kernel
private theorem b8_20738 : free 614766409 20738 8 = true := by decide +kernel
private theorem b8_20994 : free 614766409 20994 8 = true := by decide +kernel
private theorem b8_21250 : free 614766409 21250 8 = true := by decide +kernel
private theorem b8_21506 : free 614766409 21506 8 = true := by decide +kernel
private theorem b8_21762 : free 614766409 21762 8 = true := by decide +kernel
private theorem b8_22018 : free 614766409 22018 8 = true := by decide +kernel
private theorem b8_22274 : free 614766409 22274 8 = true := by decide +kernel
private theorem b8_22530 : free 614766409 22530 8 = true := by decide +kernel
private theorem b8_22786 : free 614766409 22786 8 = true := by decide +kernel
private theorem b8_23042 : free 614766409 23042 8 = true := by decide +kernel
private theorem b8_23298 : free 614766409 23298 8 = true := by decide +kernel
private theorem b8_23554 : free 614766409 23554 8 = true := by decide +kernel
private theorem b8_23810 : free 614766409 23810 8 = true := by decide +kernel
private theorem b8_24066 : free 614766409 24066 8 = true := by decide +kernel
private theorem b8_24322 : free 614766409 24322 8 = true := by decide +kernel
private theorem b8_24578 : free 614766409 24578 8 = true := by decide +kernel
private theorem b9_2 : free 614766409 2 9 = true :=
  free_join _ 2 8 b8_2 b8_258
private theorem b9_514 : free 614766409 514 9 = true :=
  free_join _ 514 8 b8_514 b8_770
private theorem b9_1026 : free 614766409 1026 9 = true :=
  free_join _ 1026 8 b8_1026 b8_1282
private theorem b9_1538 : free 614766409 1538 9 = true :=
  free_join _ 1538 8 b8_1538 b8_1794
private theorem b9_2050 : free 614766409 2050 9 = true :=
  free_join _ 2050 8 b8_2050 b8_2306
private theorem b9_2562 : free 614766409 2562 9 = true :=
  free_join _ 2562 8 b8_2562 b8_2818
private theorem b9_3074 : free 614766409 3074 9 = true :=
  free_join _ 3074 8 b8_3074 b8_3330
private theorem b9_3586 : free 614766409 3586 9 = true :=
  free_join _ 3586 8 b8_3586 b8_3842
private theorem b9_4098 : free 614766409 4098 9 = true :=
  free_join _ 4098 8 b8_4098 b8_4354
private theorem b9_4610 : free 614766409 4610 9 = true :=
  free_join _ 4610 8 b8_4610 b8_4866
private theorem b9_5122 : free 614766409 5122 9 = true :=
  free_join _ 5122 8 b8_5122 b8_5378
private theorem b9_5634 : free 614766409 5634 9 = true :=
  free_join _ 5634 8 b8_5634 b8_5890
private theorem b9_6146 : free 614766409 6146 9 = true :=
  free_join _ 6146 8 b8_6146 b8_6402
private theorem b9_6658 : free 614766409 6658 9 = true :=
  free_join _ 6658 8 b8_6658 b8_6914
private theorem b9_7170 : free 614766409 7170 9 = true :=
  free_join _ 7170 8 b8_7170 b8_7426
private theorem b9_7682 : free 614766409 7682 9 = true :=
  free_join _ 7682 8 b8_7682 b8_7938
private theorem b9_8194 : free 614766409 8194 9 = true :=
  free_join _ 8194 8 b8_8194 b8_8450
private theorem b9_8706 : free 614766409 8706 9 = true :=
  free_join _ 8706 8 b8_8706 b8_8962
private theorem b9_9218 : free 614766409 9218 9 = true :=
  free_join _ 9218 8 b8_9218 b8_9474
private theorem b9_9730 : free 614766409 9730 9 = true :=
  free_join _ 9730 8 b8_9730 b8_9986
private theorem b9_10242 : free 614766409 10242 9 = true :=
  free_join _ 10242 8 b8_10242 b8_10498
private theorem b9_10754 : free 614766409 10754 9 = true :=
  free_join _ 10754 8 b8_10754 b8_11010
private theorem b9_11266 : free 614766409 11266 9 = true :=
  free_join _ 11266 8 b8_11266 b8_11522
private theorem b9_11778 : free 614766409 11778 9 = true :=
  free_join _ 11778 8 b8_11778 b8_12034
private theorem b9_12290 : free 614766409 12290 9 = true :=
  free_join _ 12290 8 b8_12290 b8_12546
private theorem b9_12802 : free 614766409 12802 9 = true :=
  free_join _ 12802 8 b8_12802 b8_13058
private theorem b9_13314 : free 614766409 13314 9 = true :=
  free_join _ 13314 8 b8_13314 b8_13570
private theorem b9_13826 : free 614766409 13826 9 = true :=
  free_join _ 13826 8 b8_13826 b8_14082
private theorem b9_14338 : free 614766409 14338 9 = true :=
  free_join _ 14338 8 b8_14338 b8_14594
private theorem b9_14850 : free 614766409 14850 9 = true :=
  free_join _ 14850 8 b8_14850 b8_15106
private theorem b9_15362 : free 614766409 15362 9 = true :=
  free_join _ 15362 8 b8_15362 b8_15618
private theorem b9_15874 : free 614766409 15874 9 = true :=
  free_join _ 15874 8 b8_15874 b8_16130
private theorem b9_16386 : free 614766409 16386 9 = true :=
  free_join _ 16386 8 b8_16386 b8_16642
private theorem b9_16898 : free 614766409 16898 9 = true :=
  free_join _ 16898 8 b8_16898 b8_17154
private theorem b9_17410 : free 614766409 17410 9 = true :=
  free_join _ 17410 8 b8_17410 b8_17666
private theorem b9_17922 : free 614766409 17922 9 = true :=
  free_join _ 17922 8 b8_17922 b8_18178
private theorem b9_18434 : free 614766409 18434 9 = true :=
  free_join _ 18434 8 b8_18434 b8_18690
private theorem b9_18946 : free 614766409 18946 9 = true :=
  free_join _ 18946 8 b8_18946 b8_19202
private theorem b9_19458 : free 614766409 19458 9 = true :=
  free_join _ 19458 8 b8_19458 b8_19714
private theorem b9_19970 : free 614766409 19970 9 = true :=
  free_join _ 19970 8 b8_19970 b8_20226
private theorem b9_20482 : free 614766409 20482 9 = true :=
  free_join _ 20482 8 b8_20482 b8_20738
private theorem b9_20994 : free 614766409 20994 9 = true :=
  free_join _ 20994 8 b8_20994 b8_21250
private theorem b9_21506 : free 614766409 21506 9 = true :=
  free_join _ 21506 8 b8_21506 b8_21762
private theorem b9_22018 : free 614766409 22018 9 = true :=
  free_join _ 22018 8 b8_22018 b8_22274
private theorem b9_22530 : free 614766409 22530 9 = true :=
  free_join _ 22530 8 b8_22530 b8_22786
private theorem b9_23042 : free 614766409 23042 9 = true :=
  free_join _ 23042 8 b8_23042 b8_23298
private theorem b9_23554 : free 614766409 23554 9 = true :=
  free_join _ 23554 8 b8_23554 b8_23810
private theorem b9_24066 : free 614766409 24066 9 = true :=
  free_join _ 24066 8 b8_24066 b8_24322
private theorem b10_2 : free 614766409 2 10 = true :=
  free_join _ 2 9 b9_2 b9_514
private theorem b10_1026 : free 614766409 1026 10 = true :=
  free_join _ 1026 9 b9_1026 b9_1538
private theorem b10_2050 : free 614766409 2050 10 = true :=
  free_join _ 2050 9 b9_2050 b9_2562
private theorem b10_3074 : free 614766409 3074 10 = true :=
  free_join _ 3074 9 b9_3074 b9_3586
private theorem b10_4098 : free 614766409 4098 10 = true :=
  free_join _ 4098 9 b9_4098 b9_4610
private theorem b10_5122 : free 614766409 5122 10 = true :=
  free_join _ 5122 9 b9_5122 b9_5634
private theorem b10_6146 : free 614766409 6146 10 = true :=
  free_join _ 6146 9 b9_6146 b9_6658
private theorem b10_7170 : free 614766409 7170 10 = true :=
  free_join _ 7170 9 b9_7170 b9_7682
private theorem b10_8194 : free 614766409 8194 10 = true :=
  free_join _ 8194 9 b9_8194 b9_8706
private theorem b10_9218 : free 614766409 9218 10 = true :=
  free_join _ 9218 9 b9_9218 b9_9730
private theorem b10_10242 : free 614766409 10242 10 = true :=
  free_join _ 10242 9 b9_10242 b9_10754
private theorem b10_11266 : free 614766409 11266 10 = true :=
  free_join _ 11266 9 b9_11266 b9_11778
private theorem b10_12290 : free 614766409 12290 10 = true :=
  free_join _ 12290 9 b9_12290 b9_12802
private theorem b10_13314 : free 614766409 13314 10 = true :=
  free_join _ 13314 9 b9_13314 b9_13826
private theorem b10_14338 : free 614766409 14338 10 = true :=
  free_join _ 14338 9 b9_14338 b9_14850
private theorem b10_15362 : free 614766409 15362 10 = true :=
  free_join _ 15362 9 b9_15362 b9_15874
private theorem b10_16386 : free 614766409 16386 10 = true :=
  free_join _ 16386 9 b9_16386 b9_16898
private theorem b10_17410 : free 614766409 17410 10 = true :=
  free_join _ 17410 9 b9_17410 b9_17922
private theorem b10_18434 : free 614766409 18434 10 = true :=
  free_join _ 18434 9 b9_18434 b9_18946
private theorem b10_19458 : free 614766409 19458 10 = true :=
  free_join _ 19458 9 b9_19458 b9_19970
private theorem b10_20482 : free 614766409 20482 10 = true :=
  free_join _ 20482 9 b9_20482 b9_20994
private theorem b10_21506 : free 614766409 21506 10 = true :=
  free_join _ 21506 9 b9_21506 b9_22018
private theorem b10_22530 : free 614766409 22530 10 = true :=
  free_join _ 22530 9 b9_22530 b9_23042
private theorem b10_23554 : free 614766409 23554 10 = true :=
  free_join _ 23554 9 b9_23554 b9_24066
private theorem b11_2 : free 614766409 2 11 = true :=
  free_join _ 2 10 b10_2 b10_1026
private theorem b11_2050 : free 614766409 2050 11 = true :=
  free_join _ 2050 10 b10_2050 b10_3074
private theorem b11_4098 : free 614766409 4098 11 = true :=
  free_join _ 4098 10 b10_4098 b10_5122
private theorem b11_6146 : free 614766409 6146 11 = true :=
  free_join _ 6146 10 b10_6146 b10_7170
private theorem b11_8194 : free 614766409 8194 11 = true :=
  free_join _ 8194 10 b10_8194 b10_9218
private theorem b11_10242 : free 614766409 10242 11 = true :=
  free_join _ 10242 10 b10_10242 b10_11266
private theorem b11_12290 : free 614766409 12290 11 = true :=
  free_join _ 12290 10 b10_12290 b10_13314
private theorem b11_14338 : free 614766409 14338 11 = true :=
  free_join _ 14338 10 b10_14338 b10_15362
private theorem b11_16386 : free 614766409 16386 11 = true :=
  free_join _ 16386 10 b10_16386 b10_17410
private theorem b11_18434 : free 614766409 18434 11 = true :=
  free_join _ 18434 10 b10_18434 b10_19458
private theorem b11_20482 : free 614766409 20482 11 = true :=
  free_join _ 20482 10 b10_20482 b10_21506
private theorem b11_22530 : free 614766409 22530 11 = true :=
  free_join _ 22530 10 b10_22530 b10_23554
private theorem b12_2 : free 614766409 2 12 = true :=
  free_join _ 2 11 b11_2 b11_2050
private theorem b12_4098 : free 614766409 4098 12 = true :=
  free_join _ 4098 11 b11_4098 b11_6146
private theorem b12_8194 : free 614766409 8194 12 = true :=
  free_join _ 8194 11 b11_8194 b11_10242
private theorem b12_12290 : free 614766409 12290 12 = true :=
  free_join _ 12290 11 b11_12290 b11_14338
private theorem b12_16386 : free 614766409 16386 12 = true :=
  free_join _ 16386 11 b11_16386 b11_18434
private theorem b12_20482 : free 614766409 20482 12 = true :=
  free_join _ 20482 11 b11_20482 b11_22530
private theorem b13_2 : free 614766409 2 13 = true :=
  free_join _ 2 12 b12_2 b12_4098
private theorem b13_8194 : free 614766409 8194 13 = true :=
  free_join _ 8194 12 b12_8194 b12_12290
private theorem b13_16386 : free 614766409 16386 13 = true :=
  free_join _ 16386 12 b12_16386 b12_20482
private theorem b14_2 : free 614766409 2 14 = true :=
  free_join _ 2 13 b13_2 b13_8194

theorem p614766409 : PrimeDivisors 614766409 := by
  apply prime_by_sieve (bound := 24794) (by decide) (by decide)
  intro d lo hi
  by_cases cut0 : d < 16386
  · exact free_sound _ 2 14 d b14_2 (by omega) cut0
  by_cases cut1 : d < 24578
  · exact free_sound _ 16386 13 d b13_16386 (by omega) cut1
  exact free_sound _ 24578 8 d b8_24578 (by omega) (Nat.lt_of_le_of_lt hi (by decide))

end EndpointIntermediate
