prelude
import CycleFamily
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic

namespace VegaFaceMasks
open VegaC00Primitive
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def independentMasks : List Nat := [0,1,2,3,4,6,8,12,16,17,24,32,36,40,44,48,56,64,65,66,67,80,81,128,129,130,131,132,134,136,140,160,164,168,172,256,260,264,268,272,280,288,292,296,300,304,312,320,336,512,513,514,515,528,529,544,560,576,577,578,579,592,593,640,641,642,643,672,1024,1025,1026,1027,1028,1030,1032,1036,1088,1089,1090,1091,1152,1153,1154,1155,1156,1158,1160,1164,1280,1284,1288,1292,1344,2048,2049,2050,2051,2052,2054,2056,2060,2064,2065,2072,2112,2113,2114,2115,2128,2129,2304,2308,2312,2316,2320,2328,2368,2384,3072,3073,3074,3075,3076,3078,3080,3084,3136,3137,3138,3139,3328,3332,3336,3340,3392,4096,4097,4098,4099,4100,4102,4104,4108,4112,4113,4120,4128,4132,4136,4140,4144,4152,4224,4225,4226,4227,4228,4230,4232,4236,4256,4260,4264,4268,4608,4609,4610,4611,4624,4625,4640,4656,4736,4737,4738,4739,4768]
def cycleMasks : List Nat := [31,55,94,118,218,242,279,405,453,457,458,481,482,542,790,916,964,968,1077,1140,1264,1562,1573,1577,1578,1636,1640,1810,1825,1826,1936,2226,2465,2466,2597,2601,2602,2660,2664,2708,2756,2760,2849,2850,3248,3728,4421,4425,4426,4449,4450,4932,4936,5204,5328,5394,5409,5410,5520,5700,5704,6433,6434,6724,6728,7312]
def size (m : Nat) : Nat := tabulateSum 13 (VegaCycleCensus.indicator m)
def overlap (m c : Nat) : Nat := mass (VegaCycleCensus.indicator c) m

def independent (m : Nat) : Bool :=
  every 13 (fun i => either (no (bit m i)) (canAdd m i))
def pentagon (c : Nat) : Bool :=
  both (Nat.beq (size c) 5) (VegaCycleCensus.inducedCycle c)
def listed (l : List Nat) (m : Nat) : Bool := l.any (fun n => Nat.beq n m)

theorem listed_iff (l : List Nat) (m : Nat) : listed l m = true ↔ m ∈ l := by
  constructor
  · intro h
    obtain ⟨n,hn,eq⟩ := List.any_eq_true.mp h
    exact (Nat.eq_of_beq_eq_true eq) ▸ hn
  · intro h
    exact List.any_eq_true.mpr ⟨m,h,Eq.mpr Nat.beq_eq rfl⟩

private def agrees (m : Nat) : Bool :=
  both (equalBool (independent m) (listed independentMasks m))
    (equalBool (pentagon m) (listed cycleMasks m))

/-- Divide the exact integer interval into disjoint equal halves. -/
private def block : Nat → Nat → Bool
  | 0, base => agrees base
  | n + 1, base => VegaC00Primitive.both (block n base) (block n (base + 2^n))

private theorem both_ok {a b : Bool} (ha : a = true) (hb : b = true) :
    VegaC00Primitive.both a b = true := by cases ha; cases hb; rfl

private theorem both_split {a b : Bool} (h : VegaC00Primitive.both a b = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [VegaC00Primitive.both]

private theorem equal_of_checked {a b : Bool} (h : VegaC00Primitive.equalBool a b = true) :
    a = b := by cases a <;> cases b <;> simp_all [VegaC00Primitive.equalBool, VegaC00Primitive.no]

private theorem block_at (n : Nat) : ∀ base m, block n base = true →
    base ≤ m → m < base + 2^n → agrees m = true := by
  induction n with
  | zero =>
    intro base m h hlo hhi
    have he : m = base := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
    subst m
    exact h
  | succ n ih =>
    intro base m h hlo hhi
    change VegaC00Primitive.both (block n base) (block n (base + 2^n)) = true at h
    obtain ⟨hl, hr⟩ := both_split h
    have hend : m < base + 2^n + 2^n := by
      simpa only [Nat.pow_succ, Nat.mul_two, Nat.add_assoc] using hhi
    by_cases hmid : m < base + 2^n
    · exact ih base m hl hlo hmid
    · exact ih (base + 2^n) m hr (Nat.le_of_not_lt hmid) hend

private theorem range6_0 : block 6 0 = true := rfl
private theorem range6_64 : block 6 64 = true := rfl
private theorem range6_128 : block 6 128 = true := rfl
private theorem range6_192 : block 6 192 = true := rfl
private theorem range6_256 : block 6 256 = true := rfl
private theorem range6_320 : block 6 320 = true := rfl
private theorem range6_384 : block 6 384 = true := rfl
private theorem range6_448 : block 6 448 = true := rfl
private theorem range6_512 : block 6 512 = true := rfl
private theorem range6_576 : block 6 576 = true := rfl
private theorem range6_640 : block 6 640 = true := rfl
private theorem range6_704 : block 6 704 = true := rfl
private theorem range6_768 : block 6 768 = true := rfl
private theorem range6_832 : block 6 832 = true := rfl
private theorem range6_896 : block 6 896 = true := rfl
private theorem range6_960 : block 6 960 = true := rfl
private theorem range6_1024 : block 6 1024 = true := rfl
private theorem range6_1088 : block 6 1088 = true := rfl
private theorem range6_1152 : block 6 1152 = true := rfl
private theorem range6_1216 : block 6 1216 = true := rfl
private theorem range6_1280 : block 6 1280 = true := rfl
private theorem range6_1344 : block 6 1344 = true := rfl
private theorem range6_1408 : block 6 1408 = true := rfl
private theorem range6_1472 : block 6 1472 = true := rfl
private theorem range6_1536 : block 6 1536 = true := rfl
private theorem range6_1600 : block 6 1600 = true := rfl
private theorem range6_1664 : block 6 1664 = true := rfl
private theorem range6_1728 : block 6 1728 = true := rfl
private theorem range6_1792 : block 6 1792 = true := rfl
private theorem range6_1856 : block 6 1856 = true := rfl
private theorem range6_1920 : block 6 1920 = true := rfl
private theorem range6_1984 : block 6 1984 = true := rfl
private theorem range6_2048 : block 6 2048 = true := rfl
private theorem range6_2112 : block 6 2112 = true := rfl
private theorem range6_2176 : block 6 2176 = true := rfl
private theorem range6_2240 : block 6 2240 = true := rfl
private theorem range6_2304 : block 6 2304 = true := rfl
private theorem range6_2368 : block 6 2368 = true := rfl
private theorem range6_2432 : block 6 2432 = true := rfl
private theorem range6_2496 : block 6 2496 = true := rfl
private theorem range6_2560 : block 6 2560 = true := rfl
private theorem range6_2624 : block 6 2624 = true := rfl
private theorem range6_2688 : block 6 2688 = true := rfl
private theorem range6_2752 : block 6 2752 = true := rfl
private theorem range6_2816 : block 6 2816 = true := rfl
private theorem range6_2880 : block 6 2880 = true := rfl
private theorem range6_2944 : block 6 2944 = true := rfl
private theorem range6_3008 : block 6 3008 = true := rfl
private theorem range6_3072 : block 6 3072 = true := rfl
private theorem range6_3136 : block 6 3136 = true := rfl
private theorem range6_3200 : block 6 3200 = true := rfl
private theorem range6_3264 : block 6 3264 = true := rfl
private theorem range6_3328 : block 6 3328 = true := rfl
private theorem range6_3392 : block 6 3392 = true := rfl
private theorem range6_3456 : block 6 3456 = true := rfl
private theorem range6_3520 : block 6 3520 = true := rfl
private theorem range6_3584 : block 6 3584 = true := rfl
private theorem range6_3648 : block 6 3648 = true := rfl
private theorem range6_3712 : block 6 3712 = true := rfl
private theorem range6_3776 : block 6 3776 = true := rfl
private theorem range6_3840 : block 6 3840 = true := rfl
private theorem range6_3904 : block 6 3904 = true := rfl
private theorem range6_3968 : block 6 3968 = true := rfl
private theorem range6_4032 : block 6 4032 = true := rfl
private theorem range6_4096 : block 6 4096 = true := rfl
private theorem range6_4160 : block 6 4160 = true := rfl
private theorem range6_4224 : block 6 4224 = true := rfl
private theorem range6_4288 : block 6 4288 = true := rfl
private theorem range6_4352 : block 6 4352 = true := rfl
private theorem range6_4416 : block 6 4416 = true := rfl
private theorem range6_4480 : block 6 4480 = true := rfl
private theorem range6_4544 : block 6 4544 = true := rfl
private theorem range6_4608 : block 6 4608 = true := rfl
private theorem range6_4672 : block 6 4672 = true := rfl
private theorem range6_4736 : block 6 4736 = true := rfl
private theorem range6_4800 : block 6 4800 = true := rfl
private theorem range6_4864 : block 6 4864 = true := rfl
private theorem range6_4928 : block 6 4928 = true := rfl
private theorem range6_4992 : block 6 4992 = true := rfl
private theorem range6_5056 : block 6 5056 = true := rfl
private theorem range6_5120 : block 6 5120 = true := rfl
private theorem range6_5184 : block 6 5184 = true := rfl
private theorem range6_5248 : block 6 5248 = true := rfl
private theorem range6_5312 : block 6 5312 = true := rfl
private theorem range6_5376 : block 6 5376 = true := rfl
private theorem range6_5440 : block 6 5440 = true := rfl
private theorem range6_5504 : block 6 5504 = true := rfl
private theorem range6_5568 : block 6 5568 = true := rfl
private theorem range6_5632 : block 6 5632 = true := rfl
private theorem range6_5696 : block 6 5696 = true := rfl
private theorem range6_5760 : block 6 5760 = true := rfl
private theorem range6_5824 : block 6 5824 = true := rfl
private theorem range6_5888 : block 6 5888 = true := rfl
private theorem range6_5952 : block 6 5952 = true := rfl
private theorem range6_6016 : block 6 6016 = true := rfl
private theorem range6_6080 : block 6 6080 = true := rfl
private theorem range6_6144 : block 6 6144 = true := rfl
private theorem range6_6208 : block 6 6208 = true := rfl
private theorem range6_6272 : block 6 6272 = true := rfl
private theorem range6_6336 : block 6 6336 = true := rfl
private theorem range6_6400 : block 6 6400 = true := rfl
private theorem range6_6464 : block 6 6464 = true := rfl
private theorem range6_6528 : block 6 6528 = true := rfl
private theorem range6_6592 : block 6 6592 = true := rfl
private theorem range6_6656 : block 6 6656 = true := rfl
private theorem range6_6720 : block 6 6720 = true := rfl
private theorem range6_6784 : block 6 6784 = true := rfl
private theorem range6_6848 : block 6 6848 = true := rfl
private theorem range6_6912 : block 6 6912 = true := rfl
private theorem range6_6976 : block 6 6976 = true := rfl
private theorem range6_7040 : block 6 7040 = true := rfl
private theorem range6_7104 : block 6 7104 = true := rfl
private theorem range6_7168 : block 6 7168 = true := rfl
private theorem range6_7232 : block 6 7232 = true := rfl
private theorem range6_7296 : block 6 7296 = true := rfl
private theorem range6_7360 : block 6 7360 = true := rfl
private theorem range6_7424 : block 6 7424 = true := rfl
private theorem range6_7488 : block 6 7488 = true := rfl
private theorem range6_7552 : block 6 7552 = true := rfl
private theorem range6_7616 : block 6 7616 = true := rfl
private theorem range6_7680 : block 6 7680 = true := rfl
private theorem range6_7744 : block 6 7744 = true := rfl
private theorem range6_7808 : block 6 7808 = true := rfl
private theorem range6_7872 : block 6 7872 = true := rfl
private theorem range6_7936 : block 6 7936 = true := rfl
private theorem range6_8000 : block 6 8000 = true := rfl
private theorem range6_8064 : block 6 8064 = true := rfl
private theorem range6_8128 : block 6 8128 = true := rfl
private theorem range7_0 : block 7 0 = true := both_ok range6_0 range6_64
private theorem range7_128 : block 7 128 = true := both_ok range6_128 range6_192
private theorem range7_256 : block 7 256 = true := both_ok range6_256 range6_320
private theorem range7_384 : block 7 384 = true := both_ok range6_384 range6_448
private theorem range7_512 : block 7 512 = true := both_ok range6_512 range6_576
private theorem range7_640 : block 7 640 = true := both_ok range6_640 range6_704
private theorem range7_768 : block 7 768 = true := both_ok range6_768 range6_832
private theorem range7_896 : block 7 896 = true := both_ok range6_896 range6_960
private theorem range7_1024 : block 7 1024 = true := both_ok range6_1024 range6_1088
private theorem range7_1152 : block 7 1152 = true := both_ok range6_1152 range6_1216
private theorem range7_1280 : block 7 1280 = true := both_ok range6_1280 range6_1344
private theorem range7_1408 : block 7 1408 = true := both_ok range6_1408 range6_1472
private theorem range7_1536 : block 7 1536 = true := both_ok range6_1536 range6_1600
private theorem range7_1664 : block 7 1664 = true := both_ok range6_1664 range6_1728
private theorem range7_1792 : block 7 1792 = true := both_ok range6_1792 range6_1856
private theorem range7_1920 : block 7 1920 = true := both_ok range6_1920 range6_1984
private theorem range7_2048 : block 7 2048 = true := both_ok range6_2048 range6_2112
private theorem range7_2176 : block 7 2176 = true := both_ok range6_2176 range6_2240
private theorem range7_2304 : block 7 2304 = true := both_ok range6_2304 range6_2368
private theorem range7_2432 : block 7 2432 = true := both_ok range6_2432 range6_2496
private theorem range7_2560 : block 7 2560 = true := both_ok range6_2560 range6_2624
private theorem range7_2688 : block 7 2688 = true := both_ok range6_2688 range6_2752
private theorem range7_2816 : block 7 2816 = true := both_ok range6_2816 range6_2880
private theorem range7_2944 : block 7 2944 = true := both_ok range6_2944 range6_3008
private theorem range7_3072 : block 7 3072 = true := both_ok range6_3072 range6_3136
private theorem range7_3200 : block 7 3200 = true := both_ok range6_3200 range6_3264
private theorem range7_3328 : block 7 3328 = true := both_ok range6_3328 range6_3392
private theorem range7_3456 : block 7 3456 = true := both_ok range6_3456 range6_3520
private theorem range7_3584 : block 7 3584 = true := both_ok range6_3584 range6_3648
private theorem range7_3712 : block 7 3712 = true := both_ok range6_3712 range6_3776
private theorem range7_3840 : block 7 3840 = true := both_ok range6_3840 range6_3904
private theorem range7_3968 : block 7 3968 = true := both_ok range6_3968 range6_4032
private theorem range7_4096 : block 7 4096 = true := both_ok range6_4096 range6_4160
private theorem range7_4224 : block 7 4224 = true := both_ok range6_4224 range6_4288
private theorem range7_4352 : block 7 4352 = true := both_ok range6_4352 range6_4416
private theorem range7_4480 : block 7 4480 = true := both_ok range6_4480 range6_4544
private theorem range7_4608 : block 7 4608 = true := both_ok range6_4608 range6_4672
private theorem range7_4736 : block 7 4736 = true := both_ok range6_4736 range6_4800
private theorem range7_4864 : block 7 4864 = true := both_ok range6_4864 range6_4928
private theorem range7_4992 : block 7 4992 = true := both_ok range6_4992 range6_5056
private theorem range7_5120 : block 7 5120 = true := both_ok range6_5120 range6_5184
private theorem range7_5248 : block 7 5248 = true := both_ok range6_5248 range6_5312
private theorem range7_5376 : block 7 5376 = true := both_ok range6_5376 range6_5440
private theorem range7_5504 : block 7 5504 = true := both_ok range6_5504 range6_5568
private theorem range7_5632 : block 7 5632 = true := both_ok range6_5632 range6_5696
private theorem range7_5760 : block 7 5760 = true := both_ok range6_5760 range6_5824
private theorem range7_5888 : block 7 5888 = true := both_ok range6_5888 range6_5952
private theorem range7_6016 : block 7 6016 = true := both_ok range6_6016 range6_6080
private theorem range7_6144 : block 7 6144 = true := both_ok range6_6144 range6_6208
private theorem range7_6272 : block 7 6272 = true := both_ok range6_6272 range6_6336
private theorem range7_6400 : block 7 6400 = true := both_ok range6_6400 range6_6464
private theorem range7_6528 : block 7 6528 = true := both_ok range6_6528 range6_6592
private theorem range7_6656 : block 7 6656 = true := both_ok range6_6656 range6_6720
private theorem range7_6784 : block 7 6784 = true := both_ok range6_6784 range6_6848
private theorem range7_6912 : block 7 6912 = true := both_ok range6_6912 range6_6976
private theorem range7_7040 : block 7 7040 = true := both_ok range6_7040 range6_7104
private theorem range7_7168 : block 7 7168 = true := both_ok range6_7168 range6_7232
private theorem range7_7296 : block 7 7296 = true := both_ok range6_7296 range6_7360
private theorem range7_7424 : block 7 7424 = true := both_ok range6_7424 range6_7488
private theorem range7_7552 : block 7 7552 = true := both_ok range6_7552 range6_7616
private theorem range7_7680 : block 7 7680 = true := both_ok range6_7680 range6_7744
private theorem range7_7808 : block 7 7808 = true := both_ok range6_7808 range6_7872
private theorem range7_7936 : block 7 7936 = true := both_ok range6_7936 range6_8000
private theorem range7_8064 : block 7 8064 = true := both_ok range6_8064 range6_8128
private theorem range8_0 : block 8 0 = true := both_ok range7_0 range7_128
private theorem range8_256 : block 8 256 = true := both_ok range7_256 range7_384
private theorem range8_512 : block 8 512 = true := both_ok range7_512 range7_640
private theorem range8_768 : block 8 768 = true := both_ok range7_768 range7_896
private theorem range8_1024 : block 8 1024 = true := both_ok range7_1024 range7_1152
private theorem range8_1280 : block 8 1280 = true := both_ok range7_1280 range7_1408
private theorem range8_1536 : block 8 1536 = true := both_ok range7_1536 range7_1664
private theorem range8_1792 : block 8 1792 = true := both_ok range7_1792 range7_1920
private theorem range8_2048 : block 8 2048 = true := both_ok range7_2048 range7_2176
private theorem range8_2304 : block 8 2304 = true := both_ok range7_2304 range7_2432
private theorem range8_2560 : block 8 2560 = true := both_ok range7_2560 range7_2688
private theorem range8_2816 : block 8 2816 = true := both_ok range7_2816 range7_2944
private theorem range8_3072 : block 8 3072 = true := both_ok range7_3072 range7_3200
private theorem range8_3328 : block 8 3328 = true := both_ok range7_3328 range7_3456
private theorem range8_3584 : block 8 3584 = true := both_ok range7_3584 range7_3712
private theorem range8_3840 : block 8 3840 = true := both_ok range7_3840 range7_3968
private theorem range8_4096 : block 8 4096 = true := both_ok range7_4096 range7_4224
private theorem range8_4352 : block 8 4352 = true := both_ok range7_4352 range7_4480
private theorem range8_4608 : block 8 4608 = true := both_ok range7_4608 range7_4736
private theorem range8_4864 : block 8 4864 = true := both_ok range7_4864 range7_4992
private theorem range8_5120 : block 8 5120 = true := both_ok range7_5120 range7_5248
private theorem range8_5376 : block 8 5376 = true := both_ok range7_5376 range7_5504
private theorem range8_5632 : block 8 5632 = true := both_ok range7_5632 range7_5760
private theorem range8_5888 : block 8 5888 = true := both_ok range7_5888 range7_6016
private theorem range8_6144 : block 8 6144 = true := both_ok range7_6144 range7_6272
private theorem range8_6400 : block 8 6400 = true := both_ok range7_6400 range7_6528
private theorem range8_6656 : block 8 6656 = true := both_ok range7_6656 range7_6784
private theorem range8_6912 : block 8 6912 = true := both_ok range7_6912 range7_7040
private theorem range8_7168 : block 8 7168 = true := both_ok range7_7168 range7_7296
private theorem range8_7424 : block 8 7424 = true := both_ok range7_7424 range7_7552
private theorem range8_7680 : block 8 7680 = true := both_ok range7_7680 range7_7808
private theorem range8_7936 : block 8 7936 = true := both_ok range7_7936 range7_8064
private theorem range9_0 : block 9 0 = true := both_ok range8_0 range8_256
private theorem range9_512 : block 9 512 = true := both_ok range8_512 range8_768
private theorem range9_1024 : block 9 1024 = true := both_ok range8_1024 range8_1280
private theorem range9_1536 : block 9 1536 = true := both_ok range8_1536 range8_1792
private theorem range9_2048 : block 9 2048 = true := both_ok range8_2048 range8_2304
private theorem range9_2560 : block 9 2560 = true := both_ok range8_2560 range8_2816
private theorem range9_3072 : block 9 3072 = true := both_ok range8_3072 range8_3328
private theorem range9_3584 : block 9 3584 = true := both_ok range8_3584 range8_3840
private theorem range9_4096 : block 9 4096 = true := both_ok range8_4096 range8_4352
private theorem range9_4608 : block 9 4608 = true := both_ok range8_4608 range8_4864
private theorem range9_5120 : block 9 5120 = true := both_ok range8_5120 range8_5376
private theorem range9_5632 : block 9 5632 = true := both_ok range8_5632 range8_5888
private theorem range9_6144 : block 9 6144 = true := both_ok range8_6144 range8_6400
private theorem range9_6656 : block 9 6656 = true := both_ok range8_6656 range8_6912
private theorem range9_7168 : block 9 7168 = true := both_ok range8_7168 range8_7424
private theorem range9_7680 : block 9 7680 = true := both_ok range8_7680 range8_7936
private theorem range10_0 : block 10 0 = true := both_ok range9_0 range9_512
private theorem range10_1024 : block 10 1024 = true := both_ok range9_1024 range9_1536
private theorem range10_2048 : block 10 2048 = true := both_ok range9_2048 range9_2560
private theorem range10_3072 : block 10 3072 = true := both_ok range9_3072 range9_3584
private theorem range10_4096 : block 10 4096 = true := both_ok range9_4096 range9_4608
private theorem range10_5120 : block 10 5120 = true := both_ok range9_5120 range9_5632
private theorem range10_6144 : block 10 6144 = true := both_ok range9_6144 range9_6656
private theorem range10_7168 : block 10 7168 = true := both_ok range9_7168 range9_7680
private theorem range11_0 : block 11 0 = true := both_ok range10_0 range10_1024
private theorem range11_2048 : block 11 2048 = true := both_ok range10_2048 range10_3072
private theorem range11_4096 : block 11 4096 = true := both_ok range10_4096 range10_5120
private theorem range11_6144 : block 11 6144 = true := both_ok range10_6144 range10_7168
private theorem range12_0 : block 12 0 = true := both_ok range11_0 range11_2048
private theorem range12_4096 : block 12 4096 = true := both_ok range11_4096 range11_6144
private theorem range13_0 : block 13 0 = true := both_ok range12_0 range12_4096


theorem independent_iff (m : Nat) (small : m < 8192) :
    independent m = true ↔ m ∈ independentMasks := by
  have h := block_at 13 0 m range13_0 (Nat.zero_le m) (by exact small)
  rw [equal_of_checked (both_split h).1]
  exact listed_iff _ _

theorem pentagon_iff (m : Nat) (small : m < 8192) :
    pentagon m = true ↔ m ∈ cycleMasks := by
  have h := block_at 13 0 m range13_0 (Nat.zero_le m) (by exact small)
  rw [equal_of_checked (both_split h).2]
  exact listed_iff _ _

theorem exact_lengths : independentMasks.length=177 ∧ cycleMasks.length=66 := ⟨rfl,rfl⟩

end
end VegaFaceMasks
#print axioms VegaFaceMasks.independent_iff
#print axioms VegaFaceMasks.pentagon_iff
#print axioms VegaFaceMasks.exact_lengths
