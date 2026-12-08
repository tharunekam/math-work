import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas

namespace Erdos1052.BinaryLayers

private theorem odd_powers_mod {q x : Nat} (hone : 1 % q = 1)
    (hsquare : x ^ 2 % q = 1) (k : Nat) : x ^ (2 * k + 1) % q = x % q := by
  rw [Nat.pow_add_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) k q,
    hsquare, Nat.one_pow, hone, Nat.one_mul, Nat.mod_mod]

theorem layer_of_residue {q e r : Nat} (hone : 1 % q = 1)
    (hsquare : r ^ 2 % q = 1) (hminus : (r + 1) % q = 0)
    (hbase : 2 ^ e % q = r) (k : Nat) : q ∣ 2 ^ (e * (2 * k + 1)) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_mul]
  have hsq : (2 ^ e) ^ 2 % q = 1 := by
    rw [Nat.pow_mod (2 ^ e) 2 q, hbase, hsquare]
  have hzero : (2 ^ e + 1) % q = 0 := by
    rw [Nat.add_mod, hbase, hone, hminus]
  exact (Nat.add_mod_eq_add_mod_right 1 (odd_powers_mod hone hsq k)).trans hzero

private theorem double_residue {q e r : Nat} (h : 2 ^ e % q = r) :
    2 ^ (e + e) % q = r * r % q := by
  rw [Nat.pow_add, Nat.mul_mod, h]

private theorem append_residue {q e r : Nat} (h : 2 ^ e % q = r) (hTwo : 2 % q = 2) :
    2 ^ (e + 1) % q = r * 2 % q := by
  rw [Nat.pow_add_one, Nat.mul_mod, h, hTwo]

structure Layer where
  index : Nat
  orderHalf : Nat
  divisor : Nat
  hOne : 1 % divisor = 1
  hSquare : (divisor - 1) ^ 2 % divisor = 1
  hNeg : (divisor - 1 + 1) % divisor = 0
  hPower : 2 ^ orderHalf % divisor = divisor - 1

theorem Layer.forces (l : Layer) (k : Nat) :
    l.divisor ∣ 2 ^ (l.orderHalf * (2 * k + 1)) + 1 :=
  layer_of_residue l.hOne l.hSquare l.hNeg l.hPower k

private theorem residue_3 : 2 ^ (768 : Nat) % 212780015855109121 = 212780015855109120 := by
  have h1 : 2 ^ (1 : Nat) % 212780015855109121 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 212780015855109121 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 212780015855109121 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 212780015855109121 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 212780015855109121 = 4096 := double_residue h6
  have h24 : 2 ^ (24 : Nat) % 212780015855109121 = 16777216 := double_residue h12
  have h48 : 2 ^ (48 : Nat) % 212780015855109121 = 281474976710656 := double_residue h24
  have h96 : 2 ^ (96 : Nat) % 212780015855109121 = 174694123468102179 := double_residue h48
  have h192 : 2 ^ (192 : Nat) % 212780015855109121 = 16109605463896994 := double_residue h96
  have h384 : 2 ^ (384 : Nat) % 212780015855109121 = 164778190240859783 := double_residue h192
  have h768 : 2 ^ (768 : Nat) % 212780015855109121 = 212780015855109120 := double_residue h384
  exact h768

private theorem residue_5 : 2 ^ (1280 : Nat) % 272693971663300508935482867377449426442211453531320321 = 272693971663300508935482867377449426442211453531320320 := by
  have h1 : 2 ^ (1 : Nat) % 272693971663300508935482867377449426442211453531320321 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 272693971663300508935482867377449426442211453531320321 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 272693971663300508935482867377449426442211453531320321 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 272693971663300508935482867377449426442211453531320321 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 272693971663300508935482867377449426442211453531320321 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 272693971663300508935482867377449426442211453531320321 = 1048576 := double_residue h10
  have h40 : 2 ^ (40 : Nat) % 272693971663300508935482867377449426442211453531320321 = 1099511627776 := double_residue h20
  have h80 : 2 ^ (80 : Nat) % 272693971663300508935482867377449426442211453531320321 = 1208925819614629174706176 := double_residue h40
  have h160 : 2 ^ (160 : Nat) % 272693971663300508935482867377449426442211453531320321 = 1461501637330902918203684832716283019655932542976 := double_residue h80
  have h320 : 2 ^ (320 : Nat) % 272693971663300508935482867377449426442211453531320321 = 172170121348912012670403180854500734270646507031932076 := double_residue h160
  have h640 : 2 ^ (640 : Nat) % 272693971663300508935482867377449426442211453531320321 = 56811621606929751846319043967890448766152740482871420 := double_residue h320
  have h1280 : 2 ^ (1280 : Nat) % 272693971663300508935482867377449426442211453531320321 = 272693971663300508935482867377449426442211453531320320 := double_residue h640
  exact h1280

private theorem residue_7 : 2 ^ (1792 : Nat) % 39408279234713721262395113721857 = 39408279234713721262395113721856 := by
  have h1 : 2 ^ (1 : Nat) % 39408279234713721262395113721857 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 39408279234713721262395113721857 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 39408279234713721262395113721857 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 39408279234713721262395113721857 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 39408279234713721262395113721857 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 39408279234713721262395113721857 = 16384 := double_residue h7
  have h28 : 2 ^ (28 : Nat) % 39408279234713721262395113721857 = 268435456 := double_residue h14
  have h56 : 2 ^ (56 : Nat) % 39408279234713721262395113721857 = 72057594037927936 := double_residue h28
  have h112 : 2 ^ (112 : Nat) % 39408279234713721262395113721857 = 29812278787330143156736431656829 := double_residue h56
  have h224 : 2 ^ (224 : Nat) % 39408279234713721262395113721857 = 17938549458915539285194337667814 := double_residue h112
  have h448 : 2 ^ (448 : Nat) % 39408279234713721262395113721857 = 15235132627308402512642299200779 := double_residue h224
  have h896 : 2 ^ (896 : Nat) % 39408279234713721262395113721857 = 7439224221171156402911061047574 := double_residue h448
  have h1792 : 2 ^ (1792 : Nat) % 39408279234713721262395113721857 = 39408279234713721262395113721856 := double_residue h896
  exact h1792

private theorem residue_11 : 2 ^ (2816 : Nat) % 20260487895221056625110711931600897 = 20260487895221056625110711931600896 := by
  have h1 : 2 ^ (1 : Nat) % 20260487895221056625110711931600897 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 20260487895221056625110711931600897 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 20260487895221056625110711931600897 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 20260487895221056625110711931600897 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 20260487895221056625110711931600897 = 1024 := double_residue h5
  have h11 : 2 ^ (11 : Nat) % 20260487895221056625110711931600897 = 2048 := append_residue h10 rfl
  have h22 : 2 ^ (22 : Nat) % 20260487895221056625110711931600897 = 4194304 := double_residue h11
  have h44 : 2 ^ (44 : Nat) % 20260487895221056625110711931600897 = 17592186044416 := double_residue h22
  have h88 : 2 ^ (88 : Nat) % 20260487895221056625110711931600897 = 309485009821345068724781056 := double_residue h44
  have h176 : 2 ^ (176 : Nat) % 20260487895221056625110711931600897 = 2862334314292369346908854951725951 := double_residue h88
  have h352 : 2 ^ (352 : Nat) % 20260487895221056625110711931600897 = 19161564393408001712892958527285025 := double_residue h176
  have h704 : 2 ^ (704 : Nat) % 20260487895221056625110711931600897 = 16293968028089671396771648279037832 := double_residue h352
  have h1408 : 2 ^ (1408 : Nat) % 20260487895221056625110711931600897 = 4472419863390913239313457189904438 := double_residue h704
  have h2816 : 2 ^ (2816 : Nat) % 20260487895221056625110711931600897 = 20260487895221056625110711931600896 := double_residue h1408
  exact h2816

private theorem residue_19 : 2 ^ (4864 : Nat) % 12451841 = 12451840 := by
  have h1 : 2 ^ (1 : Nat) % 12451841 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 12451841 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 12451841 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 12451841 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 12451841 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 12451841 = 262144 := double_residue h9
  have h19 : 2 ^ (19 : Nat) % 12451841 = 524288 := append_residue h18 rfl
  have h38 : 2 ^ (38 : Nat) % 12451841 = 3516869 := double_residue h19
  have h76 : 2 ^ (76 : Nat) % 12451841 = 3705225 := double_residue h38
  have h152 : 2 ^ (152 : Nat) % 12451841 = 2168962 := double_residue h76
  have h304 : 2 ^ (304 : Nat) % 12451841 = 3464757 := double_residue h152
  have h608 : 2 ^ (608 : Nat) % 12451841 = 7553292 := double_residue h304
  have h1216 : 2 ^ (1216 : Nat) % 12451841 = 1388234 := double_residue h608
  have h2432 : 2 ^ (2432 : Nat) % 12451841 = 9755345 := double_residue h1216
  have h4864 : 2 ^ (4864 : Nat) % 12451841 = 12451840 := double_residue h2432
  exact h4864

private theorem residue_23 : 2 ^ (5888 : Nat) % 159865721861311489 = 159865721861311488 := by
  have h1 : 2 ^ (1 : Nat) % 159865721861311489 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 159865721861311489 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 159865721861311489 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 159865721861311489 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 159865721861311489 = 1024 := double_residue h5
  have h11 : 2 ^ (11 : Nat) % 159865721861311489 = 2048 := append_residue h10 rfl
  have h22 : 2 ^ (22 : Nat) % 159865721861311489 = 4194304 := double_residue h11
  have h23 : 2 ^ (23 : Nat) % 159865721861311489 = 8388608 := append_residue h22 rfl
  have h46 : 2 ^ (46 : Nat) % 159865721861311489 = 70368744177664 := double_residue h23
  have h92 : 2 ^ (92 : Nat) % 159865721861311489 = 86784650235232033 := double_residue h46
  have h184 : 2 ^ (184 : Nat) % 159865721861311489 = 94403461843236597 := double_residue h92
  have h368 : 2 ^ (368 : Nat) % 159865721861311489 = 106200507294946082 := double_residue h184
  have h736 : 2 ^ (736 : Nat) % 159865721861311489 = 143315431929144937 := double_residue h368
  have h1472 : 2 ^ (1472 : Nat) % 159865721861311489 = 108370907010992846 := double_residue h736
  have h2944 : 2 ^ (2944 : Nat) % 159865721861311489 = 16127654599771157 := double_residue h1472
  have h5888 : 2 ^ (5888 : Nat) % 159865721861311489 = 159865721861311488 := double_residue h2944
  exact h5888

private theorem residue_29 : 2 ^ (7424 : Nat) % 28569335887777793 = 28569335887777792 := by
  have h1 : 2 ^ (1 : Nat) % 28569335887777793 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 28569335887777793 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 28569335887777793 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 28569335887777793 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 28569335887777793 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 28569335887777793 = 16384 := double_residue h7
  have h28 : 2 ^ (28 : Nat) % 28569335887777793 = 268435456 := double_residue h14
  have h29 : 2 ^ (29 : Nat) % 28569335887777793 = 536870912 := append_residue h28 rfl
  have h58 : 2 ^ (58 : Nat) % 28569335887777793 = 2537017273933814 := double_residue h29
  have h116 : 2 ^ (116 : Nat) % 28569335887777793 = 3011080391777228 := double_residue h58
  have h232 : 2 ^ (232 : Nat) % 28569335887777793 = 25299556455483595 := double_residue h116
  have h464 : 2 ^ (464 : Nat) % 28569335887777793 = 17464709767919742 := double_residue h232
  have h928 : 2 ^ (928 : Nat) % 28569335887777793 = 11095154834866042 := double_residue h464
  have h1856 : 2 ^ (1856 : Nat) % 28569335887777793 = 10322373150989714 := double_residue h928
  have h3712 : 2 ^ (3712 : Nat) % 28569335887777793 = 25471612054639312 := double_residue h1856
  have h7424 : 2 ^ (7424 : Nat) % 28569335887777793 = 28569335887777792 := double_residue h3712
  exact h7424

private theorem residue_37 : 2 ^ (9472 : Nat) % 37889 = 37888 := by
  have h1 : 2 ^ (1 : Nat) % 37889 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 37889 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 37889 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 37889 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 37889 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 37889 = 34810 := double_residue h9
  have h36 : 2 ^ (36 : Nat) % 37889 = 7991 := double_residue h18
  have h37 : 2 ^ (37 : Nat) % 37889 = 15982 := append_residue h36 rfl
  have h74 : 2 ^ (74 : Nat) % 37889 = 14575 := double_residue h37
  have h148 : 2 ^ (148 : Nat) % 37889 = 24891 := double_residue h74
  have h296 : 2 ^ (296 : Nat) % 37889 = 953 := double_residue h148
  have h592 : 2 ^ (592 : Nat) % 37889 = 36762 := double_residue h296
  have h1184 : 2 ^ (1184 : Nat) % 37889 = 19792 := double_residue h592
  have h2368 : 2 ^ (2368 : Nat) % 37889 = 26782 := double_residue h1184
  have h4736 : 2 ^ (4736 : Nat) % 37889 = 36754 := double_residue h2368
  have h9472 : 2 ^ (9472 : Nat) % 37889 = 37888 := double_residue h4736
  exact h9472

private theorem residue_41 : 2 ^ (10496 : Nat) % 83969 = 83968 := by
  have h1 : 2 ^ (1 : Nat) % 83969 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 83969 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 83969 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 83969 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 83969 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 83969 = 40948 := double_residue h10
  have h40 : 2 ^ (40 : Nat) % 83969 = 45712 := double_residue h20
  have h41 : 2 ^ (41 : Nat) % 83969 = 7455 := append_residue h40 rfl
  have h82 : 2 ^ (82 : Nat) % 83969 = 73516 := double_residue h41
  have h164 : 2 ^ (164 : Nat) % 83969 = 21540 := double_residue h82
  have h328 : 2 ^ (328 : Nat) % 83969 = 42875 := double_residue h164
  have h656 : 2 ^ (656 : Nat) % 83969 = 16277 := double_residue h328
  have h1312 : 2 ^ (1312 : Nat) % 83969 = 18534 := double_residue h656
  have h2624 : 2 ^ (2624 : Nat) % 83969 = 75946 := double_residue h1312
  have h5248 : 2 ^ (5248 : Nat) % 83969 = 48275 := double_residue h2624
  have h10496 : 2 ^ (10496 : Nat) % 83969 = 83968 := double_residue h5248
  exact h10496

private theorem residue_47 : 2 ^ (12032 : Nat) % 3074224129 = 3074224128 := by
  have h1 : 2 ^ (1 : Nat) % 3074224129 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 3074224129 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 3074224129 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 3074224129 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 3074224129 = 1024 := double_residue h5
  have h11 : 2 ^ (11 : Nat) % 3074224129 = 2048 := append_residue h10 rfl
  have h22 : 2 ^ (22 : Nat) % 3074224129 = 4194304 := double_residue h11
  have h23 : 2 ^ (23 : Nat) % 3074224129 = 8388608 := append_residue h22 rfl
  have h46 : 2 ^ (46 : Nat) % 3074224129 = 2828088983 := double_residue h23
  have h47 : 2 ^ (47 : Nat) % 3074224129 = 2581953837 := append_residue h46 rfl
  have h94 : 2 ^ (94 : Nat) % 3074224129 = 1058214890 := double_residue h47
  have h188 : 2 ^ (188 : Nat) % 3074224129 = 3059901668 := double_residue h94
  have h376 : 2 ^ (376 : Nat) % 3074224129 = 2209864867 := double_residue h188
  have h752 : 2 ^ (752 : Nat) % 3074224129 = 2641608069 := double_residue h376
  have h1504 : 2 ^ (1504 : Nat) % 3074224129 = 2388380223 := double_residue h752
  have h3008 : 2 ^ (3008 : Nat) % 3074224129 = 264031814 := double_residue h1504
  have h6016 : 2 ^ (6016 : Nat) % 3074224129 = 1631655646 := double_residue h3008
  have h12032 : 2 ^ (12032 : Nat) % 3074224129 = 3074224128 := double_residue h6016
  exact h12032

private theorem residue_53 : 2 ^ (176384 : Nat) % 22577153 = 22577152 := by
  have h1 : 2 ^ (1 : Nat) % 22577153 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 22577153 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 22577153 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 22577153 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 22577153 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 22577153 = 1048576 := double_residue h10
  have h21 : 2 ^ (21 : Nat) % 22577153 = 2097152 := append_residue h20 rfl
  have h42 : 2 ^ (42 : Nat) % 22577153 = 17106704 := double_residue h21
  have h43 : 2 ^ (43 : Nat) % 22577153 = 11636255 := append_residue h42 rfl
  have h86 : 2 ^ (86 : Nat) % 22577153 = 19195065 := double_residue h43
  have h172 : 2 ^ (172 : Nat) % 22577153 = 7866671 := double_residue h86
  have h344 : 2 ^ (344 : Nat) % 22577153 = 16974722 := double_residue h172
  have h688 : 2 ^ (688 : Nat) % 22577153 = 888948 := double_residue h344
  have h689 : 2 ^ (689 : Nat) % 22577153 = 1777896 := append_residue h688 rfl
  have h1378 : 2 ^ (1378 : Nat) % 22577153 = 22458204 := double_residue h689
  have h2756 : 2 ^ (2756 : Nat) % 22577153 = 15566823 := double_residue h1378
  have h5512 : 2 ^ (5512 : Nat) % 22577153 = 21801915 := double_residue h2756
  have h11024 : 2 ^ (11024 : Nat) % 22577153 = 12720937 := double_residue h5512
  have h22048 : 2 ^ (22048 : Nat) % 22577153 = 19910256 := double_residue h11024
  have h44096 : 2 ^ (44096 : Nat) % 22577153 = 17139090 := double_residue h22048
  have h88192 : 2 ^ (88192 : Nat) % 22577153 = 3374990 := double_residue h44096
  have h176384 : 2 ^ (176384 : Nat) % 22577153 = 22577152 := double_residue h88192
  exact h176384

private theorem residue_61 : 2 ^ (15616 : Nat) % 812033 = 812032 := by
  have h1 : 2 ^ (1 : Nat) % 812033 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 812033 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 812033 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 812033 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 812033 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 812033 = 16384 := double_residue h7
  have h15 : 2 ^ (15 : Nat) % 812033 = 32768 := append_residue h14 rfl
  have h30 : 2 ^ (30 : Nat) % 812033 = 234198 := double_residue h15
  have h60 : 2 ^ (60 : Nat) % 812033 = 746252 := double_residue h30
  have h61 : 2 ^ (61 : Nat) % 812033 = 680471 := append_residue h60 rfl
  have h122 : 2 ^ (122 : Nat) % 812033 = 76449 := double_residue h61
  have h244 : 2 ^ (244 : Nat) % 812033 = 248100 := double_residue h122
  have h488 : 2 ^ (488 : Nat) % 812033 = 696567 := double_residue h244
  have h976 : 2 ^ (976 : Nat) % 812033 = 439362 := double_residue h488
  have h1952 : 2 ^ (1952 : Nat) % 812033 = 46185 := double_residue h976
  have h3904 : 2 ^ (3904 : Nat) % 812033 = 655567 := double_residue h1952
  have h7808 : 2 ^ (7808 : Nat) % 812033 = 438272 := double_residue h3904
  have h15616 : 2 ^ (15616 : Nat) % 812033 = 812032 := double_residue h7808
  exact h15616

private theorem residue_73 : 2 ^ (18688 : Nat) % 7640476673 = 7640476672 := by
  have h1 : 2 ^ (1 : Nat) % 7640476673 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 7640476673 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 7640476673 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 7640476673 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 7640476673 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 7640476673 = 262144 := double_residue h9
  have h36 : 2 ^ (36 : Nat) % 7640476673 = 7595663352 := double_residue h18
  have h72 : 2 ^ (72 : Nat) % 7640476673 = 3209841048 := double_residue h36
  have h73 : 2 ^ (73 : Nat) % 7640476673 = 6419682096 := append_residue h72 rfl
  have h146 : 2 ^ (146 : Nat) % 7640476673 = 7305128866 := double_residue h73
  have h292 : 2 ^ (292 : Nat) % 7640476673 = 236140594 := double_residue h146
  have h584 : 2 ^ (584 : Nat) % 7640476673 = 3839267031 := double_residue h292
  have h1168 : 2 ^ (1168 : Nat) % 7640476673 = 7114721692 := double_residue h584
  have h2336 : 2 ^ (2336 : Nat) % 7640476673 = 4179968757 := double_residue h1168
  have h4672 : 2 ^ (4672 : Nat) % 7640476673 = 7081483971 := double_residue h2336
  have h9344 : 2 ^ (9344 : Nat) % 7640476673 = 6617372922 := double_residue h4672
  have h18688 : 2 ^ (18688 : Nat) % 7640476673 = 7640476672 := double_residue h9344
  exact h18688

private theorem residue_79 : 2 ^ (20224 : Nat) % 80897 = 80896 := by
  have h1 : 2 ^ (1 : Nat) % 80897 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 80897 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 80897 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 80897 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 80897 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 80897 = 19453 := double_residue h9
  have h19 : 2 ^ (19 : Nat) % 80897 = 38906 := append_residue h18 rfl
  have h38 : 2 ^ (38 : Nat) % 80897 = 13069 := double_residue h19
  have h39 : 2 ^ (39 : Nat) % 80897 = 26138 := append_residue h38 rfl
  have h78 : 2 ^ (78 : Nat) % 80897 = 19879 := double_residue h39
  have h79 : 2 ^ (79 : Nat) % 80897 = 39758 := append_residue h78 rfl
  have h158 : 2 ^ (158 : Nat) % 80897 = 52081 := double_residue h79
  have h316 : 2 ^ (316 : Nat) % 80897 = 35048 := double_residue h158
  have h632 : 2 ^ (632 : Nat) % 80897 = 22256 := double_residue h316
  have h1264 : 2 ^ (1264 : Nat) % 80897 = 78102 := double_residue h632
  have h2528 : 2 ^ (2528 : Nat) % 80897 = 45913 := double_residue h1264
  have h5056 : 2 ^ (5056 : Nat) % 80897 = 70440 := double_residue h2528
  have h10112 : 2 ^ (10112 : Nat) % 80897 = 57002 := double_residue h5056
  have h20224 : 2 ^ (20224 : Nat) % 80897 = 80896 := double_residue h10112
  exact h20224

private theorem residue_83 : 2 ^ (276224 : Nat) % 2303708161 = 2303708160 := by
  have h1 : 2 ^ (1 : Nat) % 2303708161 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 2303708161 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 2303708161 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 2303708161 = 256 := double_residue h4
  have h16 : 2 ^ (16 : Nat) % 2303708161 = 65536 := double_residue h8
  have h32 : 2 ^ (32 : Nat) % 2303708161 = 1991259135 := double_residue h16
  have h33 : 2 ^ (33 : Nat) % 2303708161 = 1678810109 := append_residue h32 rfl
  have h66 : 2 ^ (66 : Nat) % 2303708161 = 1955944039 := double_residue h33
  have h67 : 2 ^ (67 : Nat) % 2303708161 = 1608179917 := append_residue h66 rfl
  have h134 : 2 ^ (134 : Nat) % 2303708161 = 458455700 := double_residue h67
  have h268 : 2 ^ (268 : Nat) % 2303708161 = 1965990419 := double_residue h134
  have h269 : 2 ^ (269 : Nat) % 2303708161 = 1628272677 := append_residue h268 rfl
  have h538 : 2 ^ (538 : Nat) % 2303708161 = 504589777 := double_residue h269
  have h539 : 2 ^ (539 : Nat) % 2303708161 = 1009179554 := append_residue h538 rfl
  have h1078 : 2 ^ (1078 : Nat) % 2303708161 = 794968445 := double_residue h539
  have h1079 : 2 ^ (1079 : Nat) % 2303708161 = 1589936890 := append_residue h1078 rfl
  have h2158 : 2 ^ (2158 : Nat) % 2303708161 = 1972840346 := double_residue h1079
  have h4316 : 2 ^ (4316 : Nat) % 2303708161 = 2204459582 := double_residue h2158
  have h8632 : 2 ^ (8632 : Nat) % 2303708161 = 2145221645 := double_residue h4316
  have h17264 : 2 ^ (17264 : Nat) % 2303708161 = 636150176 := double_residue h8632
  have h34528 : 2 ^ (34528 : Nat) % 2303708161 = 1421976106 := double_residue h17264
  have h69056 : 2 ^ (69056 : Nat) % 2303708161 = 2003567648 := double_residue h34528
  have h138112 : 2 ^ (138112 : Nat) % 2303708161 = 1519626636 := double_residue h69056
  have h276224 : 2 ^ (276224 : Nat) % 2303708161 = 2303708160 := double_residue h138112
  exact h276224

private theorem residue_89 : 2 ^ (296192 : Nat) % 66347009 = 66347008 := by
  have h1 : 2 ^ (1 : Nat) % 66347009 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 66347009 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 66347009 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 66347009 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 66347009 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 66347009 = 262144 := double_residue h9
  have h36 : 2 ^ (36 : Nat) % 66347009 = 50322421 := double_residue h18
  have h72 : 2 ^ (72 : Nat) % 66347009 = 13693423 := double_residue h36
  have h144 : 2 ^ (144 : Nat) % 66347009 = 49315147 := double_residue h72
  have h288 : 2 ^ (288 : Nat) % 66347009 = 6373983 := double_residue h144
  have h289 : 2 ^ (289 : Nat) % 66347009 = 12747966 := append_residue h288 rfl
  have h578 : 2 ^ (578 : Nat) % 66347009 = 7904520 := double_residue h289
  have h1156 : 2 ^ (1156 : Nat) % 66347009 = 3215767 := double_residue h578
  have h1157 : 2 ^ (1157 : Nat) % 66347009 = 6431534 := append_residue h1156 rfl
  have h2314 : 2 ^ (2314 : Nat) % 66347009 = 56056034 := double_residue h1157
  have h4628 : 2 ^ (4628 : Nat) % 66347009 = 9132681 := double_residue h2314
  have h9256 : 2 ^ (9256 : Nat) % 66347009 = 42028726 := double_residue h4628
  have h18512 : 2 ^ (18512 : Nat) % 66347009 = 64760300 := double_residue h9256
  have h37024 : 2 ^ (37024 : Nat) % 66347009 = 41847167 := double_residue h18512
  have h74048 : 2 ^ (74048 : Nat) % 66347009 = 5090847 := double_residue h37024
  have h148096 : 2 ^ (148096 : Nat) % 66347009 = 55480802 := double_residue h74048
  have h296192 : 2 ^ (296192 : Nat) % 66347009 = 66347008 := double_residue h148096
  exact h296192

private theorem residue_101 : 2 ^ (336128 : Nat) % 12100609 = 12100608 := by
  have h1 : 2 ^ (1 : Nat) % 12100609 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 12100609 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 12100609 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 12100609 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 12100609 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 12100609 = 1048576 := double_residue h10
  have h40 : 2 ^ (40 : Nat) % 12100609 = 1891600 := double_residue h20
  have h41 : 2 ^ (41 : Nat) % 12100609 = 3783200 := append_residue h40 rfl
  have h82 : 2 ^ (82 : Nat) % 12100609 = 1914800 := double_residue h41
  have h164 : 2 ^ (164 : Nat) % 12100609 = 10814827 := double_residue h82
  have h328 : 2 ^ (328 : Nat) % 12100609 = 1747508 := double_residue h164
  have h656 : 2 ^ (656 : Nat) % 12100609 = 1919170 := double_residue h328
  have h1312 : 2 ^ (1312 : Nat) % 12100609 = 5920262 := double_residue h656
  have h1313 : 2 ^ (1313 : Nat) % 12100609 = 11840524 := append_residue h1312 rfl
  have h2626 : 2 ^ (2626 : Nat) % 12100609 = 1802915 := double_residue h1313
  have h5252 : 2 ^ (5252 : Nat) % 12100609 = 605818 := double_residue h2626
  have h10504 : 2 ^ (10504 : Nat) % 12100609 = 3978154 := double_residue h5252
  have h21008 : 2 ^ (21008 : Nat) % 12100609 = 370720 := double_residue h10504
  have h42016 : 2 ^ (42016 : Nat) % 12100609 = 6701987 := double_residue h21008
  have h84032 : 2 ^ (84032 : Nat) % 12100609 = 4082190 := double_residue h42016
  have h168064 : 2 ^ (168064 : Nat) % 12100609 = 6216013 := double_residue h84032
  have h336128 : 2 ^ (336128 : Nat) % 12100609 = 12100608 := double_residue h168064
  exact h336128

private theorem residue_107 : 2 ^ (356096 : Nat) % 12686988289 = 12686988288 := by
  have h1 : 2 ^ (1 : Nat) % 12686988289 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 12686988289 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 12686988289 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 12686988289 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 12686988289 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 12686988289 = 1048576 := double_residue h10
  have h21 : 2 ^ (21 : Nat) % 12686988289 = 2097152 := append_residue h20 rfl
  have h42 : 2 ^ (42 : Nat) % 12686988289 = 8348563110 := double_residue h21
  have h43 : 2 ^ (43 : Nat) % 12686988289 = 4010137931 := append_residue h42 rfl
  have h86 : 2 ^ (86 : Nat) % 12686988289 = 8179514877 := double_residue h43
  have h172 : 2 ^ (172 : Nat) % 12686988289 = 8947093584 := double_residue h86
  have h173 : 2 ^ (173 : Nat) % 12686988289 = 5207198879 := append_residue h172 rfl
  have h346 : 2 ^ (346 : Nat) % 12686988289 = 293634134 := double_residue h173
  have h347 : 2 ^ (347 : Nat) % 12686988289 = 587268268 := append_residue h346 rfl
  have h694 : 2 ^ (694 : Nat) % 12686988289 = 2801398727 := double_residue h347
  have h695 : 2 ^ (695 : Nat) % 12686988289 = 5602797454 := append_residue h694 rfl
  have h1390 : 2 ^ (1390 : Nat) % 12686988289 = 4518197180 := double_residue h695
  have h1391 : 2 ^ (1391 : Nat) % 12686988289 = 9036394360 := append_residue h1390 rfl
  have h2782 : 2 ^ (2782 : Nat) % 12686988289 = 5956005354 := double_residue h1391
  have h5564 : 2 ^ (5564 : Nat) % 12686988289 = 9259362155 := double_residue h2782
  have h11128 : 2 ^ (11128 : Nat) % 12686988289 = 10437397442 := double_residue h5564
  have h22256 : 2 ^ (22256 : Nat) % 12686988289 = 450324480 := double_residue h11128
  have h44512 : 2 ^ (44512 : Nat) % 12686988289 = 5171950971 := double_residue h22256
  have h89024 : 2 ^ (89024 : Nat) % 12686988289 = 7697994679 := double_residue h44512
  have h178048 : 2 ^ (178048 : Nat) % 12686988289 = 196580696 := double_residue h89024
  have h356096 : 2 ^ (356096 : Nat) % 12686988289 = 12686988288 := double_residue h178048
  exact h356096

private theorem residue_127 : 2 ^ (32512 : Nat) % 451526657 = 451526656 := by
  have h1 : 2 ^ (1 : Nat) % 451526657 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 451526657 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 451526657 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 451526657 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 451526657 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 451526657 = 16384 := double_residue h7
  have h15 : 2 ^ (15 : Nat) % 451526657 = 32768 := append_residue h14 rfl
  have h30 : 2 ^ (30 : Nat) % 451526657 = 170688510 := double_residue h15
  have h31 : 2 ^ (31 : Nat) % 451526657 = 341377020 := append_residue h30 rfl
  have h62 : 2 ^ (62 : Nat) % 451526657 = 434797445 := double_residue h31
  have h63 : 2 ^ (63 : Nat) % 451526657 = 418068233 := append_residue h62 rfl
  have h126 : 2 ^ (126 : Nat) % 451526657 = 159603589 := double_residue h63
  have h127 : 2 ^ (127 : Nat) % 451526657 = 319207178 := append_residue h126 rfl
  have h254 : 2 ^ (254 : Nat) % 451526657 = 363753770 := double_residue h127
  have h508 : 2 ^ (508 : Nat) % 451526657 = 24796925 := double_residue h254
  have h1016 : 2 ^ (1016 : Nat) % 451526657 = 294059653 := double_residue h508
  have h2032 : 2 ^ (2032 : Nat) % 451526657 = 63586816 := double_residue h1016
  have h4064 : 2 ^ (4064 : Nat) % 451526657 = 122739898 := double_residue h2032
  have h8128 : 2 ^ (8128 : Nat) % 451526657 = 404429828 := double_residue h4064
  have h16256 : 2 ^ (16256 : Nat) % 451526657 = 145142451 := double_residue h8128
  have h32512 : 2 ^ (32512 : Nat) % 451526657 = 451526656 := double_residue h16256
  exact h32512

private theorem residue_131 : 2 ^ (435968 : Nat) % 15694849 = 15694848 := by
  have h1 : 2 ^ (1 : Nat) % 15694849 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 15694849 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 15694849 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 15694849 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 15694849 = 4096 := double_residue h6
  have h13 : 2 ^ (13 : Nat) % 15694849 = 8192 := append_residue h12 rfl
  have h26 : 2 ^ (26 : Nat) % 15694849 = 4329468 := double_residue h13
  have h52 : 2 ^ (52 : Nat) % 15694849 = 13476569 := double_residue h26
  have h53 : 2 ^ (53 : Nat) % 15694849 = 11258289 := append_residue h52 rfl
  have h106 : 2 ^ (106 : Nat) % 15694849 = 13249059 := double_residue h53
  have h212 : 2 ^ (212 : Nat) % 15694849 = 1060787 := double_residue h106
  have h424 : 2 ^ (424 : Nat) % 15694849 = 11165465 := double_residue h212
  have h425 : 2 ^ (425 : Nat) % 15694849 = 6636081 := append_residue h424 rfl
  have h850 : 2 ^ (850 : Nat) % 15694849 = 6328572 := double_residue h425
  have h851 : 2 ^ (851 : Nat) % 15694849 = 12657144 := append_residue h850 rfl
  have h1702 : 2 ^ (1702 : Nat) % 15694849 = 6451116 := double_residue h851
  have h1703 : 2 ^ (1703 : Nat) % 15694849 = 12902232 := append_residue h1702 rfl
  have h3406 : 2 ^ (3406 : Nat) % 15694849 = 2019985 := double_residue h1703
  have h6812 : 2 ^ (6812 : Nat) % 15694849 = 8252054 := double_residue h3406
  have h13624 : 2 ^ (13624 : Nat) % 15694849 = 8138639 := double_residue h6812
  have h27248 : 2 ^ (27248 : Nat) % 15694849 = 2692151 := double_residue h13624
  have h54496 : 2 ^ (54496 : Nat) % 15694849 = 15466487 := double_residue h27248
  have h108992 : 2 ^ (108992 : Nat) % 15694849 = 10914666 := double_residue h54496
  have h217984 : 2 ^ (217984 : Nat) % 15694849 = 3159540 := double_residue h108992
  have h435968 : 2 ^ (435968 : Nat) % 15694849 = 15694848 := double_residue h217984
  exact h435968

private theorem residue_137 : 2 ^ (455936 : Nat) % 3647489 = 3647488 := by
  have h1 : 2 ^ (1 : Nat) % 3647489 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 3647489 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 3647489 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 3647489 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 3647489 = 4096 := double_residue h6
  have h13 : 2 ^ (13 : Nat) % 3647489 = 8192 := append_residue h12 rfl
  have h26 : 2 ^ (26 : Nat) % 3647489 = 1454062 := double_residue h13
  have h27 : 2 ^ (27 : Nat) % 3647489 = 2908124 := append_residue h26 rfl
  have h54 : 2 ^ (54 : Nat) % 3647489 = 484328 := double_residue h27
  have h55 : 2 ^ (55 : Nat) % 3647489 = 968656 := append_residue h54 rfl
  have h110 : 2 ^ (110 : Nat) % 3647489 = 3433509 := double_residue h55
  have h111 : 2 ^ (111 : Nat) % 3647489 = 3219529 := append_residue h110 rfl
  have h222 : 2 ^ (222 : Nat) % 3647489 = 2043932 := double_residue h111
  have h444 : 2 ^ (444 : Nat) % 3647489 = 2846985 := double_residue h222
  have h445 : 2 ^ (445 : Nat) % 3647489 = 2046481 := append_residue h444 rfl
  have h890 : 2 ^ (890 : Nat) % 3647489 = 1138671 := double_residue h445
  have h1780 : 2 ^ (1780 : Nat) % 3647489 = 2378900 := double_residue h890
  have h1781 : 2 ^ (1781 : Nat) % 3647489 = 1110311 := append_residue h1780 rfl
  have h3562 : 2 ^ (3562 : Nat) % 3647489 = 1242034 := double_residue h1781
  have h7124 : 2 ^ (7124 : Nat) % 3647489 = 1344430 := double_residue h3562
  have h14248 : 2 ^ (14248 : Nat) % 3647489 = 735884 := double_residue h7124
  have h28496 : 2 ^ (28496 : Nat) % 3647489 = 807071 := double_residue h14248
  have h56992 : 2 ^ (56992 : Nat) % 3647489 = 2308399 := double_residue h28496
  have h113984 : 2 ^ (113984 : Nat) % 3647489 = 1723365 := double_residue h56992
  have h227968 : 2 ^ (227968 : Nat) % 3647489 = 767530 := double_residue h113984
  have h455936 : 2 ^ (455936 : Nat) % 3647489 = 3647488 := double_residue h227968
  exact h455936

private theorem residue_139 : 2 ^ (35584 : Nat) % 6120449 = 6120448 := by
  have h1 : 2 ^ (1 : Nat) % 6120449 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 6120449 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 6120449 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 6120449 = 256 := double_residue h4
  have h16 : 2 ^ (16 : Nat) % 6120449 = 65536 := double_residue h8
  have h17 : 2 ^ (17 : Nat) % 6120449 = 131072 := append_residue h16 rfl
  have h34 : 2 ^ (34 : Nat) % 6120449 = 5889290 := double_residue h17
  have h68 : 2 ^ (68 : Nat) % 6120449 = 2963511 := double_residue h34
  have h69 : 2 ^ (69 : Nat) % 6120449 = 5927022 := append_residue h68 rfl
  have h138 : 2 ^ (138 : Nat) % 6120449 = 5820041 := double_residue h69
  have h139 : 2 ^ (139 : Nat) % 6120449 = 5519633 := append_residue h138 rfl
  have h278 : 2 ^ (278 : Nat) % 6120449 = 1904285 := double_residue h139
  have h556 : 2 ^ (556 : Nat) % 6120449 = 2653664 := double_residue h278
  have h1112 : 2 ^ (1112 : Nat) % 6120449 = 1064354 := double_residue h556
  have h2224 : 2 ^ (2224 : Nat) % 6120449 = 3291008 := double_residue h1112
  have h4448 : 2 ^ (4448 : Nat) % 6120449 = 5467011 := double_residue h2224
  have h8896 : 2 ^ (8896 : Nat) % 6120449 = 336257 := double_residue h4448
  have h17792 : 2 ^ (17792 : Nat) % 6120449 = 5715672 := double_residue h8896
  have h35584 : 2 ^ (35584 : Nat) % 6120449 = 6120448 := double_residue h17792
  exact h35584

private theorem residue_149 : 2 ^ (38144 : Nat) % 49060965377 = 49060965376 := by
  have h1 : 2 ^ (1 : Nat) % 49060965377 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 49060965377 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 49060965377 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 49060965377 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 49060965377 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 49060965377 = 262144 := double_residue h9
  have h36 : 2 ^ (36 : Nat) % 49060965377 = 19658511359 := double_residue h18
  have h37 : 2 ^ (37 : Nat) % 49060965377 = 39317022718 := append_residue h36 rfl
  have h74 : 2 ^ (74 : Nat) % 49060965377 = 2431790743 := double_residue h37
  have h148 : 2 ^ (148 : Nat) % 49060965377 = 23922953682 := double_residue h74
  have h149 : 2 ^ (149 : Nat) % 49060965377 = 47845907364 := append_residue h148 rfl
  have h298 : 2 ^ (298 : Nat) % 49060965377 = 2750339340 := double_residue h149
  have h596 : 2 ^ (596 : Nat) % 49060965377 = 3856402239 := double_residue h298
  have h1192 : 2 ^ (1192 : Nat) % 49060965377 = 10414581994 := double_residue h596
  have h2384 : 2 ^ (2384 : Nat) % 49060965377 = 20070847833 := double_residue h1192
  have h4768 : 2 ^ (4768 : Nat) % 49060965377 = 7562271299 := double_residue h2384
  have h9536 : 2 ^ (9536 : Nat) % 49060965377 = 37132294811 := double_residue h4768
  have h19072 : 2 ^ (19072 : Nat) % 49060965377 = 30027657040 := double_residue h9536
  have h38144 : 2 ^ (38144 : Nat) % 49060965377 = 49060965376 := double_residue h19072
  exact h38144

private theorem residue_163 : 2 ^ (41728 : Nat) % 377721857 = 377721856 := by
  have h1 : 2 ^ (1 : Nat) % 377721857 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 377721857 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 377721857 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 377721857 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 377721857 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 377721857 = 1048576 := double_residue h10
  have h40 : 2 ^ (40 : Nat) % 377721857 = 341023906 := double_residue h20
  have h80 : 2 ^ (80 : Nat) % 377721857 = 277882319 := double_residue h40
  have h81 : 2 ^ (81 : Nat) % 377721857 = 178042781 := append_residue h80 rfl
  have h162 : 2 ^ (162 : Nat) % 377721857 = 13893983 := double_residue h81
  have h163 : 2 ^ (163 : Nat) % 377721857 = 27787966 := append_residue h162 rfl
  have h326 : 2 ^ (326 : Nat) % 377721857 = 305701768 := double_residue h163
  have h652 : 2 ^ (652 : Nat) % 377721857 = 59482213 := double_residue h326
  have h1304 : 2 ^ (1304 : Nat) % 377721857 = 186315231 := double_residue h652
  have h2608 : 2 ^ (2608 : Nat) % 377721857 = 285152350 := double_residue h1304
  have h5216 : 2 ^ (5216 : Nat) % 377721857 = 373154664 := double_residue h2608
  have h10432 : 2 ^ (10432 : Nat) % 377721857 = 317790138 := double_residue h5216
  have h20864 : 2 ^ (20864 : Nat) % 377721857 = 167578267 := double_residue h10432
  have h41728 : 2 ^ (41728 : Nat) % 377721857 = 377721856 := double_residue h20864
  exact h41728

private theorem residue_173 : 2 ^ (44288 : Nat) % 35430401 = 35430400 := by
  have h1 : 2 ^ (1 : Nat) % 35430401 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 35430401 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 35430401 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 35430401 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 35430401 = 1024 := double_residue h5
  have h20 : 2 ^ (20 : Nat) % 35430401 = 1048576 := double_residue h10
  have h21 : 2 ^ (21 : Nat) % 35430401 = 2097152 := append_residue h20 rfl
  have h42 : 2 ^ (42 : Nat) % 35430401 = 35404573 := double_residue h21
  have h43 : 2 ^ (43 : Nat) % 35430401 = 35378745 := append_residue h42 rfl
  have h86 : 2 ^ (86 : Nat) % 35430401 = 11062261 := double_residue h43
  have h172 : 2 ^ (172 : Nat) % 35430401 = 24962206 := double_residue h86
  have h173 : 2 ^ (173 : Nat) % 35430401 = 14494011 := append_residue h172 rfl
  have h346 : 2 ^ (346 : Nat) % 35430401 = 11991653 := double_residue h173
  have h692 : 2 ^ (692 : Nat) % 35430401 = 2932155 := double_residue h346
  have h1384 : 2 ^ (1384 : Nat) % 35430401 = 27267766 := double_residue h692
  have h2768 : 2 ^ (2768 : Nat) % 35430401 = 4973076 := double_residue h1384
  have h5536 : 2 ^ (5536 : Nat) % 35430401 = 2091746 := double_residue h2768
  have h11072 : 2 ^ (11072 : Nat) % 35430401 = 30248224 := double_residue h5536
  have h22144 : 2 ^ (22144 : Nat) % 35430401 = 25426166 := double_residue h11072
  have h44288 : 2 ^ (44288 : Nat) % 35430401 = 35430400 := double_residue h22144
  exact h44288

private theorem residue_191 : 2 ^ (635648 : Nat) % 61022209 = 61022208 := by
  have h1 : 2 ^ (1 : Nat) % 61022209 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 61022209 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 61022209 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 61022209 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 61022209 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 61022209 = 262144 := double_residue h9
  have h19 : 2 ^ (19 : Nat) % 61022209 = 524288 := append_residue h18 rfl
  have h38 : 2 ^ (38 : Nat) % 61022209 = 33877608 := double_residue h19
  have h76 : 2 ^ (76 : Nat) % 61022209 = 41815644 := double_residue h38
  have h77 : 2 ^ (77 : Nat) % 61022209 = 22609079 := append_residue h76 rfl
  have h154 : 2 ^ (154 : Nat) % 61022209 = 40032504 := double_residue h77
  have h155 : 2 ^ (155 : Nat) % 61022209 = 19042799 := append_residue h154 rfl
  have h310 : 2 ^ (310 : Nat) % 61022209 = 55439361 := double_residue h155
  have h620 : 2 ^ (620 : Nat) % 61022209 = 144592 := double_residue h310
  have h1240 : 2 ^ (1240 : Nat) % 61022209 = 37250986 := double_residue h620
  have h1241 : 2 ^ (1241 : Nat) % 61022209 = 13479763 := append_residue h1240 rfl
  have h2482 : 2 ^ (2482 : Nat) % 61022209 = 9463139 := double_residue h1241
  have h2483 : 2 ^ (2483 : Nat) % 61022209 = 18926278 := append_residue h2482 rfl
  have h4966 : 2 ^ (4966 : Nat) % 61022209 = 31792953 := double_residue h2483
  have h9932 : 2 ^ (9932 : Nat) % 61022209 = 36321866 := double_residue h4966
  have h19864 : 2 ^ (19864 : Nat) % 61022209 = 3226032 := double_residue h9932
  have h39728 : 2 ^ (39728 : Nat) % 61022209 = 5742283 := double_residue h19864
  have h79456 : 2 ^ (79456 : Nat) % 61022209 = 36263476 := double_residue h39728
  have h158912 : 2 ^ (158912 : Nat) % 61022209 = 42632747 := double_residue h79456
  have h317824 : 2 ^ (317824 : Nat) % 61022209 = 45035334 := double_residue h158912
  have h635648 : 2 ^ (635648 : Nat) % 61022209 = 61022208 := double_residue h317824
  exact h635648

private theorem residue_193 : 2 ^ (642304 : Nat) % 634596353 = 634596352 := by
  have h1 : 2 ^ (1 : Nat) % 634596353 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 634596353 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 634596353 = 16 := double_residue h2
  have h8 : 2 ^ (8 : Nat) % 634596353 = 256 := double_residue h4
  have h9 : 2 ^ (9 : Nat) % 634596353 = 512 := append_residue h8 rfl
  have h18 : 2 ^ (18 : Nat) % 634596353 = 262144 := double_residue h9
  have h19 : 2 ^ (19 : Nat) % 634596353 = 524288 := append_residue h18 rfl
  have h38 : 2 ^ (38 : Nat) % 634596353 = 97686095 := double_residue h19
  have h39 : 2 ^ (39 : Nat) % 634596353 = 195372190 := append_residue h38 rfl
  have h78 : 2 ^ (78 : Nat) % 634596353 = 375947457 := double_residue h39
  have h156 : 2 ^ (156 : Nat) % 634596353 = 429553277 := double_residue h78
  have h312 : 2 ^ (312 : Nat) % 634596353 = 360451833 := double_residue h156
  have h313 : 2 ^ (313 : Nat) % 634596353 = 86307313 := append_residue h312 rfl
  have h626 : 2 ^ (626 : Nat) % 634596353 = 633708787 := double_residue h313
  have h627 : 2 ^ (627 : Nat) % 634596353 = 632821221 := append_residue h626 rfl
  have h1254 : 2 ^ (1254 : Nat) % 634596353 = 322724779 := double_residue h627
  have h2508 : 2 ^ (2508 : Nat) % 634596353 = 46879306 := double_residue h1254
  have h2509 : 2 ^ (2509 : Nat) % 634596353 = 93758612 := append_residue h2508 rfl
  have h5018 : 2 ^ (5018 : Nat) % 634596353 = 515236521 := double_residue h2509
  have h10036 : 2 ^ (10036 : Nat) % 634596353 = 141885040 := double_residue h5018
  have h20072 : 2 ^ (20072 : Nat) % 634596353 = 375350947 := double_residue h10036
  have h40144 : 2 ^ (40144 : Nat) % 634596353 = 439842661 := double_residue h20072
  have h80288 : 2 ^ (80288 : Nat) % 634596353 = 234887058 := double_residue h40144
  have h160576 : 2 ^ (160576 : Nat) % 634596353 = 608979235 := double_residue h80288
  have h321152 : 2 ^ (321152 : Nat) % 634596353 = 11392271 := double_residue h160576
  have h642304 : 2 ^ (642304 : Nat) % 634596353 = 634596352 := double_residue h321152
  exact h642304

private theorem residue_199 : 2 ^ (50944 : Nat) % 6945297409 = 6945297408 := by
  have h1 : 2 ^ (1 : Nat) % 6945297409 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 6945297409 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 6945297409 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 6945297409 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 6945297409 = 4096 := double_residue h6
  have h24 : 2 ^ (24 : Nat) % 6945297409 = 16777216 := double_residue h12
  have h48 : 2 ^ (48 : Nat) % 6945297409 = 2908616113 := double_residue h24
  have h49 : 2 ^ (49 : Nat) % 6945297409 = 5817232226 := append_residue h48 rfl
  have h98 : 2 ^ (98 : Nat) % 6945297409 = 4419839986 := double_residue h49
  have h99 : 2 ^ (99 : Nat) % 6945297409 = 1894382563 := append_residue h98 rfl
  have h198 : 2 ^ (198 : Nat) % 6945297409 = 6502045625 := double_residue h99
  have h199 : 2 ^ (199 : Nat) % 6945297409 = 6058793841 := append_residue h198 rfl
  have h398 : 2 ^ (398 : Nat) % 6945297409 = 4122089720 := double_residue h199
  have h796 : 2 ^ (796 : Nat) % 6945297409 = 5705547201 := double_residue h398
  have h1592 : 2 ^ (1592 : Nat) % 6945297409 = 6367915675 := double_residue h796
  have h3184 : 2 ^ (3184 : Nat) % 6945297409 = 2802326332 := double_residue h1592
  have h6368 : 2 ^ (6368 : Nat) % 6945297409 = 2217811347 := double_residue h3184
  have h12736 : 2 ^ (12736 : Nat) % 6945297409 = 778630315 := double_residue h6368
  have h25472 : 2 ^ (25472 : Nat) % 6945297409 = 2580577267 := double_residue h12736
  have h50944 : 2 ^ (50944 : Nat) % 6945297409 = 6945297408 := double_residue h25472
  exact h50944

private theorem residue_223 : 2 ^ (57088 : Nat) % 228353 = 228352 := by
  have h1 : 2 ^ (1 : Nat) % 228353 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 228353 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 228353 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 228353 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 228353 = 4096 := double_residue h6
  have h13 : 2 ^ (13 : Nat) % 228353 = 8192 := append_residue h12 rfl
  have h26 : 2 ^ (26 : Nat) % 228353 = 201435 := double_residue h13
  have h27 : 2 ^ (27 : Nat) % 228353 = 174517 := append_residue h26 rfl
  have h54 : 2 ^ (54 : Nat) % 228353 = 58620 := double_residue h27
  have h55 : 2 ^ (55 : Nat) % 228353 = 117240 := append_residue h54 rfl
  have h110 : 2 ^ (110 : Nat) % 228353 = 193824 := double_residue h55
  have h111 : 2 ^ (111 : Nat) % 228353 = 159295 := append_residue h110 rfl
  have h222 : 2 ^ (222 : Nat) % 228353 = 83312 := double_residue h111
  have h223 : 2 ^ (223 : Nat) % 228353 = 166624 := append_residue h222 rfl
  have h446 : 2 ^ (446 : Nat) % 228353 = 171283 := double_residue h223
  have h892 : 2 ^ (892 : Nat) % 228353 = 214414 := double_residue h446
  have h1784 : 2 ^ (1784 : Nat) % 228353 = 195671 := double_residue h892
  have h3568 : 2 ^ (3568 : Nat) % 228353 = 106143 := double_residue h1784
  have h7136 : 2 ^ (7136 : Nat) % 228353 = 84488 := double_residue h3568
  have h14272 : 2 ^ (14272 : Nat) % 228353 = 135717 := double_residue h7136
  have h28544 : 2 ^ (28544 : Nat) % 228353 = 151109 := double_residue h14272
  have h57088 : 2 ^ (57088 : Nat) % 228353 = 228352 := double_residue h28544
  exact h57088

private theorem residue_227 : 2 ^ (58112 : Nat) % 2274503681 = 2274503680 := by
  have h1 : 2 ^ (1 : Nat) % 2274503681 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 2274503681 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 2274503681 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 2274503681 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 2274503681 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 2274503681 = 16384 := double_residue h7
  have h28 : 2 ^ (28 : Nat) % 2274503681 = 268435456 := double_residue h14
  have h56 : 2 ^ (56 : Nat) % 2274503681 = 486216637 := double_residue h28
  have h112 : 2 ^ (112 : Nat) % 2274503681 = 537019137 := double_residue h56
  have h113 : 2 ^ (113 : Nat) % 2274503681 = 1074038274 := append_residue h112 rfl
  have h226 : 2 ^ (226 : Nat) % 2274503681 = 1727073876 := double_residue h113
  have h227 : 2 ^ (227 : Nat) % 2274503681 = 1179644071 := append_residue h226 rfl
  have h454 : 2 ^ (454 : Nat) % 2274503681 = 1632759024 := double_residue h227
  have h908 : 2 ^ (908 : Nat) % 2274503681 = 110110844 := double_residue h454
  have h1816 : 2 ^ (1816 : Nat) % 2274503681 = 1428571528 := double_residue h908
  have h3632 : 2 ^ (3632 : Nat) % 2274503681 = 452578870 := double_residue h1816
  have h7264 : 2 ^ (7264 : Nat) % 2274503681 = 2217549530 := double_residue h3632
  have h14528 : 2 ^ (14528 : Nat) % 2274503681 = 989487375 := double_residue h7264
  have h29056 : 2 ^ (29056 : Nat) % 2274503681 = 2061732446 := double_residue h14528
  have h58112 : 2 ^ (58112 : Nat) % 2274503681 = 2274503680 := double_residue h29056
  exact h58112

private theorem residue_229 : 2 ^ (58624 : Nat) % 8441857 = 8441856 := by
  have h1 : 2 ^ (1 : Nat) % 8441857 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 8441857 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 8441857 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 8441857 = 64 := double_residue h3
  have h7 : 2 ^ (7 : Nat) % 8441857 = 128 := append_residue h6 rfl
  have h14 : 2 ^ (14 : Nat) % 8441857 = 16384 := double_residue h7
  have h28 : 2 ^ (28 : Nat) % 8441857 = 6737889 := double_residue h14
  have h56 : 2 ^ (56 : Nat) % 8441857 = 6206587 := double_residue h28
  have h57 : 2 ^ (57 : Nat) % 8441857 = 3971317 := append_residue h56 rfl
  have h114 : 2 ^ (114 : Nat) % 8441857 = 2885808 := double_residue h57
  have h228 : 2 ^ (228 : Nat) % 8441857 = 4324221 := double_residue h114
  have h229 : 2 ^ (229 : Nat) % 8441857 = 206585 := append_residue h228 rfl
  have h458 : 2 ^ (458 : Nat) % 8441857 = 3775090 := double_residue h229
  have h916 : 2 ^ (916 : Nat) % 8441857 = 6334553 := double_residue h458
  have h1832 : 2 ^ (1832 : Nat) % 8441857 = 1017707 := double_residue h916
  have h3664 : 2 ^ (3664 : Nat) % 8441857 = 4544376 := double_residue h1832
  have h7328 : 2 ^ (7328 : Nat) % 8441857 = 4682848 := double_residue h3664
  have h14656 : 2 ^ (14656 : Nat) % 8441857 = 8020198 := double_residue h7328
  have h29312 : 2 ^ (29312 : Nat) % 8441857 = 2362004 := double_residue h14656
  have h58624 : 2 ^ (58624 : Nat) % 8441857 = 8441856 := double_residue h29312
  exact h58624

private theorem residue_233 : 2 ^ (775424 : Nat) % 37220353 = 37220352 := by
  have h1 : 2 ^ (1 : Nat) % 37220353 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 37220353 = 4 := double_residue h1
  have h4 : 2 ^ (4 : Nat) % 37220353 = 16 := double_residue h2
  have h5 : 2 ^ (5 : Nat) % 37220353 = 32 := append_residue h4 rfl
  have h10 : 2 ^ (10 : Nat) % 37220353 = 1024 := double_residue h5
  have h11 : 2 ^ (11 : Nat) % 37220353 = 2048 := append_residue h10 rfl
  have h22 : 2 ^ (22 : Nat) % 37220353 = 4194304 := double_residue h11
  have h23 : 2 ^ (23 : Nat) % 37220353 = 8388608 := append_residue h22 rfl
  have h46 : 2 ^ (46 : Nat) % 37220353 = 19236570 := double_residue h23
  have h47 : 2 ^ (47 : Nat) % 37220353 = 1252787 := append_residue h46 rfl
  have h94 : 2 ^ (94 : Nat) % 37220353 = 4642418 := double_residue h47
  have h188 : 2 ^ (188 : Nat) % 37220353 = 8905957 := double_residue h94
  have h189 : 2 ^ (189 : Nat) % 37220353 = 17811914 := append_residue h188 rfl
  have h378 : 2 ^ (378 : Nat) % 37220353 = 1270458 := double_residue h189
  have h756 : 2 ^ (756 : Nat) % 37220353 = 2921919 := double_residue h378
  have h757 : 2 ^ (757 : Nat) % 37220353 = 5843838 := append_residue h756 rfl
  have h1514 : 2 ^ (1514 : Nat) % 37220353 = 24285684 := double_residue h757
  have h3028 : 2 ^ (3028 : Nat) % 37220353 = 26523149 := double_residue h1514
  have h3029 : 2 ^ (3029 : Nat) % 37220353 = 15825945 := append_residue h3028 rfl
  have h6058 : 2 ^ (6058 : Nat) % 37220353 = 15600841 := double_residue h3029
  have h12116 : 2 ^ (12116 : Nat) % 37220353 = 6758042 := double_residue h6058
  have h24232 : 2 ^ (24232 : Nat) % 37220353 = 9186173 := double_residue h12116
  have h48464 : 2 ^ (48464 : Nat) % 37220353 = 13386447 := double_residue h24232
  have h96928 : 2 ^ (96928 : Nat) % 37220353 = 20409545 := double_residue h48464
  have h193856 : 2 ^ (193856 : Nat) % 37220353 = 30847293 := double_residue h96928
  have h387712 : 2 ^ (387712 : Nat) % 37220353 = 2400116 := double_residue h193856
  have h775424 : 2 ^ (775424 : Nat) % 37220353 = 37220352 := double_residue h387712
  exact h775424

private theorem residue_251 : 2 ^ (835328 : Nat) % 167065601 = 167065600 := by
  have h1 : 2 ^ (1 : Nat) % 167065601 = 2 := rfl
  have h2 : 2 ^ (2 : Nat) % 167065601 = 4 := double_residue h1
  have h3 : 2 ^ (3 : Nat) % 167065601 = 8 := append_residue h2 rfl
  have h6 : 2 ^ (6 : Nat) % 167065601 = 64 := double_residue h3
  have h12 : 2 ^ (12 : Nat) % 167065601 = 4096 := double_residue h6
  have h24 : 2 ^ (24 : Nat) % 167065601 = 16777216 := double_residue h12
  have h25 : 2 ^ (25 : Nat) % 167065601 = 33554432 := append_residue h24 rfl
  have h50 : 2 ^ (50 : Nat) % 167065601 = 48122556 := double_residue h25
  have h100 : 2 ^ (100 : Nat) % 167065601 = 66514833 := double_residue h50
  have h101 : 2 ^ (101 : Nat) % 167065601 = 133029666 := append_residue h100 rfl
  have h202 : 2 ^ (202 : Nat) % 167065601 = 132332554 := double_residue h101
  have h203 : 2 ^ (203 : Nat) % 167065601 = 97599507 := append_residue h202 rfl
  have h406 : 2 ^ (406 : Nat) % 167065601 = 26297544 := double_residue h203
  have h407 : 2 ^ (407 : Nat) % 167065601 = 52595088 := append_residue h406 rfl
  have h814 : 2 ^ (814 : Nat) % 167065601 = 129784318 := double_residue h407
  have h815 : 2 ^ (815 : Nat) % 167065601 = 92503035 := append_residue h814 rfl
  have h1630 : 2 ^ (1630 : Nat) % 167065601 = 90349753 := double_residue h815
  have h1631 : 2 ^ (1631 : Nat) % 167065601 = 13633905 := append_residue h1630 rfl
  have h3262 : 2 ^ (3262 : Nat) % 167065601 = 163514789 := double_residue h1631
  have h3263 : 2 ^ (3263 : Nat) % 167065601 = 159963977 := append_residue h3262 rfl
  have h6526 : 2 ^ (6526 : Nat) % 167065601 = 135135501 := double_residue h3263
  have h13052 : 2 ^ (13052 : Nat) % 167065601 = 90659420 := double_residue h6526
  have h26104 : 2 ^ (26104 : Nat) % 167065601 = 52764976 := double_residue h13052
  have h52208 : 2 ^ (52208 : Nat) % 167065601 = 131846010 := double_residue h26104
  have h104416 : 2 ^ (104416 : Nat) % 167065601 = 104510536 := double_residue h52208
  have h208832 : 2 ^ (208832 : Nat) % 167065601 = 17200273 := double_residue h104416
  have h417664 : 2 ^ (417664 : Nat) % 167065601 = 102284472 := double_residue h208832
  have h835328 : 2 ^ (835328 : Nat) % 167065601 = 167065600 := double_residue h417664
  exact h835328

def certifiedLayers : List Layer := [
  ⟨3, 768, 212780015855109121, rfl, rfl, rfl, residue_3⟩,
  ⟨5, 1280, 272693971663300508935482867377449426442211453531320321, rfl, rfl, rfl, residue_5⟩,
  ⟨7, 1792, 39408279234713721262395113721857, rfl, rfl, rfl, residue_7⟩,
  ⟨11, 2816, 20260487895221056625110711931600897, rfl, rfl, rfl, residue_11⟩,
  ⟨19, 4864, 12451841, rfl, rfl, rfl, residue_19⟩,
  ⟨23, 5888, 159865721861311489, rfl, rfl, rfl, residue_23⟩,
  ⟨29, 7424, 28569335887777793, rfl, rfl, rfl, residue_29⟩,
  ⟨37, 9472, 37889, rfl, rfl, rfl, residue_37⟩,
  ⟨41, 10496, 83969, rfl, rfl, rfl, residue_41⟩,
  ⟨47, 12032, 3074224129, rfl, rfl, rfl, residue_47⟩,
  ⟨53, 176384, 22577153, rfl, rfl, rfl, residue_53⟩,
  ⟨61, 15616, 812033, rfl, rfl, rfl, residue_61⟩,
  ⟨73, 18688, 7640476673, rfl, rfl, rfl, residue_73⟩,
  ⟨79, 20224, 80897, rfl, rfl, rfl, residue_79⟩,
  ⟨83, 276224, 2303708161, rfl, rfl, rfl, residue_83⟩,
  ⟨89, 296192, 66347009, rfl, rfl, rfl, residue_89⟩,
  ⟨101, 336128, 12100609, rfl, rfl, rfl, residue_101⟩,
  ⟨107, 356096, 12686988289, rfl, rfl, rfl, residue_107⟩,
  ⟨127, 32512, 451526657, rfl, rfl, rfl, residue_127⟩,
  ⟨131, 435968, 15694849, rfl, rfl, rfl, residue_131⟩,
  ⟨137, 455936, 3647489, rfl, rfl, rfl, residue_137⟩,
  ⟨139, 35584, 6120449, rfl, rfl, rfl, residue_139⟩,
  ⟨149, 38144, 49060965377, rfl, rfl, rfl, residue_149⟩,
  ⟨163, 41728, 377721857, rfl, rfl, rfl, residue_163⟩,
  ⟨173, 44288, 35430401, rfl, rfl, rfl, residue_173⟩,
  ⟨191, 635648, 61022209, rfl, rfl, rfl, residue_191⟩,
  ⟨193, 642304, 634596353, rfl, rfl, rfl, residue_193⟩,
  ⟨199, 50944, 6945297409, rfl, rfl, rfl, residue_199⟩,
  ⟨223, 57088, 228353, rfl, rfl, rfl, residue_223⟩,
  ⟨227, 58112, 2274503681, rfl, rfl, rfl, residue_227⟩,
  ⟨229, 58624, 8441857, rfl, rfl, rfl, residue_229⟩,
  ⟨233, 775424, 37220353, rfl, rfl, rfl, residue_233⟩,
  ⟨251, 835328, 167065601, rfl, rfl, rfl, residue_251⟩
]

theorem certified_index_list : certifiedLayers.map Layer.index =
    [3, 5, 7, 11, 19, 23, 29, 37, 41, 47, 53, 61, 73, 79, 83, 89, 101, 107, 127, 131, 137, 139, 149, 163, 173, 191, 193, 199, 223, 227, 229, 233, 251] := rfl

theorem every_certified_layer (l : Layer) (_ : l ∈ certifiedLayers) (k : Nat) :
    l.divisor ∣ 2 ^ (l.orderHalf * (2 * k + 1)) + 1 := l.forces k

end Erdos1052.BinaryLayers

#print axioms Erdos1052.BinaryLayers.layer_of_residue
#print axioms Erdos1052.BinaryLayers.Layer.forces
#print axioms Erdos1052.BinaryLayers.certified_index_list
#print axioms Erdos1052.BinaryLayers.every_certified_layer
