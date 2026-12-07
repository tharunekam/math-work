import W854CheckedSlope19
import W854IntervalBudget

/-! The checked block counts come from @tharunekam's accepted slope-19 proof for @Wrosoly's reduction of Khai-Hoan Nguyen-Dang's counterexample. The segmented sieve is due to @tushargupta-hy. -/
namespace W854.OriginalCover

private theorem exact_early1 : Nat.primeCounting 524288 = 43390 :=
  H2TargetRank.pi_from_fc (z := 524288) (k := 15430) (a := 262144)
    (b := 15429) (c := 41589) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary1 W854.SingleRank18.basePrimes

private theorem exact_early2 : Nat.primeCounting 1048576 = 82025 :=
  H2TargetRank.pi_from_fc (z := 1048576) (k := 15430) (a := 524288)
    (b := 15429) (c := 80224) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary2 W854.SingleRank18.basePrimes

private theorem exact_early3 : Nat.primeCounting 1572864 = 119268 :=
  H2TargetRank.pi_from_fc (z := 1572864) (k := 15430) (a := 786432)
    (b := 15429) (c := 117467) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary3 W854.SingleRank18.basePrimes

private theorem exact_early4 : Nat.primeCounting 2097152 = 155611 :=
  H2TargetRank.pi_from_fc (z := 2097152) (k := 15430) (a := 1048576)
    (b := 15429) (c := 153810) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary4 W854.SingleRank18.basePrimes

private theorem exact_early5 : Nat.primeCounting 2621440 = 191308 :=
  H2TargetRank.pi_from_fc (z := 2621440) (k := 15430) (a := 1310720)
    (b := 15429) (c := 189507) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary5 W854.SingleRank18.basePrimes

private theorem exact_early6 : Nat.primeCounting 3145728 = 226549 :=
  H2TargetRank.pi_from_fc (z := 3145728) (k := 15430) (a := 1572864)
    (b := 15429) (c := 224748) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary6 W854.SingleRank18.basePrimes

private theorem exact_early7 : Nat.primeCounting 3670016 = 261378 :=
  H2TargetRank.pi_from_fc (z := 3670016) (k := 15430) (a := 1835008)
    (b := 15429) (c := 259577) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary7 W854.SingleRank18.basePrimes

private theorem exact_early8 : Nat.primeCounting 4194304 = 295947 :=
  H2TargetRank.pi_from_fc (z := 4194304) (k := 15430) (a := 2097152)
    (b := 15429) (c := 294146) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary8 W854.SingleRank18.basePrimes

private theorem exact_early9 : Nat.primeCounting 4718592 = 330177 :=
  H2TargetRank.pi_from_fc (z := 4718592) (k := 15430) (a := 2359296)
    (b := 15429) (c := 328376) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary9 W854.SingleRank18.basePrimes

private theorem exact_early10 : Nat.primeCounting 5242880 = 364195 :=
  H2TargetRank.pi_from_fc (z := 5242880) (k := 15430) (a := 2621440)
    (b := 15429) (c := 362394) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary10 W854.SingleRank18.basePrimes

private theorem exact_early11 : Nat.primeCounting 5767168 = 397906 :=
  H2TargetRank.pi_from_fc (z := 5767168) (k := 15430) (a := 2883584)
    (b := 15429) (c := 396105) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary11 W854.SingleRank18.basePrimes

private theorem exact_early12 : Nat.primeCounting 6291456 = 431502 :=
  H2TargetRank.pi_from_fc (z := 6291456) (k := 15430) (a := 3145728)
    (b := 15429) (c := 429701) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary12 W854.SingleRank18.basePrimes

private theorem exact_early13 : Nat.primeCounting 6815744 = 464881 :=
  H2TargetRank.pi_from_fc (z := 6815744) (k := 15430) (a := 3407872)
    (b := 15429) (c := 463080) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary13 W854.SingleRank18.basePrimes

private theorem exact_early14 : Nat.primeCounting 7340032 = 498177 :=
  H2TargetRank.pi_from_fc (z := 7340032) (k := 15430) (a := 3670016)
    (b := 15429) (c := 496376) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary14 W854.SingleRank18.basePrimes

private theorem exact_early15 : Nat.primeCounting 7864320 = 531252 :=
  H2TargetRank.pi_from_fc (z := 7864320) (k := 15430) (a := 3932160)
    (b := 15429) (c := 529451) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary15 W854.SingleRank18.basePrimes

private theorem exact_early16 : Nat.primeCounting 8388608 = 564163 :=
  H2TargetRank.pi_from_fc (z := 8388608) (k := 15430) (a := 4194304)
    (b := 15429) (c := 562362) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary16 W854.SingleRank18.basePrimes

private theorem exact_early17 : Nat.primeCounting 8912896 = 597016 :=
  H2TargetRank.pi_from_fc (z := 8912896) (k := 15430) (a := 4456448)
    (b := 15429) (c := 595215) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary17 W854.SingleRank18.basePrimes

private theorem exact_early19 : Nat.primeCounting 9961472 = 662226 :=
  H2TargetRank.pi_from_fc (z := 9961472) (k := 15430) (a := 4980736)
    (b := 15429) (c := 660425) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary19 W854.SingleRank18.basePrimes

private theorem exact_early21 : Nat.primeCounting 11010048 = 727128 :=
  H2TargetRank.pi_from_fc (z := 11010048) (k := 15430) (a := 5505024)
    (b := 15429) (c := 725327) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary21 W854.SingleRank18.basePrimes

private theorem exact_early23 : Nat.primeCounting 12058624 = 791652 :=
  H2TargetRank.pi_from_fc (z := 12058624) (k := 15430) (a := 6029312)
    (b := 15429) (c := 789851) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary23 W854.SingleRank18.basePrimes

private theorem exact_early25 : Nat.primeCounting 13107200 = 855732 :=
  H2TargetRank.pi_from_fc (z := 13107200) (k := 15430) (a := 6553600)
    (b := 15429) (c := 853931) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary25 W854.SingleRank18.basePrimes

private theorem exact_early27 : Nat.primeCounting 14155776 = 919552 :=
  H2TargetRank.pi_from_fc (z := 14155776) (k := 15430) (a := 7077888)
    (b := 15429) (c := 917751) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary27 W854.SingleRank18.basePrimes

private theorem exact_early29 : Nat.primeCounting 15204352 = 983029 :=
  H2TargetRank.pi_from_fc (z := 15204352) (k := 15430) (a := 7602176)
    (b := 15429) (c := 981228) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary29 W854.SingleRank18.basePrimes

private theorem exact_early32 : Nat.primeCounting 16777216 = 1077871 :=
  H2TargetRank.pi_from_fc (z := 16777216) (k := 15430) (a := 8388608)
    (b := 15429) (c := 1076070) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary32 W854.SingleRank18.basePrimes

private theorem exact_early35 : Nat.primeCounting 18350080 = 1172267 :=
  H2TargetRank.pi_from_fc (z := 18350080) (k := 15430) (a := 9175040)
    (b := 15429) (c := 1170466) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary35 W854.SingleRank18.basePrimes

private theorem exact_early38 : Nat.primeCounting 19922944 = 1266011 :=
  H2TargetRank.pi_from_fc (z := 19922944) (k := 15430) (a := 9961472)
    (b := 15429) (c := 1264210) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary38 W854.SingleRank18.basePrimes

private theorem exact_early42 : Nat.primeCounting 22020096 = 1390439 :=
  H2TargetRank.pi_from_fc (z := 22020096) (k := 15430) (a := 11010048)
    (b := 15429) (c := 1388638) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary42 W854.SingleRank18.basePrimes

private theorem exact_early46 : Nat.primeCounting 24117248 = 1514022 :=
  H2TargetRank.pi_from_fc (z := 24117248) (k := 15430) (a := 12058624)
    (b := 15429) (c := 1512221) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary46 W854.SingleRank18.basePrimes

private theorem exact_early51 : Nat.primeCounting 26738688 = 1667776 :=
  H2TargetRank.pi_from_fc (z := 26738688) (k := 15430) (a := 13369344)
    (b := 15429) (c := 1665975) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary51 W854.SingleRank18.basePrimes

private theorem exact_early57 : Nat.primeCounting 29884416 = 1851080 :=
  H2TargetRank.pi_from_fc (z := 29884416) (k := 15430) (a := 14942208)
    (b := 15429) (c := 1849279) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary57 W854.SingleRank18.basePrimes

private theorem exact_early63 : Nat.primeCounting 33030144 = 2033399 :=
  H2TargetRank.pi_from_fc (z := 33030144) (k := 15430) (a := 16515072)
    (b := 15429) (c := 2031598) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary63 W854.SingleRank18.basePrimes

private theorem exact_early70 : Nat.primeCounting 36700160 = 2244481 :=
  H2TargetRank.pi_from_fc (z := 36700160) (k := 15430) (a := 18350080)
    (b := 15429) (c := 2242680) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary70 W854.SingleRank18.basePrimes

private theorem exact_early79 : Nat.primeCounting 41418752 = 2514594 :=
  H2TargetRank.pi_from_fc (z := 41418752) (k := 15430) (a := 20709376)
    (b := 15429) (c := 2512793) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary79 W854.SingleRank18.basePrimes

private theorem exact_early89 : Nat.primeCounting 46661632 = 2812509 :=
  H2TargetRank.pi_from_fc (z := 46661632) (k := 15430) (a := 23330816)
    (b := 15429) (c := 2810708) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary89 W854.SingleRank18.basePrimes

private theorem exact_early101 : Nat.primeCounting 52953088 = 3167411 :=
  H2TargetRank.pi_from_fc (z := 52953088) (k := 15430) (a := 26476544)
    (b := 15429) (c := 3165610) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary101 W854.SingleRank18.basePrimes

private theorem exact_early115 : Nat.primeCounting 60293120 = 3578436 :=
  H2TargetRank.pi_from_fc (z := 60293120) (k := 15430) (a := 30146560)
    (b := 15429) (c := 3576635) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary115 W854.SingleRank18.basePrimes

private theorem exact_early132 : Nat.primeCounting 69206016 = 4074043 :=
  H2TargetRank.pi_from_fc (z := 69206016) (k := 15430) (a := 34603008)
    (b := 15429) (c := 4072242) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary132 W854.SingleRank18.basePrimes

private theorem exact_early153 : Nat.primeCounting 80216064 = 4681194 :=
  H2TargetRank.pi_from_fc (z := 80216064) (k := 15430) (a := 40108032)
    (b := 15429) (c := 4679393) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary153 W854.SingleRank18.basePrimes

private theorem exact_early178 : Nat.primeCounting 93323264 = 5398244 :=
  H2TargetRank.pi_from_fc (z := 93323264) (k := 15430) (a := 46661632)
    (b := 15429) (c := 5396443) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary178 W854.SingleRank18.basePrimes

private theorem exact_early209 : Nat.primeCounting 109576192 = 6280393 :=
  H2TargetRank.pi_from_fc (z := 109576192) (k := 15430) (a := 54788096)
    (b := 15429) (c := 6278592) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary209 W854.SingleRank18.basePrimes

private theorem exact_early247 : Nat.primeCounting 129499136 = 7351476 :=
  H2TargetRank.pi_from_fc (z := 129499136) (k := 15430) (a := 64749568)
    (b := 15429) (c := 7349675) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary247 W854.SingleRank18.basePrimes

private theorem exact_early295 : Nat.primeCounting 154664960 = 8691858 :=
  H2TargetRank.pi_from_fc (z := 154664960) (k := 15430) (a := 77332480)
    (b := 15429) (c := 8690057) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary295 W854.SingleRank18.basePrimes

private theorem exact_early356 : Nat.primeCounting 186646528 = 10379489 :=
  H2TargetRank.pi_from_fc (z := 186646528) (k := 15430) (a := 93323264)
    (b := 15429) (c := 10377688) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary356 W854.SingleRank18.basePrimes

private theorem exact_early433 : Nat.primeCounting 227016704 = 12487631 :=
  H2TargetRank.pi_from_fc (z := 227016704) (k := 15430) (a := 113508352)
    (b := 15429) (c := 12485830) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary433 W854.SingleRank18.basePrimes

private theorem exact_late79 : Nat.primeCounting 279445504 = 15197457 :=
  H2TargetRank.pi_from_fc (z := 279445504) (k := 24299) (a := 139722752)
    (b := 24298) (c := 15194758) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary79 W854.LastRank19.basePrimes

private theorem exact_late111 : Nat.primeCounting 296222720 = 16058771 :=
  H2TargetRank.pi_from_fc (z := 296222720) (k := 24299) (a := 148111360)
    (b := 24298) (c := 16056072) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary111 W854.LastRank19.basePrimes

private theorem exact_late116 : Nat.primeCounting 298844160 = 16193045 :=
  H2TargetRank.pi_from_fc (z := 298844160) (k := 24299) (a := 149422080)
    (b := 24298) (c := 16190346) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary116 W854.LastRank19.basePrimes

private theorem exact_late123 : Nat.primeCounting 302514176 = 16381166 :=
  H2TargetRank.pi_from_fc (z := 302514176) (k := 24299) (a := 151257088)
    (b := 24298) (c := 16378467) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary123 W854.LastRank19.basePrimes

private theorem exact_late130 : Nat.primeCounting 306184192 = 16569045 :=
  H2TargetRank.pi_from_fc (z := 306184192) (k := 24299) (a := 153092096)
    (b := 24298) (c := 16566346) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary130 W854.LastRank19.basePrimes

private theorem exact_late137 : Nat.primeCounting 309854208 = 16757095 :=
  H2TargetRank.pi_from_fc (z := 309854208) (k := 24299) (a := 154927104)
    (b := 24298) (c := 16754396) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary137 W854.LastRank19.basePrimes

private theorem exact_late144 : Nat.primeCounting 313524224 = 16944608 :=
  H2TargetRank.pi_from_fc (z := 313524224) (k := 24299) (a := 156762112)
    (b := 24298) (c := 16941909) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary144 W854.LastRank19.basePrimes

private theorem exact_late147 : Nat.primeCounting 315097088 = 17024967 :=
  H2TargetRank.pi_from_fc (z := 315097088) (k := 24299) (a := 157548544)
    (b := 24298) (c := 17022268) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary147 W854.LastRank19.basePrimes

private theorem exact_late151 : Nat.primeCounting 317194240 = 17132107 :=
  H2TargetRank.pi_from_fc (z := 317194240) (k := 24299) (a := 158597120)
    (b := 24298) (c := 17129408) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary151 W854.LastRank19.basePrimes

private theorem exact_late159 : Nat.primeCounting 321388544 = 17346140 :=
  H2TargetRank.pi_from_fc (z := 321388544) (k := 24299) (a := 160694272)
    (b := 24298) (c := 17343441) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary159 W854.LastRank19.basePrimes

private theorem exact_late167 : Nat.primeCounting 325582848 = 17560129 :=
  H2TargetRank.pi_from_fc (z := 325582848) (k := 24299) (a := 162791424)
    (b := 24298) (c := 17557430) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary167 W854.LastRank19.basePrimes

private theorem exact_late175 : Nat.primeCounting 329777152 = 17774144 :=
  H2TargetRank.pi_from_fc (z := 329777152) (k := 24299) (a := 164888576)
    (b := 24298) (c := 17771445) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary175 W854.LastRank19.basePrimes

private theorem exact_late183 : Nat.primeCounting 333971456 = 17987691 :=
  H2TargetRank.pi_from_fc (z := 333971456) (k := 24299) (a := 166985728)
    (b := 24298) (c := 17984992) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary183 W854.LastRank19.basePrimes

private theorem exact_late186 : Nat.primeCounting 335544320 = 18067928 :=
  H2TargetRank.pi_from_fc (z := 335544320) (k := 24299) (a := 167772160)
    (b := 24298) (c := 18065229) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary186 W854.LastRank19.basePrimes

private theorem exact_late191 : Nat.primeCounting 338165760 = 18201223 :=
  H2TargetRank.pi_from_fc (z := 338165760) (k := 24299) (a := 169082880)
    (b := 24298) (c := 18198524) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary191 W854.LastRank19.basePrimes

private theorem exact_late200 : Nat.primeCounting 342884352 = 18441523 :=
  H2TargetRank.pi_from_fc (z := 342884352) (k := 24299) (a := 171442176)
    (b := 24298) (c := 18438824) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary200 W854.LastRank19.basePrimes

private theorem exact_late209 : Nat.primeCounting 347602944 = 18681583 :=
  H2TargetRank.pi_from_fc (z := 347602944) (k := 24299) (a := 173801472)
    (b := 24298) (c := 18678884) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary209 W854.LastRank19.basePrimes

private theorem exact_late218 : Nat.primeCounting 352321536 = 18921307 :=
  H2TargetRank.pi_from_fc (z := 352321536) (k := 24299) (a := 176160768)
    (b := 24298) (c := 18918608) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary218 W854.LastRank19.basePrimes

private theorem exact_late227 : Nat.primeCounting 357040128 = 19161081 :=
  H2TargetRank.pi_from_fc (z := 357040128) (k := 24299) (a := 178520064)
    (b := 24298) (c := 19158382) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary227 W854.LastRank19.basePrimes

private theorem exact_late229 : Nat.primeCounting 358088704 = 19214349 :=
  H2TargetRank.pi_from_fc (z := 358088704) (k := 24299) (a := 179044352)
    (b := 24298) (c := 19211650) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary229 W854.LastRank19.basePrimes

private theorem exact_late237 : Nat.primeCounting 362283008 = 19427026 :=
  H2TargetRank.pi_from_fc (z := 362283008) (k := 24299) (a := 181141504)
    (b := 24298) (c := 19424327) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary237 W854.LastRank19.basePrimes

private theorem exact_late247 : Nat.primeCounting 367525888 = 19693128 :=
  H2TargetRank.pi_from_fc (z := 367525888) (k := 24299) (a := 183762944)
    (b := 24298) (c := 19690429) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary247 W854.LastRank19.basePrimes

private theorem exact_late257 : Nat.primeCounting 372768768 = 19958486 :=
  H2TargetRank.pi_from_fc (z := 372768768) (k := 24299) (a := 186384384)
    (b := 24298) (c := 19955787) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary257 W854.LastRank19.basePrimes

private theorem exact_late267 : Nat.primeCounting 378011648 = 20224611 :=
  H2TargetRank.pi_from_fc (z := 378011648) (k := 24299) (a := 189005824)
    (b := 24298) (c := 20221912) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary267 W854.LastRank19.basePrimes

private theorem exact_late276 : Nat.primeCounting 382730240 = 20463720 :=
  H2TargetRank.pi_from_fc (z := 382730240) (k := 24299) (a := 191365120)
    (b := 24298) (c := 20461021) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary276 W854.LastRank19.basePrimes

private theorem exact_late278 : Nat.primeCounting 383778816 = 20516769 :=
  H2TargetRank.pi_from_fc (z := 383778816) (k := 24299) (a := 191889408)
    (b := 24298) (c := 20514070) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary278 W854.LastRank19.basePrimes

private theorem exact_late289 : Nat.primeCounting 389545984 = 20808307 :=
  H2TargetRank.pi_from_fc (z := 389545984) (k := 24299) (a := 194772992)
    (b := 24298) (c := 20805608) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary289 W854.LastRank19.basePrimes

private theorem exact_late300 : Nat.primeCounting 395313152 = 21099728 :=
  H2TargetRank.pi_from_fc (z := 395313152) (k := 24299) (a := 197656576)
    (b := 24298) (c := 21097029) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary300 W854.LastRank19.basePrimes

private theorem exact_late311 : Nat.primeCounting 401080320 = 21390749 :=
  H2TargetRank.pi_from_fc (z := 401080320) (k := 24299) (a := 200540160)
    (b := 24298) (c := 21388050) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary311 W854.LastRank19.basePrimes

private theorem exact_late323 : Nat.primeCounting 407371776 = 21708327 :=
  H2TargetRank.pi_from_fc (z := 407371776) (k := 24299) (a := 203685888)
    (b := 24298) (c := 21705628) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary323 W854.LastRank19.basePrimes

private theorem exact_late327 : Nat.primeCounting 409468928 = 21813861 :=
  H2TargetRank.pi_from_fc (z := 409468928) (k := 24299) (a := 204734464)
    (b := 24298) (c := 21811162) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary327 W854.LastRank19.basePrimes

private theorem exact_late335 : Nat.primeCounting 413663232 = 22025412 :=
  H2TargetRank.pi_from_fc (z := 413663232) (k := 24299) (a := 206831616)
    (b := 24298) (c := 22022713) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary335 W854.LastRank19.basePrimes

private theorem exact_late347 : Nat.primeCounting 419954688 = 22342261 :=
  H2TargetRank.pi_from_fc (z := 419954688) (k := 24299) (a := 209977344)
    (b := 24298) (c := 22339562) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary347 W854.LastRank19.basePrimes

private theorem exact_late360 : Nat.primeCounting 426770432 = 22685640 :=
  H2TargetRank.pi_from_fc (z := 426770432) (k := 24299) (a := 213385216)
    (b := 24298) (c := 22682941) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary360 W854.LastRank19.basePrimes

private theorem exact_late373 : Nat.primeCounting 433586176 = 23028115 :=
  H2TargetRank.pi_from_fc (z := 433586176) (k := 24299) (a := 216793088)
    (b := 24298) (c := 23025416) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary373 W854.LastRank19.basePrimes

private theorem exact_late381 : Nat.primeCounting 437780480 = 23239138 :=
  H2TargetRank.pi_from_fc (z := 437780480) (k := 24299) (a := 218890240)
    (b := 24298) (c := 23236439) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary381 W854.LastRank19.basePrimes

private theorem exact_late383 : Nat.primeCounting 438829056 = 23291837 :=
  H2TargetRank.pi_from_fc (z := 438829056) (k := 24299) (a := 219414528)
    (b := 24298) (c := 23289138) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary383 W854.LastRank19.basePrimes

private theorem exact_late386 : Nat.primeCounting 440401920 = 23370746 :=
  H2TargetRank.pi_from_fc (z := 440401920) (k := 24299) (a := 220200960)
    (b := 24298) (c := 23368047) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary386 W854.LastRank19.basePrimes

private theorem exact_late400 : Nat.primeCounting 447741952 = 23739715 :=
  H2TargetRank.pi_from_fc (z := 447741952) (k := 24299) (a := 223870976)
    (b := 24298) (c := 23737016) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary400 W854.LastRank19.basePrimes

private theorem exact_late414 : Nat.primeCounting 455081984 = 24107890 :=
  H2TargetRank.pi_from_fc (z := 455081984) (k := 24299) (a := 227540992)
    (b := 24298) (c := 24105191) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary414 W854.LastRank19.basePrimes

private theorem exact_late428 : Nat.primeCounting 462422016 = 24475881 :=
  H2TargetRank.pi_from_fc (z := 462422016) (k := 24299) (a := 231211008)
    (b := 24298) (c := 24473182) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary428 W854.LastRank19.basePrimes

private theorem exact_late443 : Nat.primeCounting 470286336 = 24870129 :=
  H2TargetRank.pi_from_fc (z := 470286336) (k := 24299) (a := 235143168)
    (b := 24298) (c := 24867430) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary443 W854.LastRank19.basePrimes

private theorem exact_late444 : Nat.primeCounting 470810624 = 24896390 :=
  H2TargetRank.pi_from_fc (z := 470810624) (k := 24299) (a := 235405312)
    (b := 24298) (c := 24893691) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary444 W854.LastRank19.basePrimes

private theorem exact_late458 : Nat.primeCounting 478150656 = 25263733 :=
  H2TargetRank.pi_from_fc (z := 478150656) (k := 24299) (a := 239075328)
    (b := 24298) (c := 25261034) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary458 W854.LastRank19.basePrimes

private theorem exact_late474 : Nat.primeCounting 486539264 = 25683428 :=
  H2TargetRank.pi_from_fc (z := 486539264) (k := 24299) (a := 243269632)
    (b := 24298) (c := 25680729) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary474 W854.LastRank19.basePrimes

private theorem exact_late490 : Nat.primeCounting 494927872 = 26102497 :=
  H2TargetRank.pi_from_fc (z := 494927872) (k := 24299) (a := 247463936)
    (b := 24298) (c := 26099798) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary490 W854.LastRank19.basePrimes

private theorem exact_late507 : Nat.primeCounting 503840768 = 26547301 :=
  H2TargetRank.pi_from_fc (z := 503840768) (k := 24299) (a := 251920384)
    (b := 24298) (c := 26544602) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary507 W854.LastRank19.basePrimes

private theorem exact_late511 : Nat.primeCounting 505937920 = 26651690 :=
  H2TargetRank.pi_from_fc (z := 505937920) (k := 24299) (a := 252968960)
    (b := 24298) (c := 26648991) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary511 W854.LastRank19.basePrimes

private theorem exact_late524 : Nat.primeCounting 512753664 = 26991414 :=
  H2TargetRank.pi_from_fc (z := 512753664) (k := 24299) (a := 256376832)
    (b := 24298) (c := 26988715) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary524 W854.LastRank19.basePrimes

private theorem exact_late570 : Nat.primeCounting 536870912 = 28192750 :=
  H2TargetRank.pi_from_fc (z := 536870912) (k := 24299) (a := 268435456)
    (b := 24298) (c := 28190051) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary570 W854.LastRank19.basePrimes

private theorem exact_late607 : Nat.primeCounting 556269568 = 29157027 :=
  H2TargetRank.pi_from_fc (z := 556269568) (k := 24299) (a := 278134784)
    (b := 24298) (c := 29154328) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary607 W854.LastRank19.basePrimes

private theorem exact_late610 : Nat.primeCounting 557842432 = 29235067 :=
  H2TargetRank.pi_from_fc (z := 557842432) (k := 24299) (a := 278921216)
    (b := 24298) (c := 29232368) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary610 W854.LastRank19.basePrimes

private theorem exact_late672 : Nat.primeCounting 590348288 = 30846804 :=
  H2TargetRank.pi_from_fc (z := 590348288) (k := 24299) (a := 295174144)
    (b := 24298) (c := 30844105) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary672 W854.LastRank19.basePrimes

private theorem next_budget {x y u e v : ℕ} (previous : Nat.primeCounting x ≤ u)
    (left : x ≤ y) (right : y ≤ x+x) (weight : 2^e ≤ x+1) (positive : 0 < e)
    (ceiling : e*(v+1) > e*u+y) : Nat.primeCounting y ≤ v := by
  have cost := interval_rank_budget left right weight
  have le := Nat.monotone_primeCounting left
  by_contra! bad
  have terms := Nat.mul_le_mul_left e (show v+1 ≤ Nat.primeCounting y by omega)
  have start := Nat.mul_le_mul_left e previous
  rw [Nat.mul_sub_left_distrib] at cost
  omega

private theorem seed {n x v : ℕ} (upper : Nat.primeCounting x ≤ v)
    (left : 15*v ≤ n+1036012) (right : n ≤ x) : 15*Nat.primeCounting n ≤ n+1036012 :=
  (Nat.mul_le_mul_left 15 ((Nat.monotone_primeCounting right).trans upper)).trans left

private theorem extended48_0 : Nat.primeCounting 592445440 ≤ 37217536 :=
  next_budget (x := 296222720) (u := 16058771) (e := 28) exact_late111.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended49_0 : Nat.primeCounting 630194176 ≤ 39531901 :=
  next_budget (x := 315097088) (u := 17024967) (e := 28) exact_late147.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended50_0 : Nat.primeCounting 671088640 ≤ 42035379 :=
  next_budget (x := 335544320) (u := 18067928) (e := 28) exact_late186.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended51_0 : Nat.primeCounting 716177408 ≤ 44792113 :=
  next_budget (x := 358088704) (u := 19214349) (e := 28) exact_late229.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended52_0 : Nat.primeCounting 765460480 ≤ 47801594 :=
  next_budget (x := 382730240) (u := 20463720) (e := 28) exact_late276.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended53_0 : Nat.primeCounting 818937856 ≤ 51061641 :=
  next_budget (x := 409468928) (u := 21813861) (e := 28) exact_late327.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended54_0 : Nat.primeCounting 877658112 ≤ 54636769 :=
  next_budget (x := 438829056) (u := 23291837) (e := 28) exact_late383.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended55_0 : Nat.primeCounting 941621248 ≤ 58525720 :=
  next_budget (x := 470810624) (u := 24896390) (e := 28) exact_late444.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended56_0 : Nat.primeCounting 1011875840 ≤ 62790112 :=
  next_budget (x := 505937920) (u := 26651690) (e := 28) exact_late511.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended57_0 : Nat.primeCounting 1112539136 ≤ 67520445 :=
  next_budget (x := 556269568) (u := 29157027) (e := 29) exact_late607.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended58_0 : Nat.primeCounting 1180696576 ≤ 71560479 :=
  next_budget (x := 590348288) (u := 30846804) (e := 29) exact_late672.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended59_0 : Nat.primeCounting 597688320 ≤ 37539056 :=
  next_budget (x := 298844160) (u := 16193045) (e := 28) exact_late116.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended59_1 : Nat.primeCounting 1195376640 ≤ 78758940 :=
  next_budget (x := 597688320) (u := 37539056) (e := 29) extended59_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended60_0 : Nat.primeCounting 605028352 ≤ 37989321 :=
  next_budget (x := 302514176) (u := 16381166) (e := 28) exact_late123.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended60_1 : Nat.primeCounting 1210056704 ≤ 79715414 :=
  next_budget (x := 605028352) (u := 37989321) (e := 29) extended60_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended61_0 : Nat.primeCounting 612368384 ≤ 38439344 :=
  next_budget (x := 306184192) (u := 16569045) (e := 28) exact_late130.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended61_1 : Nat.primeCounting 1224736768 ≤ 80671646 :=
  next_budget (x := 612368384) (u := 38439344) (e := 29) extended61_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended62_0 : Nat.primeCounting 619708416 ≤ 38889538 :=
  next_budget (x := 309854208) (u := 16757095) (e := 28) exact_late137.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended62_1 : Nat.primeCounting 1239416832 ≤ 81628049 :=
  next_budget (x := 619708416) (u := 38889538) (e := 29) extended62_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended63_0 : Nat.primeCounting 627048448 ≤ 39339195 :=
  next_budget (x := 313524224) (u := 16944608) (e := 28) exact_late144.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended63_1 : Nat.primeCounting 1254096896 ≤ 82583915 :=
  next_budget (x := 627048448) (u := 39339195) (e := 29) extended63_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended64_0 : Nat.primeCounting 634388480 ≤ 39788838 :=
  next_budget (x := 317194240) (u := 17132107) (e := 28) exact_late151.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended64_1 : Nat.primeCounting 1268776960 ≤ 83539767 :=
  next_budget (x := 634388480) (u := 39788838) (e := 29) extended64_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended65_0 : Nat.primeCounting 642777088 ≤ 40302464 :=
  next_budget (x := 321388544) (u := 17346140) (e := 28) exact_late159.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended65_1 : Nat.primeCounting 1285554176 ≤ 84631918 :=
  next_budget (x := 642777088) (u := 40302464) (e := 29) extended65_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended66_0 : Nat.primeCounting 651165696 ≤ 40816046 :=
  next_budget (x := 325582848) (u := 17560129) (e := 28) exact_late167.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended66_1 : Nat.primeCounting 1302331392 ≤ 85724025 :=
  next_budget (x := 651165696) (u := 40816046) (e := 29) extended66_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended67_0 : Nat.primeCounting 659554304 ≤ 41329654 :=
  next_budget (x := 329777152) (u := 17774144) (e := 28) exact_late175.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended67_1 : Nat.primeCounting 1319108608 ≤ 86816157 :=
  next_budget (x := 659554304) (u := 41329654) (e := 29) extended67_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended68_0 : Nat.primeCounting 667942912 ≤ 41842795 :=
  next_budget (x := 333971456) (u := 17987691) (e := 28) exact_late183.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended68_1 : Nat.primeCounting 1335885824 ≤ 87907823 :=
  next_budget (x := 667942912) (u := 41842795) (e := 29) extended68_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended69_0 : Nat.primeCounting 676331520 ≤ 42355920 :=
  next_budget (x := 338165760) (u := 18201223) (e := 28) exact_late191.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended69_1 : Nat.primeCounting 1352663040 ≤ 88999473 :=
  next_budget (x := 676331520) (u := 42355920) (e := 29) extended69_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended70_0 : Nat.primeCounting 685768704 ≤ 42933262 :=
  next_budget (x := 342884352) (u := 18441523) (e := 28) exact_late200.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended70_1 : Nat.primeCounting 1371537408 ≤ 90227655 :=
  next_budget (x := 685768704) (u := 42933262) (e := 29) extended70_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended71_0 : Nat.primeCounting 695205888 ≤ 43510364 :=
  next_budget (x := 347602944) (u := 18681583) (e := 28) exact_late209.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended71_1 : Nat.primeCounting 1390411776 ≤ 91455597 :=
  next_budget (x := 695205888) (u := 43510364) (e := 29) extended71_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended72_0 : Nat.primeCounting 704643072 ≤ 44087131 :=
  next_budget (x := 352321536) (u := 18921307) (e := 28) exact_late218.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended72_1 : Nat.primeCounting 1409286144 ≤ 92683204 :=
  next_budget (x := 704643072) (u := 44087131) (e := 29) extended72_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended73_0 : Nat.primeCounting 714080256 ≤ 44663947 :=
  next_budget (x := 357040128) (u := 19161081) (e := 28) exact_late227.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended73_1 : Nat.primeCounting 1428160512 ≤ 93910861 :=
  next_budget (x := 714080256) (u := 44663947) (e := 29) extended73_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended74_0 : Nat.primeCounting 724566016 ≤ 45304383 :=
  next_budget (x := 362283008) (u := 19427026) (e := 28) exact_late237.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended74_1 : Nat.primeCounting 1449132032 ≤ 95274453 :=
  next_budget (x := 724566016) (u := 45304383) (e := 29) extended74_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended75_0 : Nat.primeCounting 735051776 ≤ 45944977 :=
  next_budget (x := 367525888) (u := 19693128) (e := 28) exact_late247.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended75_1 : Nat.primeCounting 1470103552 ≤ 96638202 :=
  next_budget (x := 735051776) (u := 45944977) (e := 29) extended75_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended76_0 : Nat.primeCounting 745537536 ≤ 46584826 :=
  next_budget (x := 372768768) (u := 19958486) (e := 28) exact_late257.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended76_1 : Nat.primeCounting 1491075072 ≤ 98001207 :=
  next_budget (x := 745537536) (u := 46584826) (e := 29) extended76_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended77_0 : Nat.primeCounting 756023296 ≤ 47225443 :=
  next_budget (x := 378011648) (u := 20224611) (e := 28) exact_late267.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended77_1 : Nat.primeCounting 1512046592 ≤ 99364980 :=
  next_budget (x := 756023296) (u := 47225443) (e := 29) extended77_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended78_0 : Nat.primeCounting 767557632 ≤ 47929541 :=
  next_budget (x := 383778816) (u := 20516769) (e := 28) exact_late278.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended78_1 : Nat.primeCounting 1535115264 ≤ 100864550 :=
  next_budget (x := 767557632) (u := 47929541) (e := 29) extended78_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended79_0 : Nat.primeCounting 779091968 ≤ 48633020 :=
  next_budget (x := 389545984) (u := 20808307) (e := 28) exact_late289.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended79_1 : Nat.primeCounting 1558183936 ≤ 102363500 :=
  next_budget (x := 779091968) (u := 48633020) (e := 29) extended79_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended80_0 : Nat.primeCounting 790626304 ≤ 49336381 :=
  next_budget (x := 395313152) (u := 21099728) (e := 28) exact_late300.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended80_1 : Nat.primeCounting 1581252608 ≤ 103862333 :=
  next_budget (x := 790626304) (u := 49336381) (e := 29) extended80_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended81_0 : Nat.primeCounting 802160640 ≤ 50039343 :=
  next_budget (x := 401080320) (u := 21390749) (e := 28) exact_late311.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended81_1 : Nat.primeCounting 1604321280 ≤ 105360766 :=
  next_budget (x := 802160640) (u := 50039343) (e := 29) extended81_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended82_0 : Nat.primeCounting 814743552 ≤ 50806311 :=
  next_budget (x := 407371776) (u := 21708327) (e := 28) exact_late323.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended82_1 : Nat.primeCounting 1629487104 ≤ 106995521 :=
  next_budget (x := 814743552) (u := 50806311) (e := 29) extended82_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended83_0 : Nat.primeCounting 827326464 ≤ 51572785 :=
  next_budget (x := 413663232) (u := 22025412) (e := 28) exact_late335.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended83_1 : Nat.primeCounting 1654652928 ≤ 108629782 :=
  next_budget (x := 827326464) (u := 51572785) (e := 29) extended83_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended84_0 : Nat.primeCounting 839909376 ≤ 52339024 :=
  next_budget (x := 419954688) (u := 22342261) (e := 28) exact_late347.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended84_1 : Nat.primeCounting 1679818752 ≤ 110263808 :=
  next_budget (x := 839909376) (u := 52339024) (e := 29) extended84_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended85_0 : Nat.primeCounting 853540864 ≤ 53169242 :=
  next_budget (x := 426770432) (u := 22685640) (e := 28) exact_late360.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended85_1 : Nat.primeCounting 1707081728 ≤ 112034129 :=
  next_budget (x := 853540864) (u := 53169242) (e := 29) extended85_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended86_0 : Nat.primeCounting 867172352 ≤ 53998556 :=
  next_budget (x := 433586176) (u := 23028115) (e := 28) exact_late373.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended86_1 : Nat.primeCounting 1734344704 ≤ 113803545 :=
  next_budget (x := 867172352) (u := 53998556) (e := 29) extended86_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended87_0 : Nat.primeCounting 880803840 ≤ 54828026 :=
  next_budget (x := 440401920) (u := 23370746) (e := 28) exact_late386.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended87_1 : Nat.primeCounting 1761607680 ≤ 115573118 :=
  next_budget (x := 880803840) (u := 54828026) (e := 29) extended87_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended88_0 : Nat.primeCounting 895483904 ≤ 55721283 :=
  next_budget (x := 447741952) (u := 23739715) (e := 28) exact_late400.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended88_1 : Nat.primeCounting 1790967808 ≤ 117478793 :=
  next_budget (x := 895483904) (u := 55721283) (e := 29) extended88_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended89_0 : Nat.primeCounting 910163968 ≤ 56613746 :=
  next_budget (x := 455081984) (u := 24107890) (e := 28) exact_late414.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended89_1 : Nat.primeCounting 1820327936 ≤ 119383674 :=
  next_budget (x := 910163968) (u := 56613746) (e := 29) extended89_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended90_0 : Nat.primeCounting 924844032 ≤ 57506025 :=
  next_budget (x := 462422016) (u := 24475881) (e := 28) exact_late428.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended90_1 : Nat.primeCounting 1849688064 ≤ 121288372 :=
  next_budget (x := 924844032) (u := 57506025) (e := 29) extended90_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended91_0 : Nat.primeCounting 940572672 ≤ 58462010 :=
  next_budget (x := 470286336) (u := 24870129) (e := 28) exact_late443.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended91_1 : Nat.primeCounting 1881145344 ≤ 123329090 :=
  next_budget (x := 940572672) (u := 58462010) (e := 29) extended91_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended92_0 : Nat.primeCounting 956301312 ≤ 59417351 :=
  next_budget (x := 478150656) (u := 25263733) (e := 28) exact_late458.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended92_1 : Nat.primeCounting 1912602624 ≤ 125369165 :=
  next_budget (x := 956301312) (u := 59417351) (e := 29) extended92_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended93_0 : Nat.primeCounting 973078528 ≤ 60436232 :=
  next_budget (x := 486539264) (u := 25683428) (e := 28) exact_late474.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended93_1 : Nat.primeCounting 1946157056 ≤ 127545096 :=
  next_budget (x := 973078528) (u := 60436232) (e := 29) extended93_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended94_0 : Nat.primeCounting 989855744 ≤ 61454487 :=
  next_budget (x := 494927872) (u := 26102497) (e := 28) exact_late490.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended94_1 : Nat.primeCounting 1979711488 ≤ 129720400 :=
  next_budget (x := 989855744) (u := 61454487) (e := 29) extended94_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended95_0 : Nat.primeCounting 1007681536 ≤ 62535927 :=
  next_budget (x := 503840768) (u := 26547301) (e := 28) exact_late507.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended95_1 : Nat.primeCounting 2015363072 ≤ 132031205 :=
  next_budget (x := 1007681536) (u := 62535927) (e := 29) extended95_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended96_0 : Nat.primeCounting 1025507328 ≤ 63616675 :=
  next_budget (x := 512753664) (u := 26991414) (e := 28) exact_late524.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended96_1 : Nat.primeCounting 2051014656 ≤ 134341318 :=
  next_budget (x := 1025507328) (u := 63616675) (e := 29) extended96_0 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended97_0 : Nat.primeCounting 1073741824 ≤ 65218330 :=
  next_budget (x := 536870912) (u := 28192750) (e := 29) exact_late570.le (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem extended97_1 : Nat.primeCounting 2147483648 ≤ 136801118 :=
  next_budget (x := 1073741824) (u := 65218330) (e := 30) extended97_0 (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem finite_base (n : ℕ) (hn : n ≤ 2147483648) :
    15*Nat.primeCounting n ≤ n+1036012 := by
  by_cases c0 : n ≤ 524288
  · exact seed exact_early1.le (by omega) c0
  by_cases c1 : n ≤ 1048576
  · exact seed exact_early2.le (by omega) c1
  by_cases c2 : n ≤ 1572864
  · exact seed exact_early3.le (by omega) c2
  by_cases c3 : n ≤ 2097152
  · exact seed exact_early4.le (by omega) c3
  by_cases c4 : n ≤ 2621440
  · exact seed exact_early5.le (by omega) c4
  by_cases c5 : n ≤ 3145728
  · exact seed exact_early6.le (by omega) c5
  by_cases c6 : n ≤ 3670016
  · exact seed exact_early7.le (by omega) c6
  by_cases c7 : n ≤ 4194304
  · exact seed exact_early8.le (by omega) c7
  by_cases c8 : n ≤ 4718592
  · exact seed exact_early9.le (by omega) c8
  by_cases c9 : n ≤ 5242880
  · exact seed exact_early10.le (by omega) c9
  by_cases c10 : n ≤ 5767168
  · exact seed exact_early11.le (by omega) c10
  by_cases c11 : n ≤ 6291456
  · exact seed exact_early12.le (by omega) c11
  by_cases c12 : n ≤ 6815744
  · exact seed exact_early13.le (by omega) c12
  by_cases c13 : n ≤ 7340032
  · exact seed exact_early14.le (by omega) c13
  by_cases c14 : n ≤ 7864320
  · exact seed exact_early15.le (by omega) c14
  by_cases c15 : n ≤ 8388608
  · exact seed exact_early16.le (by omega) c15
  by_cases c16 : n ≤ 8912896
  · exact seed exact_early17.le (by omega) c16
  by_cases c17 : n ≤ 9961472
  · exact seed exact_early19.le (by omega) c17
  by_cases c18 : n ≤ 11010048
  · exact seed exact_early21.le (by omega) c18
  by_cases c19 : n ≤ 12058624
  · exact seed exact_early23.le (by omega) c19
  by_cases c20 : n ≤ 13107200
  · exact seed exact_early25.le (by omega) c20
  by_cases c21 : n ≤ 14155776
  · exact seed exact_early27.le (by omega) c21
  by_cases c22 : n ≤ 15204352
  · exact seed exact_early29.le (by omega) c22
  by_cases c23 : n ≤ 16777216
  · exact seed exact_early32.le (by omega) c23
  by_cases c24 : n ≤ 18350080
  · exact seed exact_early35.le (by omega) c24
  by_cases c25 : n ≤ 19922944
  · exact seed exact_early38.le (by omega) c25
  by_cases c26 : n ≤ 22020096
  · exact seed exact_early42.le (by omega) c26
  by_cases c27 : n ≤ 24117248
  · exact seed exact_early46.le (by omega) c27
  by_cases c28 : n ≤ 26738688
  · exact seed exact_early51.le (by omega) c28
  by_cases c29 : n ≤ 29884416
  · exact seed exact_early57.le (by omega) c29
  by_cases c30 : n ≤ 33030144
  · exact seed exact_early63.le (by omega) c30
  by_cases c31 : n ≤ 36700160
  · exact seed exact_early70.le (by omega) c31
  by_cases c32 : n ≤ 41418752
  · exact seed exact_early79.le (by omega) c32
  by_cases c33 : n ≤ 46661632
  · exact seed exact_early89.le (by omega) c33
  by_cases c34 : n ≤ 52953088
  · exact seed exact_early101.le (by omega) c34
  by_cases c35 : n ≤ 60293120
  · exact seed exact_early115.le (by omega) c35
  by_cases c36 : n ≤ 69206016
  · exact seed exact_early132.le (by omega) c36
  by_cases c37 : n ≤ 80216064
  · exact seed exact_early153.le (by omega) c37
  by_cases c38 : n ≤ 93323264
  · exact seed exact_early178.le (by omega) c38
  by_cases c39 : n ≤ 109576192
  · exact seed exact_early209.le (by omega) c39
  by_cases c40 : n ≤ 129499136
  · exact seed exact_early247.le (by omega) c40
  by_cases c41 : n ≤ 154664960
  · exact seed exact_early295.le (by omega) c41
  by_cases c42 : n ≤ 186646528
  · exact seed exact_early356.le (by omega) c42
  by_cases c43 : n ≤ 227016704
  · exact seed exact_early433.le (by omega) c43
  by_cases c44 : n ≤ 279445504
  · exact seed exact_late79.le (by omega) c44
  by_cases c45 : n ≤ 347602944
  · exact seed exact_late209.le (by omega) c45
  by_cases c46 : n ≤ 437780480
  · exact seed exact_late381.le (by omega) c46
  by_cases c47 : n ≤ 557842432
  · exact seed exact_late610.le (by omega) c47
  by_cases c48 : n ≤ 592445440
  · exact seed extended48_0 (by omega) c48
  by_cases c49 : n ≤ 630194176
  · exact seed extended49_0 (by omega) c49
  by_cases c50 : n ≤ 671088640
  · exact seed extended50_0 (by omega) c50
  by_cases c51 : n ≤ 716177408
  · exact seed extended51_0 (by omega) c51
  by_cases c52 : n ≤ 765460480
  · exact seed extended52_0 (by omega) c52
  by_cases c53 : n ≤ 818937856
  · exact seed extended53_0 (by omega) c53
  by_cases c54 : n ≤ 877658112
  · exact seed extended54_0 (by omega) c54
  by_cases c55 : n ≤ 941621248
  · exact seed extended55_0 (by omega) c55
  by_cases c56 : n ≤ 1011875840
  · exact seed extended56_0 (by omega) c56
  by_cases c57 : n ≤ 1112539136
  · exact seed extended57_0 (by omega) c57
  by_cases c58 : n ≤ 1180696576
  · exact seed extended58_0 (by omega) c58
  by_cases c59 : n ≤ 1195376640
  · exact seed extended59_1 (by omega) c59
  by_cases c60 : n ≤ 1210056704
  · exact seed extended60_1 (by omega) c60
  by_cases c61 : n ≤ 1224736768
  · exact seed extended61_1 (by omega) c61
  by_cases c62 : n ≤ 1239416832
  · exact seed extended62_1 (by omega) c62
  by_cases c63 : n ≤ 1254096896
  · exact seed extended63_1 (by omega) c63
  by_cases c64 : n ≤ 1268776960
  · exact seed extended64_1 (by omega) c64
  by_cases c65 : n ≤ 1285554176
  · exact seed extended65_1 (by omega) c65
  by_cases c66 : n ≤ 1302331392
  · exact seed extended66_1 (by omega) c66
  by_cases c67 : n ≤ 1319108608
  · exact seed extended67_1 (by omega) c67
  by_cases c68 : n ≤ 1335885824
  · exact seed extended68_1 (by omega) c68
  by_cases c69 : n ≤ 1352663040
  · exact seed extended69_1 (by omega) c69
  by_cases c70 : n ≤ 1371537408
  · exact seed extended70_1 (by omega) c70
  by_cases c71 : n ≤ 1390411776
  · exact seed extended71_1 (by omega) c71
  by_cases c72 : n ≤ 1409286144
  · exact seed extended72_1 (by omega) c72
  by_cases c73 : n ≤ 1428160512
  · exact seed extended73_1 (by omega) c73
  by_cases c74 : n ≤ 1449132032
  · exact seed extended74_1 (by omega) c74
  by_cases c75 : n ≤ 1470103552
  · exact seed extended75_1 (by omega) c75
  by_cases c76 : n ≤ 1491075072
  · exact seed extended76_1 (by omega) c76
  by_cases c77 : n ≤ 1512046592
  · exact seed extended77_1 (by omega) c77
  by_cases c78 : n ≤ 1535115264
  · exact seed extended78_1 (by omega) c78
  by_cases c79 : n ≤ 1558183936
  · exact seed extended79_1 (by omega) c79
  by_cases c80 : n ≤ 1581252608
  · exact seed extended80_1 (by omega) c80
  by_cases c81 : n ≤ 1604321280
  · exact seed extended81_1 (by omega) c81
  by_cases c82 : n ≤ 1629487104
  · exact seed extended82_1 (by omega) c82
  by_cases c83 : n ≤ 1654652928
  · exact seed extended83_1 (by omega) c83
  by_cases c84 : n ≤ 1679818752
  · exact seed extended84_1 (by omega) c84
  by_cases c85 : n ≤ 1707081728
  · exact seed extended85_1 (by omega) c85
  by_cases c86 : n ≤ 1734344704
  · exact seed extended86_1 (by omega) c86
  by_cases c87 : n ≤ 1761607680
  · exact seed extended87_1 (by omega) c87
  by_cases c88 : n ≤ 1790967808
  · exact seed extended88_1 (by omega) c88
  by_cases c89 : n ≤ 1820327936
  · exact seed extended89_1 (by omega) c89
  by_cases c90 : n ≤ 1849688064
  · exact seed extended90_1 (by omega) c90
  by_cases c91 : n ≤ 1881145344
  · exact seed extended91_1 (by omega) c91
  by_cases c92 : n ≤ 1912602624
  · exact seed extended92_1 (by omega) c92
  by_cases c93 : n ≤ 1946157056
  · exact seed extended93_1 (by omega) c93
  by_cases c94 : n ≤ 1979711488
  · exact seed extended94_1 (by omega) c94
  by_cases c95 : n ≤ 2015363072
  · exact seed extended95_1 (by omega) c95
  by_cases c96 : n ≤ 2051014656
  · exact seed extended96_1 (by omega) c96
  exact seed extended97_1 (by omega) (by omega)

theorem global_fifteen (n : ℕ) : 15*Nat.primeCounting n ≤ n+1036012 :=
  propagate_fifteen finite_base n

theorem original_lower_fifteen {k m : ℕ} (hk : k ≤ 15) (hm : 0 < m) :
    Nat.primeCounting (k*(m+1322164)-20868473) < m := by
  let y := k*(m+1322164)-20868473
  change Nat.primeCounting y < m
  by_cases zero : y = 0
  · simpa [zero] using hm
  have mul := Nat.mul_le_mul_right (m+1322164) hk
  have ybound : y+20868473 ≤ 15*(m+1322164) := by
    dsimp [y] at zero ⊢
    omega
  have result := global_fifteen y
  omega

end W854.OriginalCover

#print axioms W854.OriginalCover.global_fifteen
#print axioms W854.OriginalCover.original_lower_fifteen
