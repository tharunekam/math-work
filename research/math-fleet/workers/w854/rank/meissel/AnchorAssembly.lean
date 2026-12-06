import HybridRanks
import RoughAnchors

/-! Absolute W854 anchor ranks conditional on their semiprime sums. The 64 rough counts use the period-30030 sieve from PR #125387. -/

namespace W854.MeisselAssembly

open CompactRank10425Wheel W854.MeisselRough

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

def semiprimeRows : List (ℕ × ℕ × ℕ × ℕ) := [
  (33629361,322,5799,1186705),
  (36764144,332,6063,1299026),
  (39826983,341,6310,1407498),
  (51187403,371,7154,1787581),
  (102819660,468,10140,3433582),
  (109391712,478,10459,3674696),
  (115796436,487,10760,3868708),
  (118537034,491,10887,3947681),
  (122010216,495,11045,4074669),
  (128023152,503,11314,4249849),
  (132752131,510,11521,4399130),
  (139423848,518,11807,4641586),
  (144796056,525,12033,4788926),
  (149950950,531,12245,4975531),
  (154883688,537,12445,5154720),
  (159591588,542,12632,5300397),
  (168357858,552,12975,5591950),
  (172424328,556,13131,5739267),
  (176289900,560,13277,5852306),
  (179957220,564,13414,5957414),
  (183436296,568,13543,6083393),
  (186720288,571,13664,6145706),
  (189831444,574,13777,6257556),
  (195537822,580,13983,6433865),
  (198152034,582,14076,6527947),
  (249968470,629,15810,8123044),
  (264129227,641,16252,8555069),
  (278020431,652,16673,8973232),
  (291614703,663,17076,9340340),
  (304876969,673,17460,9765788),
  (317792219,682,17826,10177278),
  (330342688,691,18175,10535412),
  (342505158,699,18506,10957672),
  (354277140,707,18822,11325655),
  (365648279,715,19121,11678689),
  (376611773,722,19406,12016030),
  (387169636,728,19676,12338155),
  (397326352,735,19933,12645566),
  (407074454,741,20176,12937161),
  (416426311,746,20406,13214315),
  (425382132,752,20624,13476571),
  (433951892,757,20831,13724799),
  (442136883,761,21027,13958251),
  (449957074,766,21212,14226355),
  (457419172,770,21387,14433954),
  (464532012,774,21553,14628674),
  (471306557,778,21709,14860205),
  (477756544,781,21857,15081155),
  (483887331,785,21997,15291153),
  (489716949,788,22129,15440369),
  (495253264,791,22254,15629760),
  (500510450,793,22372,15809687),
  (505498615,796,22483,15980920),
  (510218937,799,22588,16090733),
  (514690397,801,22686,16243918),
  (518919911,803,22779,16388436),
  (522929443,805,22867,16525681),
  (526723610,807,22950,16655671),
  (530314458,809,23028,16725408),
  (533714679,811,23102,16788484),
  (536927180,812,23171,16897754),
  (539968529,814,23237,17001485),
  (542842602,815,23298,17099740),
  (545554662,817,23357,17192402)]

abbrev SemiprimeAnchors := ∀ x y z s, (x,y,z,s) ∈ semiprimeRows →
  semiprimePart table test x y 0 (z+1) = s

theorem count_33629361 (pairs : SemiprimeAnchors) : Nat.primeCounting 33629361 = 2067989 :=
  rank_of_computed (x := 33629361) (y := 322) (z := 5799) (rough := 3254629) (pairs := 1186705)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_33629361
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_36764144 (pairs : SemiprimeAnchors) : Nat.primeCounting 36764144 = 2248156 :=
  rank_of_computed (x := 36764144) (y := 332) (z := 6063) (rough := 3547116) (pairs := 1299026)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_36764144
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_39826983 (pairs : SemiprimeAnchors) : Nat.primeCounting 39826983 = 2423822 :=
  rank_of_computed (x := 39826983) (y := 341) (z := 6310) (rough := 3831253) (pairs := 1407498)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_39826983
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_51187403 (pairs : SemiprimeAnchors) : Nat.primeCounting 51187403 = 3068008 :=
  rank_of_computed (x := 51187403) (y := 371) (z := 7154) (rough := 4855517) (pairs := 1787581)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_51187403
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_102819660 (pairs : SemiprimeAnchors) : Nat.primeCounting 102819660 = 5914512 :=
  rank_of_computed (x := 102819660) (y := 468) (z := 10140) (rough := 9348004) (pairs := 3433582)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_102819660
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_109391712 (pairs : SemiprimeAnchors) : Nat.primeCounting 109391712 = 6270330 :=
  rank_of_computed (x := 109391712) (y := 478) (z := 10459) (rough := 9944936) (pairs := 3674696)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_109391712
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_115796436 (pairs : SemiprimeAnchors) : Nat.primeCounting 115796436 = 6615540 :=
  rank_of_computed (x := 115796436) (y := 487) (z := 10760) (rough := 10484156) (pairs := 3868708)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_115796436
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_118537034 (pairs : SemiprimeAnchors) : Nat.primeCounting 118537034 = 6763130 :=
  rank_of_computed (x := 118537034) (y := 491) (z := 10887) (rough := 10710718) (pairs := 3947681)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_118537034
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_122010216 (pairs : SemiprimeAnchors) : Nat.primeCounting 122010216 = 6949592 :=
  rank_of_computed (x := 122010216) (y := 495) (z := 11045) (rough := 11024168) (pairs := 4074669)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_122010216
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_128023152 (pairs : SemiprimeAnchors) : Nat.primeCounting 128023152 = 7272283 :=
  rank_of_computed (x := 128023152) (y := 503) (z := 11314) (rough := 11522037) (pairs := 4249849)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_128023152
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_132752131 (pairs : SemiprimeAnchors) : Nat.primeCounting 132752131 = 7525340 :=
  rank_of_computed (x := 132752131) (y := 510) (z := 11521) (rough := 11924374) (pairs := 4399130)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_132752131
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_139423848 (pairs : SemiprimeAnchors) : Nat.primeCounting 139423848 = 7881420 :=
  rank_of_computed (x := 139423848) (y := 518) (z := 11807) (rough := 12522910) (pairs := 4641586)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_139423848
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_144796056 (pairs : SemiprimeAnchors) : Nat.primeCounting 144796056 = 8167803 :=
  rank_of_computed (x := 144796056) (y := 525) (z := 12033) (rough := 12956631) (pairs := 4788926)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_144796056
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_149950950 (pairs : SemiprimeAnchors) : Nat.primeCounting 149950950 = 8441844 :=
  rank_of_computed (x := 149950950) (y := 531) (z := 12245) (rough := 13417277) (pairs := 4975531)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_149950950
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_154883688 (pairs : SemiprimeAnchors) : Nat.primeCounting 154883688 = 8703394 :=
  rank_of_computed (x := 154883688) (y := 537) (z := 12445) (rough := 13858016) (pairs := 5154720)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_154883688
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_159591588 (pairs : SemiprimeAnchors) : Nat.primeCounting 159591588 = 8952789 :=
  rank_of_computed (x := 159591588) (y := 542) (z := 12632) (rough := 14253087) (pairs := 5300397)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_159591588
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_168357858 (pairs : SemiprimeAnchors) : Nat.primeCounting 168357858 = 9416324 :=
  rank_of_computed (x := 168357858) (y := 552) (z := 12975) (rough := 15008174) (pairs := 5591950)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_168357858
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_172424328 (pairs : SemiprimeAnchors) : Nat.primeCounting 172424328 = 9631078 :=
  rank_of_computed (x := 172424328) (y := 556) (z := 13131) (rough := 15370245) (pairs := 5739267)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_172424328
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_176289900 (pairs : SemiprimeAnchors) : Nat.primeCounting 176289900 = 9834818 :=
  rank_of_computed (x := 176289900) (y := 560) (z := 13277) (rough := 15687023) (pairs := 5852306)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_176289900
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_179957220 (pairs : SemiprimeAnchors) : Nat.primeCounting 179957220 = 10028100 :=
  rank_of_computed (x := 179957220) (y := 564) (z := 13414) (rough := 15985412) (pairs := 5957414)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_179957220
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_183436296 (pairs : SemiprimeAnchors) : Nat.primeCounting 183436296 = 10210544 :=
  rank_of_computed (x := 183436296) (y := 568) (z := 13543) (rough := 16293835) (pairs := 6083393)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_183436296
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_186720288 (pairs : SemiprimeAnchors) : Nat.primeCounting 186720288 = 10383386 :=
  rank_of_computed (x := 186720288) (y := 571) (z := 13664) (rough := 16528988) (pairs := 6145706)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_186720288
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_189831444 (pairs : SemiprimeAnchors) : Nat.primeCounting 189831444 = 10546566 :=
  rank_of_computed (x := 189831444) (y := 574) (z := 13777) (rough := 16804018) (pairs := 6257556)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_189831444
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_195537822 (pairs : SemiprimeAnchors) : Nat.primeCounting 195537822 = 10845641 :=
  rank_of_computed (x := 195537822) (y := 580) (z := 13983) (rough := 17279401) (pairs := 6433865)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_195537822
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_198152034 (pairs : SemiprimeAnchors) : Nat.primeCounting 198152034 = 10982164 :=
  rank_of_computed (x := 198152034) (y := 582) (z := 14076) (rough := 17510006) (pairs := 6527947)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_198152034
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_249968470 (pairs : SemiprimeAnchors) : Nat.primeCounting 249968470 = 13677714 :=
  rank_of_computed (x := 249968470) (y := 629) (z := 15810) (rough := 21800645) (pairs := 8123044)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_249968470
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_264129227 (pairs : SemiprimeAnchors) : Nat.primeCounting 264129227 = 14408830 :=
  rank_of_computed (x := 264129227) (y := 641) (z := 16252) (rough := 22963784) (pairs := 8555069)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_264129227
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_278020431 (pairs : SemiprimeAnchors) : Nat.primeCounting 278020431 = 15124318 :=
  rank_of_computed (x := 278020431) (y := 652) (z := 16673) (rough := 24097433) (pairs := 8973232)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_278020431
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_291614703 (pairs : SemiprimeAnchors) : Nat.primeCounting 291614703 = 15822332 :=
  rank_of_computed (x := 291614703) (y := 663) (z := 17076) (rough := 25162552) (pairs := 9340340)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_291614703
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_304876969 (pairs : SemiprimeAnchors) : Nat.primeCounting 304876969 = 16502082 :=
  rank_of_computed (x := 304876969) (y := 673) (z := 17460) (rough := 26267749) (pairs := 9765788)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_304876969
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_317792219 (pairs : SemiprimeAnchors) : Nat.primeCounting 317792219 = 17162633 :=
  rank_of_computed (x := 317792219) (y := 682) (z := 17826) (rough := 27339789) (pairs := 10177278)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_317792219
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_330342688 (pairs : SemiprimeAnchors) : Nat.primeCounting 330342688 = 17802763 :=
  rank_of_computed (x := 330342688) (y := 691) (z := 18175) (rough := 28338051) (pairs := 10535412)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_330342688
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_342505158 (pairs : SemiprimeAnchors) : Nat.primeCounting 342505158 = 18422341 :=
  rank_of_computed (x := 342505158) (y := 699) (z := 18506) (rough := 29379889) (pairs := 10957672)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_342505158
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_354277140 (pairs : SemiprimeAnchors) : Nat.primeCounting 354277140 = 19020822 :=
  rank_of_computed (x := 354277140) (y := 707) (z := 18822) (rough := 30346352) (pairs := 11325655)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_354277140
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_365648279 (pairs : SemiprimeAnchors) : Nat.primeCounting 365648279 = 19597848 :=
  rank_of_computed (x := 365648279) (y := 715) (z := 19121) (rough := 31276411) (pairs := 11678689)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_365648279
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_376611773 (pairs : SemiprimeAnchors) : Nat.primeCounting 376611773 = 20153525 :=
  rank_of_computed (x := 376611773) (y := 722) (z := 19406) (rough := 32169428) (pairs := 12016030)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_376611773
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_387169636 (pairs : SemiprimeAnchors) : Nat.primeCounting 387169636 = 20688089 :=
  rank_of_computed (x := 387169636) (y := 728) (z := 19676) (rough := 33026116) (pairs := 12338155)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_387169636
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_397326352 (pairs : SemiprimeAnchors) : Nat.primeCounting 397326352 = 21201147 :=
  rank_of_computed (x := 397326352) (y := 735) (z := 19933) (rough := 33846584) (pairs := 12645566)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_397326352
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_407074454 (pairs : SemiprimeAnchors) : Nat.primeCounting 407074454 = 21693350 :=
  rank_of_computed (x := 407074454) (y := 741) (z := 20176) (rough := 34630381) (pairs := 12937161)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_407074454
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_416426311 (pairs : SemiprimeAnchors) : Nat.primeCounting 416426311 = 22164709 :=
  rank_of_computed (x := 416426311) (y := 746) (z := 20406) (rough := 35378893) (pairs := 13214315)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_416426311
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_425382132 (pairs : SemiprimeAnchors) : Nat.primeCounting 425382132 = 22615749 :=
  rank_of_computed (x := 425382132) (y := 752) (z := 20624) (rough := 36092188) (pairs := 13476571)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_425382132
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_433951892 (pairs : SemiprimeAnchors) : Nat.primeCounting 433951892 = 23046538 :=
  rank_of_computed (x := 433951892) (y := 757) (z := 20831) (rough := 36771204) (pairs := 13724799)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_433951892
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_442136883 (pairs : SemiprimeAnchors) : Nat.primeCounting 442136883 = 23458127 :=
  rank_of_computed (x := 442136883) (y := 761) (z := 21027) (rough := 37416244) (pairs := 13958251)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_442136883
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_449957074 (pairs : SemiprimeAnchors) : Nat.primeCounting 449957074 = 23850869 :=
  rank_of_computed (x := 449957074) (y := 766) (z := 21212) (rough := 38077090) (pairs := 14226355)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_449957074
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_457419172 (pairs : SemiprimeAnchors) : Nat.primeCounting 457419172 = 24225229 :=
  rank_of_computed (x := 457419172) (y := 770) (z := 21387) (rough := 38659048) (pairs := 14433954)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_457419172
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_464532012 (pairs : SemiprimeAnchors) : Nat.primeCounting 464532012 = 24581784 :=
  rank_of_computed (x := 464532012) (y := 774) (z := 21553) (rough := 39210322) (pairs := 14628674)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_464532012
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_471306557 (pairs : SemiprimeAnchors) : Nat.primeCounting 471306557 = 24921257 :=
  rank_of_computed (x := 471306557) (y := 778) (z := 21709) (rough := 39781326) (pairs := 14860205)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_471306557
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_477756544 (pairs : SemiprimeAnchors) : Nat.primeCounting 477756544 = 25243930 :=
  rank_of_computed (x := 477756544) (y := 781) (z := 21857) (rough := 40324949) (pairs := 15081155)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_477756544
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_483887331 (pairs : SemiprimeAnchors) : Nat.primeCounting 483887331 = 25550752 :=
  rank_of_computed (x := 483887331) (y := 785) (z := 21997) (rough := 40841769) (pairs := 15291153)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_483887331
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_489716949 (pairs : SemiprimeAnchors) : Nat.primeCounting 489716949 = 25842137 :=
  rank_of_computed (x := 489716949) (y := 788) (z := 22129) (rough := 41282369) (pairs := 15440369)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_489716949
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_495253264 (pairs : SemiprimeAnchors) : Nat.primeCounting 495253264 = 26118831 :=
  rank_of_computed (x := 495253264) (y := 791) (z := 22254) (rough := 41748454) (pairs := 15629760)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_495253264
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_500510450 (pairs : SemiprimeAnchors) : Nat.primeCounting 500510450 = 26381366 :=
  rank_of_computed (x := 500510450) (y := 793) (z := 22372) (rough := 42190916) (pairs := 15809687)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_500510450
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_505498615 (pairs : SemiprimeAnchors) : Nat.primeCounting 505498615 = 26629804 :=
  rank_of_computed (x := 505498615) (y := 796) (z := 22483) (rough := 42610587) (pairs := 15980920)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_505498615
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_510218937 (pairs : SemiprimeAnchors) : Nat.primeCounting 510218937 = 26865144 :=
  rank_of_computed (x := 510218937) (y := 799) (z := 22588) (rough := 42955739) (pairs := 16090733)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_510218937
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_514690397 (pairs : SemiprimeAnchors) : Nat.primeCounting 514690397 = 27087750 :=
  rank_of_computed (x := 514690397) (y := 801) (z := 22686) (rough := 43331530) (pairs := 16243918)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_514690397
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_518919911 (pairs : SemiprimeAnchors) : Nat.primeCounting 518919911 = 27298778 :=
  rank_of_computed (x := 518919911) (y := 803) (z := 22779) (rough := 43687076) (pairs := 16388436)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_518919911
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_522929443 (pairs : SemiprimeAnchors) : Nat.primeCounting 522929443 = 27498471 :=
  rank_of_computed (x := 522929443) (y := 805) (z := 22867) (rough := 44024014) (pairs := 16525681)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_522929443
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_526723610 (pairs : SemiprimeAnchors) : Nat.primeCounting 526723610 = 27687463 :=
  rank_of_computed (x := 526723610) (y := 807) (z := 22950) (rough := 44342996) (pairs := 16655671)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_526723610
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_530314458 (pairs : SemiprimeAnchors) : Nat.primeCounting 530314458 = 27866422 :=
  rank_of_computed (x := 530314458) (y := 809) (z := 23028) (rough := 44591691) (pairs := 16725408)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_530314458
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_533714679 (pairs : SemiprimeAnchors) : Nat.primeCounting 533714679 = 28035501 :=
  rank_of_computed (x := 533714679) (y := 811) (z := 23102) (rough := 44823845) (pairs := 16788484)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_533714679
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_536927180 (pairs : SemiprimeAnchors) : Nat.primeCounting 536927180 = 28195572 :=
  rank_of_computed (x := 536927180) (y := 812) (z := 23171) (rough := 45093186) (pairs := 16897754)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_536927180
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_539968529 (pairs : SemiprimeAnchors) : Nat.primeCounting 539968529 = 28346839 :=
  rank_of_computed (x := 539968529) (y := 814) (z := 23237) (rough := 45348184) (pairs := 17001485)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_539968529
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_542842602 (pairs : SemiprimeAnchors) : Nat.primeCounting 542842602 = 28489579 :=
  rank_of_computed (x := 542842602) (y := 815) (z := 23298) (rough := 45589179) (pairs := 17099740)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_542842602
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_545554662 (pairs : SemiprimeAnchors) : Nat.primeCounting 545554662 = 28624202 :=
  rank_of_computed (x := 545554662) (y := 817) (z := 23357) (rough := 45816464) (pairs := 17192402)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_545554662
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

private abbrev Holds (rows : List (ℕ × ℕ)) : Prop :=
  ∀ row ∈ rows, Nat.primeCounting row.1 = row.2

private theorem pushRank (x r : ℕ) {rows : List (ℕ × ℕ)}
    (head : Nat.primeCounting x = r) (tail : Holds rows) : Holds ((x,r)::rows) := by
  intro p hp
  rcases List.mem_cons.mp hp with hp | hp
  · subst p
    exact head
  · exact tail p hp

set_option maxRecDepth 20000 in
theorem all64 (pairs : SemiprimeAnchors) : W854.Hybrid.AnchorCounts := by
  have empty : Holds [] := by simp [Holds]
  change Holds W854.Hybrid.anchorRows
  unfold W854.Hybrid.anchorRows
  exact pushRank 33629361 2067989 (count_33629361 pairs) (pushRank 36764144 2248156 (count_36764144 pairs) (pushRank 39826983 2423822 (count_39826983 pairs) (pushRank 51187403 3068008 (count_51187403 pairs) (pushRank 102819660 5914512 (count_102819660 pairs) (pushRank 109391712 6270330 (count_109391712 pairs) (pushRank 115796436 6615540 (count_115796436 pairs) (pushRank 118537034 6763130 (count_118537034 pairs) (pushRank 122010216 6949592 (count_122010216 pairs) (pushRank 128023152 7272283 (count_128023152 pairs) (pushRank 132752131 7525340 (count_132752131 pairs) (pushRank 139423848 7881420 (count_139423848 pairs) (pushRank 144796056 8167803 (count_144796056 pairs) (pushRank 149950950 8441844 (count_149950950 pairs) (pushRank 154883688 8703394 (count_154883688 pairs) (pushRank 159591588 8952789 (count_159591588 pairs) (pushRank 168357858 9416324 (count_168357858 pairs) (pushRank 172424328 9631078 (count_172424328 pairs) (pushRank 176289900 9834818 (count_176289900 pairs) (pushRank 179957220 10028100 (count_179957220 pairs) (pushRank 183436296 10210544 (count_183436296 pairs) (pushRank 186720288 10383386 (count_186720288 pairs) (pushRank 189831444 10546566 (count_189831444 pairs) (pushRank 195537822 10845641 (count_195537822 pairs) (pushRank 198152034 10982164 (count_198152034 pairs) (pushRank 249968470 13677714 (count_249968470 pairs) (pushRank 264129227 14408830 (count_264129227 pairs) (pushRank 278020431 15124318 (count_278020431 pairs) (pushRank 291614703 15822332 (count_291614703 pairs) (pushRank 304876969 16502082 (count_304876969 pairs) (pushRank 317792219 17162633 (count_317792219 pairs) (pushRank 330342688 17802763 (count_330342688 pairs) (pushRank 342505158 18422341 (count_342505158 pairs) (pushRank 354277140 19020822 (count_354277140 pairs) (pushRank 365648279 19597848 (count_365648279 pairs) (pushRank 376611773 20153525 (count_376611773 pairs) (pushRank 387169636 20688089 (count_387169636 pairs) (pushRank 397326352 21201147 (count_397326352 pairs) (pushRank 407074454 21693350 (count_407074454 pairs) (pushRank 416426311 22164709 (count_416426311 pairs) (pushRank 425382132 22615749 (count_425382132 pairs) (pushRank 433951892 23046538 (count_433951892 pairs) (pushRank 442136883 23458127 (count_442136883 pairs) (pushRank 449957074 23850869 (count_449957074 pairs) (pushRank 457419172 24225229 (count_457419172 pairs) (pushRank 464532012 24581784 (count_464532012 pairs) (pushRank 471306557 24921257 (count_471306557 pairs) (pushRank 477756544 25243930 (count_477756544 pairs) (pushRank 483887331 25550752 (count_483887331 pairs) (pushRank 489716949 25842137 (count_489716949 pairs) (pushRank 495253264 26118831 (count_495253264 pairs) (pushRank 500510450 26381366 (count_500510450 pairs) (pushRank 505498615 26629804 (count_505498615 pairs) (pushRank 510218937 26865144 (count_510218937 pairs) (pushRank 514690397 27087750 (count_514690397 pairs) (pushRank 518919911 27298778 (count_518919911 pairs) (pushRank 522929443 27498471 (count_522929443 pairs) (pushRank 526723610 27687463 (count_526723610 pairs) (pushRank 530314458 27866422 (count_530314458 pairs) (pushRank 533714679 28035501 (count_533714679 pairs) (pushRank 536927180 28195572 (count_536927180 pairs) (pushRank 539968529 28346839 (count_539968529 pairs) (pushRank 542842602 28489579 (count_542842602 pairs) (pushRank 545554662 28624202 (count_545554662 pairs) (empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end W854.MeisselAssembly

#print axioms W854.MeisselAssembly.all64
