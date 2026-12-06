import WideRanks

/-! Exact W854 ranks conditional on the selected absolute Meissel anchors.
The segment sieve, exact popcount and original attribution are retained in WideRanks and CompactBands.
Every retained interval is checked by the kernel. -/

namespace W854.Hybrid

open ForwardRanks854.Table ForwardRanks854.Bands

theorem anchorToFc {n rank : ℕ} (count : Nat.primeCounting (n-1) = rank)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2) : F (n/2) = rank+1-2700 := by
  have h := read (n := n) (i := n/2) (c := F (n/2)) rfl ⟨bounds.1,bounds.2,rfl⟩
  rw [← Nat.primeCounting_sub_one, count] at h
  omega

def anchorRows : List (ℕ × ℕ) := [(33629361,2067989),(36764144,2248156),(39826983,2423822),(51187403,3068008),(102819660,5914512),(109391712,6270330),(115796436,6615540),(118537034,6763130),(122010216,6949592),(128023152,7272283),(132752131,7525340),(139423848,7881420),(144796056,8167803),(149950950,8441844),(154883688,8703394),(159591588,8952789),(168357858,9416324),(172424328,9631078),(176289900,9834818),(179957220,10028100),(183436296,10210544),(186720288,10383386),(189831444,10546566),(195537822,10845641),(198152034,10982164),(249968470,13677714),(264129227,14408830),(278020431,15124318),(291614703,15822332),(304876969,16502082),(317792219,17162633),(330342688,17802763),(342505158,18422341),(354277140,19020822),(365648279,19597848),(376611773,20153525),(387169636,20688089),(397326352,21201147),(407074454,21693350),(416426311,22164709),(425382132,22615749),(433951892,23046538),(442136883,23458127),(449957074,23850869),(457419172,24225229),(464532012,24581784),(471306557,24921257),(477756544,25243930),(483887331,25550752),(489716949,25842137),(495253264,26118831),(500510450,26381366),(505498615,26629804),(510218937,26865144),(514690397,27087750),(518919911,27298778),(522929443,27498471),(526723610,27687463),(530314458,27866422),(533714679,28035501),(536927180,28195572),(539968529,28346839),(542842602,28489579),(545554662,28624202)]

abbrev AnchorCounts := ∀ row ∈ anchorRows, Nat.primeCounting row.1 = row.2

theorem a0 (anchors : AnchorCounts) : F 16814681 = 2065290 :=
  anchorToFc (n := 33629362) (rank := 2067989) (anchors (33629361,2067989) (by decide)) (by decide)

theorem a1 (anchors : AnchorCounts) : F 18382072 = 2245457 :=
  anchorToFc (n := 36764145) (rank := 2248156) (anchors (36764144,2248156) (by decide)) (by decide)

theorem a2 (anchors : AnchorCounts) : F 19913492 = 2421123 :=
  anchorToFc (n := 39826984) (rank := 2423822) (anchors (39826983,2423822) (by decide)) (by decide)

theorem a3 (anchors : AnchorCounts) : F 25593702 = 3065309 :=
  anchorToFc (n := 51187404) (rank := 3068008) (anchors (51187403,3068008) (by decide)) (by decide)

theorem a4 (anchors : AnchorCounts) : F 51409830 = 5911813 :=
  anchorToFc (n := 102819661) (rank := 5914512) (anchors (102819660,5914512) (by decide)) (by decide)

theorem a5 (anchors : AnchorCounts) : F 54695856 = 6267631 :=
  anchorToFc (n := 109391713) (rank := 6270330) (anchors (109391712,6270330) (by decide)) (by decide)

theorem a6 (anchors : AnchorCounts) : F 57898218 = 6612841 :=
  anchorToFc (n := 115796437) (rank := 6615540) (anchors (115796436,6615540) (by decide)) (by decide)

theorem a7 (anchors : AnchorCounts) : F 59268517 = 6760431 :=
  anchorToFc (n := 118537035) (rank := 6763130) (anchors (118537034,6763130) (by decide)) (by decide)

theorem a8 (anchors : AnchorCounts) : F 61005108 = 6946893 :=
  anchorToFc (n := 122010217) (rank := 6949592) (anchors (122010216,6949592) (by decide)) (by decide)

theorem a9 (anchors : AnchorCounts) : F 64011576 = 7269584 :=
  anchorToFc (n := 128023153) (rank := 7272283) (anchors (128023152,7272283) (by decide)) (by decide)

theorem a10 (anchors : AnchorCounts) : F 66376066 = 7522641 :=
  anchorToFc (n := 132752132) (rank := 7525340) (anchors (132752131,7525340) (by decide)) (by decide)

theorem a11 (anchors : AnchorCounts) : F 69711924 = 7878721 :=
  anchorToFc (n := 139423849) (rank := 7881420) (anchors (139423848,7881420) (by decide)) (by decide)

theorem a12 (anchors : AnchorCounts) : F 72398028 = 8165104 :=
  anchorToFc (n := 144796057) (rank := 8167803) (anchors (144796056,8167803) (by decide)) (by decide)

theorem a13 (anchors : AnchorCounts) : F 74975475 = 8439145 :=
  anchorToFc (n := 149950951) (rank := 8441844) (anchors (149950950,8441844) (by decide)) (by decide)

theorem a14 (anchors : AnchorCounts) : F 77441844 = 8700695 :=
  anchorToFc (n := 154883689) (rank := 8703394) (anchors (154883688,8703394) (by decide)) (by decide)

theorem a15 (anchors : AnchorCounts) : F 79795794 = 8950090 :=
  anchorToFc (n := 159591589) (rank := 8952789) (anchors (159591588,8952789) (by decide)) (by decide)

theorem a16 (anchors : AnchorCounts) : F 84178929 = 9413625 :=
  anchorToFc (n := 168357859) (rank := 9416324) (anchors (168357858,9416324) (by decide)) (by decide)

theorem a17 (anchors : AnchorCounts) : F 86212164 = 9628379 :=
  anchorToFc (n := 172424329) (rank := 9631078) (anchors (172424328,9631078) (by decide)) (by decide)

theorem a18 (anchors : AnchorCounts) : F 88144950 = 9832119 :=
  anchorToFc (n := 176289901) (rank := 9834818) (anchors (176289900,9834818) (by decide)) (by decide)

theorem a19 (anchors : AnchorCounts) : F 89978610 = 10025401 :=
  anchorToFc (n := 179957221) (rank := 10028100) (anchors (179957220,10028100) (by decide)) (by decide)

theorem a20 (anchors : AnchorCounts) : F 91718148 = 10207845 :=
  anchorToFc (n := 183436297) (rank := 10210544) (anchors (183436296,10210544) (by decide)) (by decide)

theorem a21 (anchors : AnchorCounts) : F 93360144 = 10380687 :=
  anchorToFc (n := 186720289) (rank := 10383386) (anchors (186720288,10383386) (by decide)) (by decide)

theorem a22 (anchors : AnchorCounts) : F 94915722 = 10543867 :=
  anchorToFc (n := 189831445) (rank := 10546566) (anchors (189831444,10546566) (by decide)) (by decide)

theorem a23 (anchors : AnchorCounts) : F 97768911 = 10842942 :=
  anchorToFc (n := 195537823) (rank := 10845641) (anchors (195537822,10845641) (by decide)) (by decide)

theorem a24 (anchors : AnchorCounts) : F 99076017 = 10979465 :=
  anchorToFc (n := 198152035) (rank := 10982164) (anchors (198152034,10982164) (by decide)) (by decide)

theorem a25 (anchors : AnchorCounts) : F 124984235 = 13675015 :=
  anchorToFc (n := 249968471) (rank := 13677714) (anchors (249968470,13677714) (by decide)) (by decide)

theorem a26 (anchors : AnchorCounts) : F 132064614 = 14406131 :=
  anchorToFc (n := 264129228) (rank := 14408830) (anchors (264129227,14408830) (by decide)) (by decide)

theorem a27 (anchors : AnchorCounts) : F 139010216 = 15121619 :=
  anchorToFc (n := 278020432) (rank := 15124318) (anchors (278020431,15124318) (by decide)) (by decide)

theorem a28 (anchors : AnchorCounts) : F 145807352 = 15819633 :=
  anchorToFc (n := 291614704) (rank := 15822332) (anchors (291614703,15822332) (by decide)) (by decide)

theorem a29 (anchors : AnchorCounts) : F 152438485 = 16499383 :=
  anchorToFc (n := 304876970) (rank := 16502082) (anchors (304876969,16502082) (by decide)) (by decide)

theorem a30 (anchors : AnchorCounts) : F 158896110 = 17159934 :=
  anchorToFc (n := 317792220) (rank := 17162633) (anchors (317792219,17162633) (by decide)) (by decide)

theorem a31 (anchors : AnchorCounts) : F 165171344 = 17800064 :=
  anchorToFc (n := 330342689) (rank := 17802763) (anchors (330342688,17802763) (by decide)) (by decide)

theorem a32 (anchors : AnchorCounts) : F 171252579 = 18419642 :=
  anchorToFc (n := 342505159) (rank := 18422341) (anchors (342505158,18422341) (by decide)) (by decide)

theorem a33 (anchors : AnchorCounts) : F 177138570 = 19018123 :=
  anchorToFc (n := 354277141) (rank := 19020822) (anchors (354277140,19020822) (by decide)) (by decide)

theorem a34 (anchors : AnchorCounts) : F 182824140 = 19595149 :=
  anchorToFc (n := 365648280) (rank := 19597848) (anchors (365648279,19597848) (by decide)) (by decide)

theorem a35 (anchors : AnchorCounts) : F 188305887 = 20150826 :=
  anchorToFc (n := 376611774) (rank := 20153525) (anchors (376611773,20153525) (by decide)) (by decide)

theorem a36 (anchors : AnchorCounts) : F 193584818 = 20685390 :=
  anchorToFc (n := 387169637) (rank := 20688089) (anchors (387169636,20688089) (by decide)) (by decide)

theorem a37 (anchors : AnchorCounts) : F 198663176 = 21198448 :=
  anchorToFc (n := 397326353) (rank := 21201147) (anchors (397326352,21201147) (by decide)) (by decide)

theorem a38 (anchors : AnchorCounts) : F 203537227 = 21690651 :=
  anchorToFc (n := 407074455) (rank := 21693350) (anchors (407074454,21693350) (by decide)) (by decide)

theorem a39 (anchors : AnchorCounts) : F 208213156 = 22162010 :=
  anchorToFc (n := 416426312) (rank := 22164709) (anchors (416426311,22164709) (by decide)) (by decide)

theorem a40 (anchors : AnchorCounts) : F 212691066 = 22613050 :=
  anchorToFc (n := 425382133) (rank := 22615749) (anchors (425382132,22615749) (by decide)) (by decide)

theorem a41 (anchors : AnchorCounts) : F 216975946 = 23043839 :=
  anchorToFc (n := 433951893) (rank := 23046538) (anchors (433951892,23046538) (by decide)) (by decide)

theorem a42 (anchors : AnchorCounts) : F 221068442 = 23455428 :=
  anchorToFc (n := 442136884) (rank := 23458127) (anchors (442136883,23458127) (by decide)) (by decide)

theorem a43 (anchors : AnchorCounts) : F 224978537 = 23848170 :=
  anchorToFc (n := 449957075) (rank := 23850869) (anchors (449957074,23850869) (by decide)) (by decide)

theorem a44 (anchors : AnchorCounts) : F 228709586 = 24222530 :=
  anchorToFc (n := 457419173) (rank := 24225229) (anchors (457419172,24225229) (by decide)) (by decide)

theorem a45 (anchors : AnchorCounts) : F 232266006 = 24579085 :=
  anchorToFc (n := 464532013) (rank := 24581784) (anchors (464532012,24581784) (by decide)) (by decide)

theorem a46 (anchors : AnchorCounts) : F 235653279 = 24918558 :=
  anchorToFc (n := 471306558) (rank := 24921257) (anchors (471306557,24921257) (by decide)) (by decide)

theorem a47 (anchors : AnchorCounts) : F 238878272 = 25241231 :=
  anchorToFc (n := 477756545) (rank := 25243930) (anchors (477756544,25243930) (by decide)) (by decide)

theorem a48 (anchors : AnchorCounts) : F 241943666 = 25548053 :=
  anchorToFc (n := 483887332) (rank := 25550752) (anchors (483887331,25550752) (by decide)) (by decide)

theorem a49 (anchors : AnchorCounts) : F 244858475 = 25839438 :=
  anchorToFc (n := 489716950) (rank := 25842137) (anchors (489716949,25842137) (by decide)) (by decide)

theorem a50 (anchors : AnchorCounts) : F 247626632 = 26116132 :=
  anchorToFc (n := 495253265) (rank := 26118831) (anchors (495253264,26118831) (by decide)) (by decide)

theorem a51 (anchors : AnchorCounts) : F 250255225 = 26378667 :=
  anchorToFc (n := 500510451) (rank := 26381366) (anchors (500510450,26381366) (by decide)) (by decide)

theorem a52 (anchors : AnchorCounts) : F 252749308 = 26627105 :=
  anchorToFc (n := 505498616) (rank := 26629804) (anchors (505498615,26629804) (by decide)) (by decide)

theorem a53 (anchors : AnchorCounts) : F 255109469 = 26862445 :=
  anchorToFc (n := 510218938) (rank := 26865144) (anchors (510218937,26865144) (by decide)) (by decide)

theorem a54 (anchors : AnchorCounts) : F 257345199 = 27085051 :=
  anchorToFc (n := 514690398) (rank := 27087750) (anchors (514690397,27087750) (by decide)) (by decide)

theorem a55 (anchors : AnchorCounts) : F 259459956 = 27296079 :=
  anchorToFc (n := 518919912) (rank := 27298778) (anchors (518919911,27298778) (by decide)) (by decide)

theorem a56 (anchors : AnchorCounts) : F 261464722 = 27495772 :=
  anchorToFc (n := 522929444) (rank := 27498471) (anchors (522929443,27498471) (by decide)) (by decide)

theorem a57 (anchors : AnchorCounts) : F 263361805 = 27684764 :=
  anchorToFc (n := 526723611) (rank := 27687463) (anchors (526723610,27687463) (by decide)) (by decide)

theorem a58 (anchors : AnchorCounts) : F 265157229 = 27863723 :=
  anchorToFc (n := 530314459) (rank := 27866422) (anchors (530314458,27866422) (by decide)) (by decide)

theorem a59 (anchors : AnchorCounts) : F 266857340 = 28032802 :=
  anchorToFc (n := 533714680) (rank := 28035501) (anchors (533714679,28035501) (by decide)) (by decide)

theorem a60 (anchors : AnchorCounts) : F 268463590 = 28192873 :=
  anchorToFc (n := 536927181) (rank := 28195572) (anchors (536927180,28195572) (by decide)) (by decide)

theorem a61 (anchors : AnchorCounts) : F 269984265 = 28344140 :=
  anchorToFc (n := 539968530) (rank := 28346839) (anchors (539968529,28346839) (by decide)) (by decide)

theorem a62 (anchors : AnchorCounts) : F 271421301 = 28486880 :=
  anchorToFc (n := 542842603) (rank := 28489579) (anchors (542842602,28489579) (by decide)) (by decide)

theorem a63 (anchors : AnchorCounts) : F 272777331 = 28621503 :=
  anchorToFc (n := 545554663) (rank := 28624202) (anchors (545554662,28624202) (by decide)) (by decide)

def r0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]
set_option maxRecDepth 250000 in
theorem b0 (anchors : AnchorCounts) : Good 0 r0 :=
  wideSeal 0 524286 24301 0 r0 ok24301 (by decide) initial (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e0 (anchors : AnchorCounts) : F 524286 = 79325 := b0 anchors (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
set_option maxRecDepth 250000 in
theorem b1 (anchors : AnchorCounts) : Good 524286 r1 :=
  wideSeal 524286 524286 1536 79325 r1 ok1536 (by decide) (e0 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e1 (anchors : AnchorCounts) : F 1048572 = 152912 := b1 anchors (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849),(790324,259214),(876143,270587),(1048572,293247)]
set_option maxRecDepth 250000 in
theorem b2 (anchors : AnchorCounts) : Good 1048572 r2 :=
  wideSeal 1048572 1048572 2048 152912 r2 ok2048 (by decide) (e1 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e2 (anchors : AnchorCounts) : F 2097144 = 293247 := b2 anchors (1048572,293247) (by decide)

def r3 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495),(655907,378497),(933282,414051),(1048572,428801)]
set_option maxRecDepth 250000 in
theorem b3 (anchors : AnchorCounts) : Good 2097144 r3 :=
  wideSeal 2097144 1048572 2560 293247 r3 ok2560 (by decide) (e2 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e3 (anchors : AnchorCounts) : F 3145716 = 428801 := b3 anchors (1048572,428801) (by decide)

def r4 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477),(955439,549761),(1048572,561461),(1200825,580583),(1417047,607542),(1572858,626984)]
set_option maxRecDepth 250000 in
theorem b4 (anchors : AnchorCounts) : Good 3145716 r4 :=
  wideSeal 3145716 1572858 3072 428801 r4 ok3072 (by decide) (e3 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e4 (anchors : AnchorCounts) : F 4718574 = 626984 := b4 anchors (1572858,626984) (by decide)

def r5 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014),(766197,721957),(892704,737558),(1043489,756056),(1048572,756700),(1221757,778032),(1572858,821049)]
set_option maxRecDepth 250000 in
theorem b5 (anchors : AnchorCounts) : Good 4718574 r5 :=
  wideSeal 4718574 1572858 3584 626984 r5 ok3584 (by decide) (e4 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e5 (anchors : AnchorCounts) : F 6291432 = 821049 := b5 anchors (1572858,821049) (by decide)

def r6 : List (ℕ × ℕ) := [(97499,833041),(524286,884941),(537571,886567),(962151,938197),(965779,938634),(1048572,948650),(1382315,989022),(1572858,1012032),(1785419,1037655),(1836129,1043763),(2097144,1075168)]
set_option maxRecDepth 250000 in
theorem b6 (anchors : AnchorCounts) : Good 6291432 r6 :=
  wideSeal 6291432 2097144 4096 821049 r6 ok4096 (by decide) (e5 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e6 (anchors : AnchorCounts) : F 8388576 = 1075168 := b6 anchors (2097144,1075168) (by decide)

def r7 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175),(812035,1172591),(1048572,1200863),(1156827,1213752),(1486115,1252941),(1572858,1263309),(1799627,1290264),(2000207,1314108),(2097144,1325528)]
set_option maxRecDepth 250000 in
theorem b7 (anchors : AnchorCounts) : Good 8388576 r7 :=
  wideSeal 8388576 2097144 4608 1075168 r7 ok4608 (by decide) (e6 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e7 (anchors : AnchorCounts) : F 10485720 = 1325528 := b7 anchors (2097144,1325528) (by decide)

def r8 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735),(552875,1391148),(808139,1421189),(1048467,1449598),(1048572,1449611),(1275739,1476358),(1489819,1501549),(1511305,1504069),(1572858,1511319),(1691347,1525314),(1881467,1547708),(1904876,1550468),(2060619,1568682),(2097144,1572957)]
set_option maxRecDepth 250000 in
theorem b8 (anchors : AnchorCounts) : Good 10485720 r8 :=
  wideSeal 10485720 2097144 5120 1325528 r8 ok5120 (by decide) (e7 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e8 (anchors : AnchorCounts) : F 12582864 = 1572957 := b8 anchors (2097144,1572957) (by decide)

def r9 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
set_option maxRecDepth 250000 in
theorem b9 (anchors : AnchorCounts) : Good 12582864 r9 :=
  wideSeal 12582864 524286 5120 1572957 r9 ok5120 (by decide) (e8 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e9 (anchors : AnchorCounts) : F 13107150 = 1634349 := b9 anchors (524286,1634349) (by decide)

def r10 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715),(617909,1706648),(710709,1717509),(736815,1720515),(797597,1727637),(878621,1737100),(954325,1745897),(1024701,1754116),(1048572,1756945),(1090453,1761794),(1151877,1768975),(1209325,1775674),(1262917,1781902),(1312741,1787641),(1358653,1793021),(1401693,1798005),(1441565,1802624),(1478517,1806890),(1512645,1810823),(1544109,1814541),(1572858,1817940),(1573853,1818058),(1601989,1821287),(1627821,1824240),(1651445,1826994),(1673477,1829558),(1693989,1831957),(1713181,1834178),(1730949,1836260),(1747605,1838208),(1763189,1840060),(1778005,1841709),(1791197,1843230),(1803365,1844631),(1814573,1845937),(1825021,1847196),(1835093,1848384),(1844597,1849502),(1853541,1850535),(1861805,1851509),(1869597,1852452),(1877141,1853313),(1884029,1854111),(1890413,1854874),(1896517,1855594),(1902277,1856283),(1907789,1856921),(1912893,1857512),(1917621,1858065),(1922045,1858572),(1926101,1859051),(1929933,1859495),(1933485,1859923),(1936909,1860346),(1940293,1860734),(1943397,1861084),(1946197,1861397),(1948701,1861685),(1951005,1861938),(1953029,1862192),(1955061,1862413),(1956829,1862629),(1958557,1862841),(1960253,1863044),(1961877,1863233),(1963389,1863400),(1964725,1863575),(1966125,1863745),(1967485,1863910),(1968805,1864054),(1969957,1864183),(1970989,1864299),(1971917,1864418),(1972869,1864521),(1973693,1864607),(1974381,1864683),(1974989,1864750),(1975525,1864806),(1975973,1864854),(1976357,1864901),(1976733,1864946),(1977093,1864985),(1977405,1865012),(1977621,1865044),(1977877,1865077),(1978141,1865108),(1978389,1865135),(1978605,1865162),(1978821,1865187),(1979021,1865215),(1979245,1865245),(1979485,1865262),(1979621,1865277),(1979741,1865295),(1979885,1865315),(1980045,1865334),(1980197,1865353),(1980349,1865367),(1980461,1865380),(1980565,1865392),(1980661,1865400),(1980725,1865408),(1980789,1865416),(1980853,1865425),(1980925,1865436),(1981013,1865443),(1981069,1865453),(1981149,1865465),(1981245,1865477),(1981341,1865484),(1981397,1865491),(1981453,1865496),(1981493,1865502),(1981541,1865506),(1981573,1865510),(1981605,1865518),(1981669,1865528),(1981749,1865537),(1981821,1865545),(1981885,1865553),(1981949,1865556),(1981973,1865558),(1981989,1865560),(1982005,1865562),(1982021,1865564),(1982037,1865566),(1982053,1865568),(1982069,1865571),(1982093,1865576),(1982133,1865581),(1982173,1865586),(1982213,1865592),(1982261,1865599),(1982317,1865605),(1982365,1865609),(1982397,1865611),(1982413,1865613),(1982429,1865616),(1982453,1865619),(1982477,1865620),(1982485,1865621),(1982493,1865622),(2097144,1879012)]
set_option maxRecDepth 250000 in
theorem b10 (anchors : AnchorCounts) : Good 13107150 r10 :=
  wideSeal 13107150 2097144 5632 1634349 r10 ok5632 (by decide) (e9 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e10 (anchors : AnchorCounts) : F 15204294 = 1879012 := b10 anchors (2097144,1879012) (by decide)

def r11 : List (ℕ × ℕ) := [(16926,1880891)]
set_option maxRecDepth 250000 in
theorem b11 (anchors : AnchorCounts) : Good 15204294 r11 :=
  wideSeal 15204294 16926 5632 1879012 r11 ok5632 (by decide) (e10 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e11 (anchors : AnchorCounts) : F 15221220 = 1880891 := b11 anchors (16926,1880891) (by decide)

def r12 : List (ℕ × ℕ) := [(66736,2073026),(159493,2083732)]
set_option maxRecDepth 250000 in
theorem b12 (anchors : AnchorCounts) : Good 16814681 r12 :=
  wideSeal 16814681 159493 6144 2065290 r12 ok6144 (by decide) (a0 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e12 (anchors : AnchorCounts) : F 16974174 = 2083732 := b12 anchors (159493,2083732) (by decide)

def r13 : List (ℕ × ℕ) := [(9376,2422195),(329635,2458763),(533662,2482062),(1057948,2541694)]
set_option maxRecDepth 250000 in
theorem b13 (anchors : AnchorCounts) : Good 19913492 r13 :=
  wideSeal 19913492 1057948 6656 2421123 r13 ok6656 (by decide) (a2 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e13 (anchors : AnchorCounts) : F 20971440 = 2541694 := b13 anchors (1057948,2541694) (by decide)

def r14 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343),(874278,2641125),(1048572,2660947)]
set_option maxRecDepth 250000 in
theorem b14 (anchors : AnchorCounts) : Good 20971440 r14 :=
  wideSeal 20971440 1048572 6656 2541694 r14 ok6656 (by decide) (e13 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e14 (anchors : AnchorCounts) : F 22020012 = 2660947 := b14 anchors (1048572,2660947) (by decide)

def r15 : List (ℕ × ℕ) := [(524286,2720557),(833230,2755710),(1048572,2780095),(1572858,2839484),(1598394,2842361),(2097144,2898602)]
set_option maxRecDepth 250000 in
theorem b15 (anchors : AnchorCounts) : Good 22020012 r15 :=
  wideSeal 22020012 2097144 7168 2660947 r15 ok7168 (by decide) (e14 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e15 (anchors : AnchorCounts) : F 24117156 = 2898602 := b15 anchors (2097144,2898602) (by decide)

def r16 : List (ℕ × ℕ) := [(133486,2913717)]
set_option maxRecDepth 250000 in
theorem b16 (anchors : AnchorCounts) : Good 24117156 r16 :=
  wideSeal 24117156 133486 7168 2898602 r16 ok7168 (by decide) (e15 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e16 (anchors : AnchorCounts) : F 24250642 = 2913717 := b16 anchors (133486,2913717) (by decide)

def r17 : List (ℕ × ℕ) := [(96312,3076191)]
set_option maxRecDepth 250000 in
theorem b17 (anchors : AnchorCounts) : Good 25593702 r17 :=
  wideSeal 25593702 96312 7168 3065309 r17 ok7168 (by decide) (a3 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e17 (anchors : AnchorCounts) : F 25690014 = 3076191 := b17 anchors (96312,3076191) (by decide)

def r18 : List (ℕ × ℕ) := [(524286,3135202),(1048572,3194166),(1192220,3210262),(1380774,3231448),(1552645,3250630),(1572858,3252896),(2097144,3311699)]
set_option maxRecDepth 250000 in
theorem b18 (anchors : AnchorCounts) : Good 25690014 r18 :=
  wideSeal 25690014 2097144 7680 3076191 r18 ok7680 (by decide) (e17 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e18 (anchors : AnchorCounts) : F 27787158 = 3311699 := b18 anchors (2097144,3311699) (by decide)

def r19 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533),(1048572,3429368),(1502582,3480088),(1572858,3487941)]
set_option maxRecDepth 250000 in
theorem b19 (anchors : AnchorCounts) : Good 27787158 r19 :=
  wideSeal 27787158 1572858 7680 3311699 r19 ok7680 (by decide) (e18 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e19 (anchors : AnchorCounts) : F 29360016 = 3487941 := b19 anchors (1572858,3487941) (by decide)

def r20 : List (ℕ × ℕ) := [(524286,3546473),(1047839,3604998),(1048572,3605076),(1212555,3623389),(1572858,3663427),(2097144,3721869)]
set_option maxRecDepth 250000 in
theorem b20 (anchors : AnchorCounts) : Good 29360016 r20 :=
  wideSeal 29360016 2097144 8192 3487941 r20 ok8192 (by decide) (e19 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e20 (anchors : AnchorCounts) : F 31457160 = 3721869 := b20 anchors (2097144,3721869) (by decide)

def r21 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329),(1017436,3835033),(1048572,3838484),(1572858,3896796),(1575796,3897142),(1967728,3940713),(2097144,3955092)]
set_option maxRecDepth 250000 in
theorem b21 (anchors : AnchorCounts) : Good 31457160 r21 :=
  wideSeal 31457160 2097144 8192 3721869 r21 ok8192 (by decide) (e20 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e21 (anchors : AnchorCounts) : F 33554304 = 3955092 := b21 anchors (2097144,3955092) (by decide)

def r22 : List (ℕ × ℕ) := [(524286,4013328),(545736,4015700),(768864,4040390),(1048572,4071329),(1572858,4129445),(1616118,4134242),(2097144,4187438)]
set_option maxRecDepth 250000 in
theorem b22 (anchors : AnchorCounts) : Good 33554304 r22 :=
  wideSeal 33554304 2097144 8704 3955092 r22 ok8704 (by decide) (e21 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e22 (anchors : AnchorCounts) : F 35651448 = 4187438 := b22 anchors (2097144,4187438) (by decide)

def r23 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556),(1048572,4303427),(1066875,4305404),(1572858,4361229),(1771593,4383125),(1979391,4406072),(2097144,4419102)]
set_option maxRecDepth 250000 in
theorem b23 (anchors : AnchorCounts) : Good 35651448 r23 :=
  wideSeal 35651448 2097144 8704 4187438 r23 ok8704 (by decide) (e22 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e23 (anchors : AnchorCounts) : F 37748592 = 4419102 := b23 anchors (2097144,4419102) (by decide)

def r24 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865),(955459,4524314),(1048572,4534562),(1426228,4576011),(1535184,4587988),(1572858,4592117),(2076413,4647520),(2097144,4649771)]
set_option maxRecDepth 250000 in
theorem b24 (anchors : AnchorCounts) : Good 37748592 r24 :=
  wideSeal 37748592 2097144 9216 4419102 r24 ok9216 (by decide) (e23 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e24 (anchors : AnchorCounts) : F 39845736 = 4649771 := b24 anchors (2097144,4649771) (by decide)

def r25 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349),(957551,4755110),(1048572,4765088),(1298451,4792474),(1399806,4803602),(1572858,4822660),(1811988,4848793),(2097144,4880089)]
set_option maxRecDepth 250000 in
theorem b25 (anchors : AnchorCounts) : Good 39845736 r25 :=
  wideSeal 39845736 2097144 9216 4649771 r25 ok9216 (by decide) (e24 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e25 (anchors : AnchorCounts) : F 41942880 = 4880089 := b25 anchors (2097144,4880089) (by decide)

def r26 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
set_option maxRecDepth 250000 in
theorem b26 (anchors : AnchorCounts) : Good 41942880 r26 :=
  wideSeal 41942880 524286 9216 4880089 r26 ok9216 (by decide) (e25 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e26 (anchors : AnchorCounts) : F 42467166 = 4937398 := b26 anchors (524286,4937398) (by decide)

def r27 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851),(575999,5000558),(864684,5032102),(1048572,5052244),(1132808,5061419),(1382003,5088618),(1572858,5109559),(1613194,5113938),(1828414,5137403),(2027867,5159323),(2097144,5166863)]
set_option maxRecDepth 250000 in
theorem b27 (anchors : AnchorCounts) : Good 42467166 r27 :=
  wideSeal 42467166 2097144 9728 4937398 r27 ok9728 (by decide) (e26 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e27 (anchors : AnchorCounts) : F 44564310 = 5166863 := b27 anchors (2097144,5166863) (by decide)

def r28 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021),(597029,5231992),(734729,5247020),(862467,5260950),(980872,5273893),(1048572,5281322),(1059766,5282543),(1090888,5286005),(1193840,5297154),(1288606,5307546),(1376938,5317100),(1458147,5325971),(1533551,5334206),(1572858,5338482),(1603548,5341800),(1668097,5348845),(1727980,5355368),(1783425,5361437),(1835012,5367061),(1882816,5372301),(1927356,5377109),(1968224,5381494),(2005496,5385526),(2039768,5389323),(2072043,5392820),(2097144,5395526)]
set_option maxRecDepth 250000 in
theorem b28 (anchors : AnchorCounts) : Good 44564310 r28 :=
  wideSeal 44564310 2097144 9728 5166863 r28 ok9728 (by decide) (e27 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e28 (anchors : AnchorCounts) : F 46661454 = 5395526 := b28 anchors (2097144,5395526) (by decide)

def r29 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
set_option maxRecDepth 250000 in
theorem b29 (anchors : AnchorCounts) : Good 46661454 r29 :=
  wideSeal 46661454 524286 9728 5395526 r29 ok9728 (by decide) (e28 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e29 (anchors : AnchorCounts) : F 47185740 = 5452661 := b29 anchors (524286,5452661) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,5509882),(862545,5546699)]
set_option maxRecDepth 250000 in
theorem b30 (anchors : AnchorCounts) : Good 47185740 r30 :=
  wideSeal 47185740 862545 10240 5452661 r30 ok10240 (by decide) (e29 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e30 (anchors : AnchorCounts) : F 48048285 = 5546699 := b30 anchors (862545,5546699) (by decide)

def r31 : List (ℕ × ℕ) := [(494484,5965377),(926300,6012268)]
set_option maxRecDepth 250000 in
theorem b31 (anchors : AnchorCounts) : Good 51409830 r31 :=
  wideSeal 51409830 926300 10240 5911813 r31 ok10240 (by decide) (a4 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e31 (anchors : AnchorCounts) : F 52336130 = 6012268 := b31 anchors (926300,6012268) (by decide)

def r32 : List (ℕ × ℕ) := [(208256,7544974),(539729,7580265)]
set_option maxRecDepth 250000 in
theorem b32 (anchors : AnchorCounts) : Good 66376066 r32 :=
  wideSeal 66376066 539729 11776 7522641 r32 ok11776 (by decide) (a10 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e32 (anchors : AnchorCounts) : F 66915795 = 7580265 := b32 anchors (539729,7580265) (by decide)

def r33 : List (ℕ × ℕ) := [(477726,8215860),(1002012,8271700)]
set_option maxRecDepth 250000 in
theorem b33 (anchors : AnchorCounts) : Good 72398028 r33 :=
  wideSeal 72398028 1002012 12288 8165104 r33 ok12288 (by decide) (a12 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e33 (anchors : AnchorCounts) : F 73400040 = 8271700 := b33 anchors (1002012,8271700) (by decide)

def r34 : List (ℕ × ℕ) := [(217021,8294860)]
set_option maxRecDepth 250000 in
theorem b34 (anchors : AnchorCounts) : Good 73400040 r34 :=
  wideSeal 73400040 217021 12288 8271700 r34 ok12288 (by decide) (e33 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e34 (anchors : AnchorCounts) : F 73617061 = 8294860 := b34 anchors (217021,8294860) (by decide)

def r35 : List (ℕ × ℕ) := [(419964,8994588),(944250,9050065),(1157347,9072581),(1468536,9105494),(1992822,9161089)]
set_option maxRecDepth 250000 in
theorem b35 (anchors : AnchorCounts) : Good 79795794 r35 :=
  wideSeal 79795794 1992822 12800 8950090 r35 ok12800 (by decide) (a15 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e35 (anchors : AnchorCounts) : F 81788616 = 9161089 := b35 anchors (1992822,9161089) (by decide)

def r36 : List (ℕ × ℕ) := [(251733,9187710)]
set_option maxRecDepth 250000 in
theorem b36 (anchors : AnchorCounts) : Good 81788616 r36 :=
  wideSeal 81788616 251733 13312 9161089 r36 ok13312 (by decide) (e35 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e36 (anchors : AnchorCounts) : F 82040349 = 9187710 := b36 anchors (251733,9187710) (by decide)

def r37 : List (ℕ × ℕ) := [(196541,9852785)]
set_option maxRecDepth 250000 in
theorem b37 (anchors : AnchorCounts) : Good 88144950 r37 :=
  wideSeal 88144950 196541 13312 9832119 r37 ok13312 (by decide) (a18 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e37 (anchors : AnchorCounts) : F 88341491 = 9852785 := b37 anchors (196541,9852785) (by decide)

def r38 : List (ℕ × ℕ) := [(504330,10596785)]
set_option maxRecDepth 250000 in
theorem b38 (anchors : AnchorCounts) : Good 94915722 r38 :=
  wideSeal 94915722 504330 13824 10543867 r38 ok13824 (by decide) (a22 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e38 (anchors : AnchorCounts) : F 95420052 = 10596785 := b38 anchors (504330,10596785) (by decide)

def r39 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494),(964290,10697708)]
set_option maxRecDepth 250000 in
theorem b39 (anchors : AnchorCounts) : Good 95420052 r39 :=
  wideSeal 95420052 964290 14336 10596785 r39 ok14336 (by decide) (e38 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e39 (anchors : AnchorCounts) : F 96384342 = 10697708 := b39 anchors (964290,10697708) (by decide)

def r40 : List (ℕ × ℕ) := [(14037,10980895),(538323,11035806)]
set_option maxRecDepth 250000 in
theorem b40 (anchors : AnchorCounts) : Good 99076017 r40 :=
  wideSeal 99076017 538323 14336 10979465 r40 ok14336 (by decide) (a24 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e40 (anchors : AnchorCounts) : F 99614340 = 11035806 := b40 anchors (538323,11035806) (by decide)

def r41 : List (ℕ × ℕ) := [(524286,11090891),(690384,11108192),(1048572,11145640),(1572858,11200488),(1848927,11229265),(2097144,11255319)]
set_option maxRecDepth 250000 in
theorem b41 (anchors : AnchorCounts) : Good 99614340 r41 :=
  wideSeal 99614340 2097144 14336 11035806 r41 ok14336 (by decide) (e40 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e41 (anchors : AnchorCounts) : F 101711484 = 11255319 := b41 anchors (2097144,11255319) (by decide)

def r42 : List (ℕ × ℕ) := [(524286,11310080),(841440,11343268),(1048572,11364911)]
set_option maxRecDepth 250000 in
theorem b42 (anchors : AnchorCounts) : Good 101711484 r42 :=
  wideSeal 101711484 1048572 14336 11255319 r42 ok14336 (by decide) (e41 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e42 (anchors : AnchorCounts) : F 102760056 = 11364911 := b42 anchors (1048572,11364911) (by decide)

def r43 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643),(818895,11450429),(1048572,11474493),(1572858,11529141),(1783344,11551059),(2097144,11584003)]
set_option maxRecDepth 250000 in
theorem b43 (anchors : AnchorCounts) : Good 102760056 r43 :=
  wideSeal 102760056 2097144 14848 11364911 r43 ok14848 (by decide) (e42 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e43 (anchors : AnchorCounts) : F 104857200 = 11584003 := b43 anchors (2097144,11584003) (by decide)

def r44 : List (ℕ × ℕ) := [(524286,11638597),(591870,11645656),(1048572,11693363),(1443243,11734473),(1572858,11747921),(2097144,11802524)]
set_option maxRecDepth 250000 in
theorem b44 (anchors : AnchorCounts) : Good 104857200 r44 :=
  wideSeal 104857200 2097144 14848 11584003 r44 ok14848 (by decide) (e43 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e44 (anchors : AnchorCounts) : F 106954344 = 11802524 := b44 anchors (2097144,11802524) (by decide)

def r45 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351),(894675,11895976),(1048572,11912001),(1572858,11966522),(1598979,11969229),(2097144,12021153)]
set_option maxRecDepth 250000 in
theorem b45 (anchors : AnchorCounts) : Good 106954344 r45 :=
  wideSeal 106954344 2097144 14848 11802524 r45 ok14848 (by decide) (e44 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e45 (anchors : AnchorCounts) : F 109051488 = 12021153 := b45 anchors (2097144,12021153) (by decide)

def r46 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739),(779259,12102240),(1048572,12130252)]
set_option maxRecDepth 250000 in
theorem b46 (anchors : AnchorCounts) : Good 109051488 r46 :=
  wideSeal 109051488 1048572 14848 12021153 r46 ok14848 (by decide) (e45 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e46 (anchors : AnchorCounts) : F 110100060 = 12130252 := b46 anchors (1048572,12130252) (by decide)

def r47 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778),(850548,12218713),(1048572,12239455),(1357896,12271577),(1572858,12294098),(1833672,12321251),(2097144,12348746)]
set_option maxRecDepth 250000 in
theorem b47 (anchors : AnchorCounts) : Good 110100060 r47 :=
  wideSeal 110100060 2097144 15360 12130252 r47 ok15360 (by decide) (e46 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e47 (anchors : AnchorCounts) : F 112197204 = 12348746 := b47 anchors (2097144,12348746) (by decide)

def r48 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090),(602112,12411160),(992775,12451815),(1048572,12457634),(1358670,12489902),(1572858,12512144),(1701453,12525394),(2020881,12558576),(2097144,12566488)]
set_option maxRecDepth 250000 in
theorem b48 (anchors : AnchorCounts) : Good 112197204 r48 :=
  wideSeal 112197204 2097144 15360 12348746 r48 ok15360 (by decide) (e47 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e48 (anchors : AnchorCounts) : F 114294348 = 12566488 := b48 anchors (2097144,12566488) (by decide)

def r49 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901),(763554,12645916),(1008435,12671346),(1048572,12675567),(1237305,12695173),(1451748,12717528),(1572858,12730070),(1652943,12738372),(1840539,12757818),(2015553,12775908),(2097144,12784420)]
set_option maxRecDepth 250000 in
theorem b49 (anchors : AnchorCounts) : Good 114294348 r49 :=
  wideSeal 114294348 2097144 15360 12566488 r49 ok15360 (by decide) (e48 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e49 (anchors : AnchorCounts) : F 116391492 = 12784420 := b49 anchors (2097144,12784420) (by decide)

def r50 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636),(630597,12849594),(744393,12861441),(851016,12872459),(950178,12882748),(1042779,12892531),(1048572,12893111),(1130826,12901647),(1212870,12910144),(1289343,12918171),(1361586,12925629),(1400445,12929712),(1428708,12932640),(1491807,12939105),(1549992,12945127),(1572858,12947500)]
set_option maxRecDepth 250000 in
theorem b50 (anchors : AnchorCounts) : Good 116391492 r50 :=
  wideSeal 116391492 1572858 15360 12784420 r50 ok15360 (by decide) (e49 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e50 (anchors : AnchorCounts) : F 117964350 = 12947500 := b50 anchors (1572858,12947500) (by decide)

def r51 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029),(526215,13002228),(545241,13004187),(562872,13006038),(579531,13007743),(594876,13009324),(609105,13010826),(622623,13012229),(635250,13013550),(647139,13014794),(658335,13015973),(668946,13017052),(678657,13018055),(687684,13018986),(696063,13019852),(703857,13020660),(711129,13021426),(718023,13022157),(724602,13022798),(730371,13023405),(735834,13023981),(741018,13024540),(746049,13025054),(750675,13025530),(754959,13025983),(759036,13026387),(762672,13026755),(765984,13027102),(769107,13027418),(771951,13027717),(774642,13027996),(777153,13028239),(779340,13028475),(781464,13028711),(783588,13028928),(785541,13029120),(787269,13029301),(788898,13029470),(790419,13029635),(791904,13029785),(793254,13029936),(794613,13030083),(795936,13030227),(797232,13030361),(798438,13030480),(799509,13030590),(800499,13030694),(801435,13030799),(802380,13030897),(803262,13030995),(804144,13031086),(804963,13031172),(805737,13031263),(806556,13031351),(807348,13031437),(808122,13031518),(808851,13031585),(809454,13031655),(810084,13031721),(810678,13031783),(811236,13031844),(811785,13031900),(812289,13031958),(812811,13032012),(813297,13032058),(813711,13032100),(814089,13032127),(814332,13032152),(814557,13032182),(814827,13032204),(815025,13032220),(815169,13032234),(815295,13032248),(815421,13032260),(815529,13032270),(815619,13032276),(815673,13032280),(815709,13032283),(815736,13032288),(815781,13032291),(815808,13032294),(815835,13032298),(815871,13032301),(815898,13032303),(815916,13032305),(815934,13032307),(815952,13032310),(815979,13032314),(816015,13032316),(816033,13032318),(816051,13032321),(816078,13032324),(816105,13032330),(816159,13032333),(816186,13032337),(816222,13032342),(816267,13032351),(816348,13032361),(816438,13032372),(816537,13032383),(816636,13032390),(816699,13032397),(816762,13032405),(816834,13032415),(816924,13032426),(817023,13032439),(817140,13032453),(817266,13032464),(817365,13032482),(817527,13032504),(817725,13032521),(817878,13032536),(818013,13032554),(818175,13032572),(818337,13032588),(818481,13032609),(818670,13032633),(818886,13032664),(819165,13032690),(819399,13032714),(819615,13032731),(819768,13032746),(819903,13032758),(820011,13032774),(820155,13032784),(820245,13032799),(820380,13032818),(820551,13032833),(820686,13032847),(820812,13032867),(820992,13032884),(821145,13032897),(821262,13032908),(821361,13032915),(821424,13032917)]
set_option maxRecDepth 250000 in
theorem b51 (anchors : AnchorCounts) : Good 117964350 r51 :=
  wideSeal 117964350 821424 15872 12947500 r51 ok15872 (by decide) (e50 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e51 (anchors : AnchorCounts) : F 118785774 = 13032917 := b51 anchors (821424,13032917) (by decide)

def r52 : List (ℕ × ℕ) := [(375675,28658896),(899961,28711089)]
set_option maxRecDepth 250000 in
theorem b52 (anchors : AnchorCounts) : Good 272777331 r52 :=
  wideSeal 272777331 899961 23552 28621503 r52 ok23552 (by decide) (a63 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e52 (anchors : AnchorCounts) : F 273677292 = 28711089 := b52 anchors (899961,28711089) (by decide)

def r53 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244),(1048572,28815351),(1572858,28867608),(1588213,28869152),(2097144,28919775)]
set_option maxRecDepth 250000 in
theorem b53 (anchors : AnchorCounts) : Good 273677292 r53 :=
  wideSeal 273677292 2097144 23552 28711089 r53 ok23552 (by decide) (e52 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e53 (anchors : AnchorCounts) : F 275774436 = 28919775 := b53 anchors (2097144,28919775) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,28971961),(634479,28982951),(1048572,29024185),(1572858,29076087)]
set_option maxRecDepth 250000 in
theorem b54 (anchors : AnchorCounts) : Good 275774436 r54 :=
  wideSeal 275774436 1572858 23552 28919775 r54 ok23552 (by decide) (e53 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e54 (anchors : AnchorCounts) : F 277347294 = 29076087 := b54 anchors (1572858,29076087) (by decide)

def r55 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223),(1048572,29180250),(1162280,29191500),(1572858,29232250),(2097144,29284427)]
set_option maxRecDepth 250000 in
theorem b55 (anchors : AnchorCounts) : Good 277347294 r55 :=
  wideSeal 277347294 2097144 24064 29076087 r55 ok24064 (by decide) (e54 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e55 (anchors : AnchorCounts) : F 279444438 = 29284427 := b55 anchors (2097144,29284427) (by decide)

def r56 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371),(934888,29377179),(1048572,29388415),(1572858,29440482),(1790734,29462189),(2097144,29492599)]
set_option maxRecDepth 250000 in
theorem b56 (anchors : AnchorCounts) : Good 279444438 r56 :=
  wideSeal 279444438 2097144 24064 29284427 r56 ok24064 (by decide) (e55 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e56 (anchors : AnchorCounts) : F 281541582 = 29492599 := b56 anchors (2097144,29492599) (by decide)

def r57 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608),(1048572,29596603),(1262486,29617767),(1572858,29648573),(1979176,29688920),(2097144,29700569)]
set_option maxRecDepth 250000 in
theorem b57 (anchors : AnchorCounts) : Good 281541582 r57 :=
  wideSeal 281541582 2097144 24064 29492599 r57 ok24064 (by decide) (e56 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e57 (anchors : AnchorCounts) : F 283638726 = 29700569 := b57 anchors (2097144,29700569) (by decide)

def r58 : List (ℕ × ℕ) := [(524286,29752695),(557985,29755993),(1048572,29804652),(1195179,29819218),(1572858,29856593),(1795816,29878629),(2097144,29908507)]
set_option maxRecDepth 250000 in
theorem b58 (anchors : AnchorCounts) : Good 283638726 r58 :=
  wideSeal 283638726 2097144 24064 29700569 r58 ok24064 (by decide) (e57 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e58 (anchors : AnchorCounts) : F 285735870 = 29908507 := b58 anchors (2097144,29908507) (by decide)

def r59 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594),(794830,29987462),(1048572,30012683),(1296990,30037296),(1572858,30064507),(1770413,30084238),(2097144,30116570)]
set_option maxRecDepth 250000 in
theorem b59 (anchors : AnchorCounts) : Good 285735870 r59 :=
  wideSeal 285735870 2097144 24064 29908507 r59 ok24064 (by decide) (e58 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e59 (anchors : AnchorCounts) : F 287833014 = 30116570 := b59 anchors (2097144,30116570) (by decide)

def r60 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588),(538596,30170060),(934527,30209289),(1048572,30220607),(1307203,30246151),(1572858,30272457)]
set_option maxRecDepth 250000 in
theorem b60 (anchors : AnchorCounts) : Good 287833014 r60 :=
  wideSeal 287833014 1572858 24064 30116570 r60 ok24064 (by decide) (e59 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e60 (anchors : AnchorCounts) : F 289405872 = 30272457 := b60 anchors (1572858,30272457) (by decide)

def r61 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533),(725784,30344458),(1018450,30373577),(1048572,30376530),(1295081,30400808),(1553775,30426533),(1572858,30428397),(1798163,30450764),(2028357,30473651),(2097144,30480538)]
set_option maxRecDepth 250000 in
theorem b61 (anchors : AnchorCounts) : Good 289405872 r61 :=
  wideSeal 289405872 2097144 24301 30272457 r61 ok24301 (by decide) (e60 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e61 (anchors : AnchorCounts) : F 291503016 = 30480538 := b61 anchors (2097144,30480538) (by decide)

def r62 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532),(547583,30534789),(729451,30552692),(899529,30569641),(1048572,30584309),(1060545,30585472),(1210939,30600338),(1352166,30614459),(1486316,30627635),(1572858,30636080),(1611488,30639952),(1728499,30651541),(1838595,30662563),(1943304,30672916),(2041657,30682621),(2097144,30688095)]
set_option maxRecDepth 250000 in
theorem b62 (anchors : AnchorCounts) : Good 291503016 r62 :=
  wideSeal 291503016 2097144 24301 30480538 r62 ok24301 (by decide) (e61 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e62 (anchors : AnchorCounts) : F 293600160 = 30688095 := b62 anchors (2097144,30688095) (by decide)

def r63 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869),(544210,30741905),(599909,30747435),(652444,30752648),(701967,30757459),(747672,30761943),(790270,30766158),(830312,30770146),(868198,30773949),(904327,30777576),(938783,30780985),(971169,30784213),(1001835,30787306),(1031218,30790232),(1048572,30791925),(1059015,30792989),(1085207,30795543),(1109470,30797979),(1132612,30800282),(1154490,30802430),(1174896,30804443),(1194020,30806373),(1212355,30808150),(1229236,30809827),(1245168,30811413),(1260235,30812913),(1274485,30814314),(1287794,30815656),(1300543,30816904),(1312399,30818117),(1323923,30819267),(1334848,30820373),(1345355,30821418),(1355282,30822405),(1364659,30823330),(1373446,30824219),(1381892,30825029),(1389587,30825819),(1397092,30826565),(1404179,30827305),(1411209,30827977),(1417593,30828604),(1423549,30829180),(1429021,30829727),(1434218,30830248),(1439167,30830743),(1443870,30831214),(1448344,30831663),(1452610,30832052),(1456305,30832414),(1459744,30832777),(1463193,30833101),(1466271,30833411),(1469216,30833703),(1471990,30833979),(1474612,30834225),(1476949,30834460),(1479181,30834682),(1481290,30834903),(1483390,30835115),(1485404,30835311),(1487266,30835503),(1489090,30835675),(1490724,30835832),(1492215,30835981),(1493631,30836122),(1494970,30836263),(1496310,30836393),(1497545,30836511),(1498666,30836613),(1499635,30836705),(1500509,30836797),(1501383,30836891),(1502276,30836982),(1503140,30837074),(1504014,30837164),(1504869,30837253),(1505715,30837339),(1506532,30837416),(1507263,30837490),(1507966,30837569),(1508717,30837645),(1509439,30837718),(1510132,30837789),(1510807,30837847),(1511358,30837908),(1511937,30837959),(1512422,30838002),(1512830,30838046),(1513248,30838092),(1513685,30838130),(1514046,30838168),(1514407,30838202),(1514730,30838231),(1515006,30838254),(1515224,30838277),(1515443,30838300),(1515661,30838319),(1515842,30838342),(1516060,30838361),(1516241,30838375),(1516374,30838390),(1516516,30838408),(1516687,30838422),(1516820,30838439),(1516982,30838453),(1517115,30838470),(1517276,30838485),(1517419,30838503),(1517590,30838522),(1517770,30838535),(1517894,30838544),(1517979,30838552),(1518055,30838559),(1518122,30838567),(1518198,30838580),(1518321,30838589),(1518407,30838598),(1518492,30838602),(1518530,30838605),(1518559,30838608),(1518587,30838610),(1518606,30838611)]
set_option maxRecDepth 250000 in
theorem b63 (anchors : AnchorCounts) : Good 293600160 r63 :=
  wideSeal 293600160 1518606 24301 30688095 r63 ok24301 (by decide) (e62 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e63 (anchors : AnchorCounts) : F 295118766 = 30838611 := b63 anchors (1518606,30838611) (by decide)

set_option maxRecDepth 250000 in
theorem q16_1 (anchors : AnchorCounts) : Nat.primeCounting' 286167 = 24931 :=
  read (n := 286167) (b0 anchors (143083,22232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_2 (anchors : AnchorCounts) : Nat.primeCounting' 685063 = 55438 :=
  read (n := 685063) (b0 anchors (342531,52739) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_3 (anchors : AnchorCounts) : Nat.primeCounting' 1173175 = 90991 :=
  read (n := 1173175) (b1 anchors (62301,88292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_4 (anchors : AnchorCounts) : Nat.primeCounting' 1742023 = 131039 :=
  read (n := 1742023) (b1 anchors (346725,128340) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_5 (anchors : AnchorCounts) : Nat.primeCounting' 2382791 = 175121 :=
  read (n := 2382791) (b2 anchors (142823,172422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_6 (anchors : AnchorCounts) : Nat.primeCounting' 3088103 = 222704 :=
  read (n := 3088103) (b2 anchors (495479,220005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_7 (anchors : AnchorCounts) : Nat.primeCounting' 3849431 = 273286 :=
  read (n := 3849431) (b2 anchors (876143,270587) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_8 (anchors : AnchorCounts) : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b3 anchors (232227,323547) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_9 (anchors : AnchorCounts) : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b3 anchors (655907,378497) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_10 (anchors : AnchorCounts) : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b4 anchors (46935,434779) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_11 (anchors : AnchorCounts) : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b4 anchors (497191,492060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_12 (anchors : AnchorCounts) : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b4 anchors (955439,549761) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_13 (anchors : AnchorCounts) : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b4 anchors (1417047,607542) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_14 (anchors : AnchorCounts) : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b5 anchors (306437,665012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_15 (anchors : AnchorCounts) : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b5 anchors (766197,721957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_16 (anchors : AnchorCounts) : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b5 anchors (1221757,778032) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_17 (anchors : AnchorCounts) : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b6 anchors (97499,833041) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_18 (anchors : AnchorCounts) : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b6 anchors (537571,886567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_19 (anchors : AnchorCounts) : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b6 anchors (965779,938634) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_20 (anchors : AnchorCounts) : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b6 anchors (1382315,989022) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_21 (anchors : AnchorCounts) : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b6 anchors (1785419,1037655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_22 (anchors : AnchorCounts) : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b7 anchors (77339,1084455) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_23 (anchors : AnchorCounts) : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b7 anchors (451739,1129492) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_24 (anchors : AnchorCounts) : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b7 anchors (812035,1172591) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_25 (anchors : AnchorCounts) : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b7 anchors (1156827,1213752) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_26 (anchors : AnchorCounts) : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b7 anchors (1486115,1252941) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_27 (anchors : AnchorCounts) : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b7 anchors (1799627,1290264) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_28 (anchors : AnchorCounts) : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b8 anchors (1067,1325659) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_29 (anchors : AnchorCounts) : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b8 anchors (284227,1359240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_30 (anchors : AnchorCounts) : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b8 anchors (552875,1391148) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_31 (anchors : AnchorCounts) : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b8 anchors (808139,1421189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_32 (anchors : AnchorCounts) : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b8 anchors (1048467,1449598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_33 (anchors : AnchorCounts) : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b8 anchors (1275739,1476358) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_34 (anchors : AnchorCounts) : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b8 anchors (1489819,1501549) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_35 (anchors : AnchorCounts) : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b8 anchors (1691347,1525314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_36 (anchors : AnchorCounts) : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b8 anchors (1881467,1547708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_37 (anchors : AnchorCounts) : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b8 anchors (2060619,1568682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_38 (anchors : AnchorCounts) : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b9 anchors (131267,1588241) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_39 (anchors : AnchorCounts) : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b9 anchors (287739,1606610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_40 (anchors : AnchorCounts) : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b9 anchors (434691,1623869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_41 (anchors : AnchorCounts) : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b10 anchors (48477,1640000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_42 (anchors : AnchorCounts) : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b10 anchors (177525,1655191) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_43 (anchors : AnchorCounts) : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b10 anchors (299053,1669347) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_44 (anchors : AnchorCounts) : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b10 anchors (412301,1682622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_45 (anchors : AnchorCounts) : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b10 anchors (518501,1695048) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_46 (anchors : AnchorCounts) : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b10 anchors (617909,1706648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_47 (anchors : AnchorCounts) : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b10 anchors (710709,1717509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_48 (anchors : AnchorCounts) : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b10 anchors (797597,1727637) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_49 (anchors : AnchorCounts) : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b10 anchors (878621,1737100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_50 (anchors : AnchorCounts) : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b10 anchors (954325,1745897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_51 (anchors : AnchorCounts) : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b10 anchors (1024701,1754116) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_52 (anchors : AnchorCounts) : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b10 anchors (1090453,1761794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_53 (anchors : AnchorCounts) : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b10 anchors (1151877,1768975) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_54 (anchors : AnchorCounts) : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b10 anchors (1209325,1775674) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_55 (anchors : AnchorCounts) : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b10 anchors (1262917,1781902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_56 (anchors : AnchorCounts) : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b10 anchors (1312741,1787641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_57 (anchors : AnchorCounts) : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b10 anchors (1358653,1793021) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_58 (anchors : AnchorCounts) : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b10 anchors (1401693,1798005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_59 (anchors : AnchorCounts) : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b10 anchors (1441565,1802624) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_60 (anchors : AnchorCounts) : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b10 anchors (1478517,1806890) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_61 (anchors : AnchorCounts) : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b10 anchors (1512645,1810823) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_62 (anchors : AnchorCounts) : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b10 anchors (1544109,1814541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_63 (anchors : AnchorCounts) : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b10 anchors (1573853,1818058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_64 (anchors : AnchorCounts) : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b10 anchors (1601989,1821287) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_65 (anchors : AnchorCounts) : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b10 anchors (1627821,1824240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_66 (anchors : AnchorCounts) : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b10 anchors (1651445,1826994) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_67 (anchors : AnchorCounts) : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b10 anchors (1673477,1829558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_68 (anchors : AnchorCounts) : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b10 anchors (1693989,1831957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_69 (anchors : AnchorCounts) : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b10 anchors (1713181,1834178) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_70 (anchors : AnchorCounts) : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b10 anchors (1730949,1836260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_71 (anchors : AnchorCounts) : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b10 anchors (1747605,1838208) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_72 (anchors : AnchorCounts) : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b10 anchors (1763189,1840060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_73 (anchors : AnchorCounts) : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b10 anchors (1778005,1841709) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_74 (anchors : AnchorCounts) : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b10 anchors (1791197,1843230) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_75 (anchors : AnchorCounts) : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b10 anchors (1803365,1844631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_76 (anchors : AnchorCounts) : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b10 anchors (1814573,1845937) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_77 (anchors : AnchorCounts) : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b10 anchors (1825021,1847196) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_78 (anchors : AnchorCounts) : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b10 anchors (1835093,1848384) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_79 (anchors : AnchorCounts) : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b10 anchors (1844597,1849502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_80 (anchors : AnchorCounts) : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b10 anchors (1853541,1850535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_81 (anchors : AnchorCounts) : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b10 anchors (1861805,1851509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_82 (anchors : AnchorCounts) : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b10 anchors (1869597,1852452) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_83 (anchors : AnchorCounts) : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b10 anchors (1877141,1853313) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_84 (anchors : AnchorCounts) : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b10 anchors (1884029,1854111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_85 (anchors : AnchorCounts) : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b10 anchors (1890413,1854874) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_86 (anchors : AnchorCounts) : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b10 anchors (1896517,1855594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_87 (anchors : AnchorCounts) : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b10 anchors (1902277,1856283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_88 (anchors : AnchorCounts) : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b10 anchors (1907789,1856921) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_89 (anchors : AnchorCounts) : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b10 anchors (1912893,1857512) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_90 (anchors : AnchorCounts) : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b10 anchors (1917621,1858065) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_91 (anchors : AnchorCounts) : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b10 anchors (1922045,1858572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_92 (anchors : AnchorCounts) : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b10 anchors (1926101,1859051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_93 (anchors : AnchorCounts) : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b10 anchors (1929933,1859495) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_94 (anchors : AnchorCounts) : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b10 anchors (1933485,1859923) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_95 (anchors : AnchorCounts) : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b10 anchors (1936909,1860346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_96 (anchors : AnchorCounts) : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b10 anchors (1940293,1860734) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_97 (anchors : AnchorCounts) : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b10 anchors (1943397,1861084) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_98 (anchors : AnchorCounts) : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b10 anchors (1946197,1861397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_99 (anchors : AnchorCounts) : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b10 anchors (1948701,1861685) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_100 (anchors : AnchorCounts) : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b10 anchors (1951005,1861938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_101 (anchors : AnchorCounts) : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b10 anchors (1953029,1862192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_102 (anchors : AnchorCounts) : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b10 anchors (1955061,1862413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_103 (anchors : AnchorCounts) : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b10 anchors (1956829,1862629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_104 (anchors : AnchorCounts) : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b10 anchors (1958557,1862841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_105 (anchors : AnchorCounts) : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b10 anchors (1960253,1863044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_106 (anchors : AnchorCounts) : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b10 anchors (1961877,1863233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_107 (anchors : AnchorCounts) : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b10 anchors (1963389,1863400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_108 (anchors : AnchorCounts) : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b10 anchors (1964725,1863575) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_109 (anchors : AnchorCounts) : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b10 anchors (1966125,1863745) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_110 (anchors : AnchorCounts) : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b10 anchors (1967485,1863910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_111 (anchors : AnchorCounts) : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b10 anchors (1968805,1864054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_112 (anchors : AnchorCounts) : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b10 anchors (1969957,1864183) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_113 (anchors : AnchorCounts) : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b10 anchors (1970989,1864299) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_114 (anchors : AnchorCounts) : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b10 anchors (1971917,1864418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_115 (anchors : AnchorCounts) : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b10 anchors (1972869,1864521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_116 (anchors : AnchorCounts) : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b10 anchors (1973693,1864607) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_117 (anchors : AnchorCounts) : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b10 anchors (1974381,1864683) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_118 (anchors : AnchorCounts) : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b10 anchors (1974989,1864750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_119 (anchors : AnchorCounts) : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b10 anchors (1975525,1864806) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_120 (anchors : AnchorCounts) : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b10 anchors (1975973,1864854) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_121 (anchors : AnchorCounts) : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b10 anchors (1976357,1864901) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_122 (anchors : AnchorCounts) : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b10 anchors (1976733,1864946) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_123 (anchors : AnchorCounts) : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b10 anchors (1977093,1864985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_124 (anchors : AnchorCounts) : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b10 anchors (1977405,1865012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_125 (anchors : AnchorCounts) : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b10 anchors (1977621,1865044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_126 (anchors : AnchorCounts) : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b10 anchors (1977877,1865077) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_127 (anchors : AnchorCounts) : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b10 anchors (1978141,1865108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_128 (anchors : AnchorCounts) : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b10 anchors (1978389,1865135) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_129 (anchors : AnchorCounts) : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b10 anchors (1978605,1865162) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_130 (anchors : AnchorCounts) : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b10 anchors (1978821,1865187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_131 (anchors : AnchorCounts) : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b10 anchors (1979021,1865215) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_132 (anchors : AnchorCounts) : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b10 anchors (1979245,1865245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_133 (anchors : AnchorCounts) : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b10 anchors (1979485,1865262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_134 (anchors : AnchorCounts) : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b10 anchors (1979621,1865277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_135 (anchors : AnchorCounts) : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b10 anchors (1979741,1865295) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_136 (anchors : AnchorCounts) : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b10 anchors (1979885,1865315) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_137 (anchors : AnchorCounts) : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b10 anchors (1980045,1865334) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_138 (anchors : AnchorCounts) : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b10 anchors (1980197,1865353) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_139 (anchors : AnchorCounts) : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b10 anchors (1980349,1865367) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_140 (anchors : AnchorCounts) : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b10 anchors (1980461,1865380) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_141 (anchors : AnchorCounts) : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b10 anchors (1980565,1865392) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_142 (anchors : AnchorCounts) : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b10 anchors (1980661,1865400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_143 (anchors : AnchorCounts) : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b10 anchors (1980725,1865408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_144 (anchors : AnchorCounts) : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b10 anchors (1980789,1865416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_145 (anchors : AnchorCounts) : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b10 anchors (1980853,1865425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_146 (anchors : AnchorCounts) : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b10 anchors (1980925,1865436) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_147 (anchors : AnchorCounts) : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b10 anchors (1981013,1865443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_148 (anchors : AnchorCounts) : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b10 anchors (1981069,1865453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_149 (anchors : AnchorCounts) : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b10 anchors (1981149,1865465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_150 (anchors : AnchorCounts) : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b10 anchors (1981245,1865477) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_151 (anchors : AnchorCounts) : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b10 anchors (1981341,1865484) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_152 (anchors : AnchorCounts) : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b10 anchors (1981397,1865491) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_153 (anchors : AnchorCounts) : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b10 anchors (1981453,1865496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_154 (anchors : AnchorCounts) : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b10 anchors (1981493,1865502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_155 (anchors : AnchorCounts) : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b10 anchors (1981541,1865506) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_156 (anchors : AnchorCounts) : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b10 anchors (1981573,1865510) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_157 (anchors : AnchorCounts) : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b10 anchors (1981605,1865518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_158 (anchors : AnchorCounts) : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b10 anchors (1981669,1865528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_159 (anchors : AnchorCounts) : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b10 anchors (1981749,1865537) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_160 (anchors : AnchorCounts) : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b10 anchors (1981821,1865545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_161 (anchors : AnchorCounts) : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b10 anchors (1981885,1865553) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_162 (anchors : AnchorCounts) : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b10 anchors (1981949,1865556) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_163 (anchors : AnchorCounts) : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b10 anchors (1981973,1865558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_164 (anchors : AnchorCounts) : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b10 anchors (1981989,1865560) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_165 (anchors : AnchorCounts) : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b10 anchors (1982005,1865562) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_166 (anchors : AnchorCounts) : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b10 anchors (1982021,1865564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_167 (anchors : AnchorCounts) : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b10 anchors (1982037,1865566) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_168 (anchors : AnchorCounts) : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b10 anchors (1982053,1865568) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_169 (anchors : AnchorCounts) : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b10 anchors (1982069,1865571) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_170 (anchors : AnchorCounts) : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b10 anchors (1982093,1865576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_171 (anchors : AnchorCounts) : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b10 anchors (1982133,1865581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_172 (anchors : AnchorCounts) : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b10 anchors (1982173,1865586) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_173 (anchors : AnchorCounts) : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b10 anchors (1982213,1865592) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_174 (anchors : AnchorCounts) : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b10 anchors (1982261,1865599) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_175 (anchors : AnchorCounts) : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b10 anchors (1982317,1865605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_176 (anchors : AnchorCounts) : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b10 anchors (1982365,1865609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_177 (anchors : AnchorCounts) : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b10 anchors (1982397,1865611) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_178 (anchors : AnchorCounts) : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b10 anchors (1982413,1865613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_179 (anchors : AnchorCounts) : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b10 anchors (1982429,1865616) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_180 (anchors : AnchorCounts) : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b10 anchors (1982453,1865619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_181 (anchors : AnchorCounts) : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b10 anchors (1982477,1865620) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_182 (anchors : AnchorCounts) : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b10 anchors (1982485,1865621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_183 (anchors : AnchorCounts) : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b10 anchors (1982493,1865622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_1 (anchors : AnchorCounts) : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 anchors (279880,119034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_2 (anchors : AnchorCounts) : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b2 anchors (790324,259214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_3 (anchors : AnchorCounts) : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b3 anchors (933282,414051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_4 (anchors : AnchorCounts) : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b4 anchors (1200825,580583) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_5 (anchors : AnchorCounts) : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b5 anchors (1043489,756056) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_6 (anchors : AnchorCounts) : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b6 anchors (962151,938197) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_7 (anchors : AnchorCounts) : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b7 anchors (413206,1124903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_8 (anchors : AnchorCounts) : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b7 anchors (2000207,1314108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_9 (anchors : AnchorCounts) : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b8 anchors (1511305,1504069) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_10 (anchors : AnchorCounts) : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b10 anchors (504544,1693425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_11 (anchors : AnchorCounts) : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b11 anchors (16926,1880891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_12 (anchors : AnchorCounts) : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (a0 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_13 (anchors : AnchorCounts) : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (a1 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_14 (anchors : AnchorCounts) : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (a2 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_15 (anchors : AnchorCounts) : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b14 anchors (435213,2591310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_16 (anchors : AnchorCounts) : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b15 anchors (833230,2755710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_17 (anchors : AnchorCounts) : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b16 anchors (133486,2913717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_18 (anchors : AnchorCounts) : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (a3 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_19 (anchors : AnchorCounts) : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b18 anchors (1192220,3210262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_20 (anchors : AnchorCounts) : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b19 anchors (327176,3348545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_21 (anchors : AnchorCounts) : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b19 anchors (1502582,3480088) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_22 (anchors : AnchorCounts) : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b20 anchors (1047839,3604998) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_23 (anchors : AnchorCounts) : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b21 anchors (12430,3723234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_24 (anchors : AnchorCounts) : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b21 anchors (1017436,3835033) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_25 (anchors : AnchorCounts) : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b21 anchors (1967728,3940713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_26 (anchors : AnchorCounts) : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b22 anchors (768864,4040390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_27 (anchors : AnchorCounts) : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b22 anchors (1616118,4134242) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_28 (anchors : AnchorCounts) : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b23 anchors (316716,4222496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_29 (anchors : AnchorCounts) : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b23 anchors (1066875,4305404) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_30 (anchors : AnchorCounts) : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b23 anchors (1771593,4383125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_31 (anchors : AnchorCounts) : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b24 anchors (335078,4456111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_32 (anchors : AnchorCounts) : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b24 anchors (955459,4524314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_33 (anchors : AnchorCounts) : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b24 anchors (1535184,4587988) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_34 (anchors : AnchorCounts) : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b24 anchors (2076413,4647520) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_35 (anchors : AnchorCounts) : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b25 anchors (485291,4703080) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_36 (anchors : AnchorCounts) : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b25 anchors (957551,4755110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_37 (anchors : AnchorCounts) : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b25 anchors (1399806,4803602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_38 (anchors : AnchorCounts) : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b25 anchors (1811988,4848793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_39 (anchors : AnchorCounts) : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b26 anchors (98968,4890949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_40 (anchors : AnchorCounts) : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b26 anchors (457294,4930147) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_41 (anchors : AnchorCounts) : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b27 anchors (266191,4966595) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_42 (anchors : AnchorCounts) : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b27 anchors (575999,5000558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_43 (anchors : AnchorCounts) : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b27 anchors (864684,5032102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_44 (anchors : AnchorCounts) : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b27 anchors (1132808,5061419) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_45 (anchors : AnchorCounts) : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b27 anchors (1382003,5088618) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_46 (anchors : AnchorCounts) : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b27 anchors (1613194,5113938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_47 (anchors : AnchorCounts) : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b27 anchors (1828414,5137403) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_48 (anchors : AnchorCounts) : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b27 anchors (2027867,5159323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_49 (anchors : AnchorCounts) : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b28 anchors (117043,5179684) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_50 (anchors : AnchorCounts) : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b28 anchors (290111,5198433) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_51 (anchors : AnchorCounts) : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b28 anchors (449478,5215792) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_52 (anchors : AnchorCounts) : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b28 anchors (597029,5231992) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_53 (anchors : AnchorCounts) : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b28 anchors (734729,5247020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_54 (anchors : AnchorCounts) : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b28 anchors (862467,5260950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_55 (anchors : AnchorCounts) : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b28 anchors (980872,5273893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_56 (anchors : AnchorCounts) : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b28 anchors (1090888,5286005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_57 (anchors : AnchorCounts) : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b28 anchors (1193840,5297154) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_58 (anchors : AnchorCounts) : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b28 anchors (1288606,5307546) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_59 (anchors : AnchorCounts) : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b28 anchors (1376938,5317100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_60 (anchors : AnchorCounts) : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b28 anchors (1458147,5325971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_61 (anchors : AnchorCounts) : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b28 anchors (1533551,5334206) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_62 (anchors : AnchorCounts) : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b28 anchors (1603548,5341800) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_63 (anchors : AnchorCounts) : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b28 anchors (1668097,5348845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_64 (anchors : AnchorCounts) : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b28 anchors (1727980,5355368) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_65 (anchors : AnchorCounts) : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b28 anchors (1783425,5361437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_66 (anchors : AnchorCounts) : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b28 anchors (1835012,5367061) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_67 (anchors : AnchorCounts) : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b28 anchors (1882816,5372301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_68 (anchors : AnchorCounts) : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b28 anchors (1927356,5377109) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_69 (anchors : AnchorCounts) : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b28 anchors (1968224,5381494) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_70 (anchors : AnchorCounts) : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b28 anchors (2005496,5385526) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_71 (anchors : AnchorCounts) : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b28 anchors (2039768,5389323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_72 (anchors : AnchorCounts) : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b28 anchors (2072043,5392820) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_73 (anchors : AnchorCounts) : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b29 anchors (4623,5396054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_74 (anchors : AnchorCounts) : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b29 anchors (32112,5399087) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_75 (anchors : AnchorCounts) : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b29 anchors (57893,5401860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_76 (anchors : AnchorCounts) : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b29 anchors (81463,5404474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_77 (anchors : AnchorCounts) : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b29 anchors (103682,5406883) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_78 (anchors : AnchorCounts) : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b29 anchors (124159,5409098) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_79 (anchors : AnchorCounts) : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b29 anchors (142986,5411117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_80 (anchors : AnchorCounts) : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b29 anchors (160148,5413001) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_81 (anchors : AnchorCounts) : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b29 anchors (176162,5414740) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_82 (anchors : AnchorCounts) : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b29 anchors (190943,5416312) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_83 (anchors : AnchorCounts) : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b29 anchors (204305,5417771) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_84 (anchors : AnchorCounts) : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b29 anchors (216707,5419133) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_85 (anchors : AnchorCounts) : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b29 anchors (228284,5420373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_86 (anchors : AnchorCounts) : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b29 anchors (238824,5421493) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_87 (anchors : AnchorCounts) : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b29 anchors (248344,5422577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_88 (anchors : AnchorCounts) : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b29 anchors (257558,5423570) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_89 (anchors : AnchorCounts) : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b29 anchors (265998,5424487) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_90 (anchors : AnchorCounts) : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b29 anchors (273793,5425333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_91 (anchors : AnchorCounts) : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b29 anchors (280984,5426131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_92 (anchors : AnchorCounts) : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b29 anchors (287767,5426889) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_93 (anchors : AnchorCounts) : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b29 anchors (294210,5427596) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_94 (anchors : AnchorCounts) : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b29 anchors (300219,5428267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_95 (anchors : AnchorCounts) : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b29 anchors (305923,5428894) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_96 (anchors : AnchorCounts) : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b29 anchors (311252,5429459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_97 (anchors : AnchorCounts) : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b29 anchors (316055,5429963) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_98 (anchors : AnchorCounts) : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b29 anchors (320339,5430453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_99 (anchors : AnchorCounts) : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b29 anchors (324504,5430896) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_100 (anchors : AnchorCounts) : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b29 anchors (328269,5431301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_101 (anchors : AnchorCounts) : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b29 anchors (331712,5431668) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_102 (anchors : AnchorCounts) : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b29 anchors (334831,5432013) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_103 (anchors : AnchorCounts) : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b29 anchors (337764,5432322) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_104 (anchors : AnchorCounts) : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b29 anchors (340390,5432622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_105 (anchors : AnchorCounts) : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b29 anchors (342940,5432898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_106 (anchors : AnchorCounts) : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b29 anchors (345286,5433138) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_107 (anchors : AnchorCounts) : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b29 anchors (347326,5433369) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_108 (anchors : AnchorCounts) : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b29 anchors (349290,5433588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_109 (anchors : AnchorCounts) : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b29 anchors (351151,5433819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_110 (anchors : AnchorCounts) : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b29 anchors (353115,5434045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_111 (anchors : AnchorCounts) : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b29 anchors (355036,5434256) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_112 (anchors : AnchorCounts) : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b29 anchors (356829,5434460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_113 (anchors : AnchorCounts) : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b29 anchors (358563,5434647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_114 (anchors : AnchorCounts) : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b29 anchors (360153,5434813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_115 (anchors : AnchorCounts) : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b29 anchors (361564,5434965) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_116 (anchors : AnchorCounts) : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b29 anchors (362856,5435111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_117 (anchors : AnchorCounts) : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b29 anchors (364097,5435232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_118 (anchors : AnchorCounts) : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b29 anchors (365125,5435352) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_119 (anchors : AnchorCounts) : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b29 anchors (366145,5435466) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_120 (anchors : AnchorCounts) : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b29 anchors (367114,5435576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_121 (anchors : AnchorCounts) : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b29 anchors (368049,5435680) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_122 (anchors : AnchorCounts) : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b29 anchors (368933,5435789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_123 (anchors : AnchorCounts) : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b29 anchors (369860,5435898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_124 (anchors : AnchorCounts) : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b29 anchors (370786,5435997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_125 (anchors : AnchorCounts) : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b29 anchors (371628,5436083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_126 (anchors : AnchorCounts) : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b29 anchors (372359,5436164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_127 (anchors : AnchorCounts) : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b29 anchors (373047,5436245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_128 (anchors : AnchorCounts) : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b29 anchors (373736,5436326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_129 (anchors : AnchorCounts) : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b29 anchors (374424,5436398) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_130 (anchors : AnchorCounts) : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b29 anchors (375036,5436456) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_131 (anchors : AnchorCounts) : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b29 anchors (375529,5436518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_132 (anchors : AnchorCounts) : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b29 anchors (376056,5436577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_133 (anchors : AnchorCounts) : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b29 anchors (376558,5436622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_134 (anchors : AnchorCounts) : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b29 anchors (376940,5436664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_135 (anchors : AnchorCounts) : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b29 anchors (377297,5436713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_136 (anchors : AnchorCounts) : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b29 anchors (377714,5436762) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_137 (anchors : AnchorCounts) : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b29 anchors (378130,5436803) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_138 (anchors : AnchorCounts) : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b29 anchors (378479,5436837) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_139 (anchors : AnchorCounts) : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b29 anchors (378768,5436869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_140 (anchors : AnchorCounts) : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b29 anchors (379040,5436906) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_141 (anchors : AnchorCounts) : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b29 anchors (379354,5436943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_142 (anchors : AnchorCounts) : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b29 anchors (379669,5436972) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_143 (anchors : AnchorCounts) : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b29 anchors (379915,5436997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_144 (anchors : AnchorCounts) : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b29 anchors (380128,5437020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_145 (anchors : AnchorCounts) : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b29 anchors (380323,5437034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_146 (anchors : AnchorCounts) : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b29 anchors (380442,5437047) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_147 (anchors : AnchorCounts) : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b29 anchors (380553,5437058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_148 (anchors : AnchorCounts) : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b29 anchors (380646,5437067) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_149 (anchors : AnchorCounts) : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b29 anchors (380723,5437078) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_150 (anchors : AnchorCounts) : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b29 anchors (380816,5437085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_151 (anchors : AnchorCounts) : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b29 anchors (380876,5437089) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_152 (anchors : AnchorCounts) : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b29 anchors (380910,5437092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_153 (anchors : AnchorCounts) : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b29 anchors (380935,5437094) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_154 (anchors : AnchorCounts) : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b29 anchors (380952,5437096) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_155 (anchors : AnchorCounts) : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b29 anchors (380969,5437097) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_156 (anchors : AnchorCounts) : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b29 anchors (380978,5437099) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_157 (anchors : AnchorCounts) : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b29 anchors (380995,5437102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_158 (anchors : AnchorCounts) : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b29 anchors (381020,5437106) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_159 (anchors : AnchorCounts) : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b29 anchors (381054,5437108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_160 (anchors : AnchorCounts) : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b29 anchors (381071,5437110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_161 (anchors : AnchorCounts) : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b29 anchors (381088,5437115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_162 (anchors : AnchorCounts) : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b29 anchors (381131,5437119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_163 (anchors : AnchorCounts) : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b29 anchors (381165,5437122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_164 (anchors : AnchorCounts) : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b29 anchors (381190,5437123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_165 (anchors : AnchorCounts) : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b29 anchors (381199,5437125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_166 (anchors : AnchorCounts) : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b29 anchors (381216,5437128) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_167 (anchors : AnchorCounts) : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b29 anchors (381241,5437129) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_168 (anchors : AnchorCounts) : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b29 anchors (381250,5437130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_169 (anchors : AnchorCounts) : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b29 anchors (381258,5437131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 (anchors : AnchorCounts) : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 anchors (416676,209459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_2 (anchors : AnchorCounts) : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b4 anchors (228954,457971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_3 (anchors : AnchorCounts) : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b5 anchors (892704,737558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_4 (anchors : AnchorCounts) : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b6 anchors (1836129,1043763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_5 (anchors : AnchorCounts) : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b8 anchors (397686,1372714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_6 (anchors : AnchorCounts) : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b10 anchors (736815,1720515) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_7 (anchors : AnchorCounts) : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b12 anchors (159493,2083732) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_8 (anchors : AnchorCounts) : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b13 anchors (329635,2458763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_9 (anchors : AnchorCounts) : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b15 anchors (1598394,2842361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_10 (anchors : AnchorCounts) : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b18 anchors (1380774,3231448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_11 (anchors : AnchorCounts) : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b20 anchors (1212555,3623389) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_12 (anchors : AnchorCounts) : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b22 anchors (545736,4015700) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_13 (anchors : AnchorCounts) : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b23 anchors (1979391,4406072) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_14 (anchors : AnchorCounts) : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b25 anchors (1298451,4792474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_15 (anchors : AnchorCounts) : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b28 anchors (57495,5173194) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_16 (anchors : AnchorCounts) : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b30 anchors (862545,5546699) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_17 (anchors : AnchorCounts) : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (a4 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_18 (anchors : AnchorCounts) : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (a5 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_19 (anchors : AnchorCounts) : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (a6 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_20 (anchors : AnchorCounts) : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (a8 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_21 (anchors : AnchorCounts) : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (a9 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_22 (anchors : AnchorCounts) : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b32 anchors (539729,7580265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_23 (anchors : AnchorCounts) : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (a11 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_24 (anchors : AnchorCounts) : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (a12 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_25 (anchors : AnchorCounts) : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (a13 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_26 (anchors : AnchorCounts) : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (a14 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_27 (anchors : AnchorCounts) : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (a15 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_28 (anchors : AnchorCounts) : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b36 anchors (251733,9187710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_29 (anchors : AnchorCounts) : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (a16 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_30 (anchors : AnchorCounts) : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (a17 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_31 (anchors : AnchorCounts) : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (a18 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_32 (anchors : AnchorCounts) : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (a19 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_33 (anchors : AnchorCounts) : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (a20 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_34 (anchors : AnchorCounts) : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (a21 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_35 (anchors : AnchorCounts) : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (a22 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_36 (anchors : AnchorCounts) : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b39 anchors (964290,10697708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_37 (anchors : AnchorCounts) : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (a23 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_38 (anchors : AnchorCounts) : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (a24 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_39 (anchors : AnchorCounts) : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b41 anchors (690384,11108192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_40 (anchors : AnchorCounts) : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b41 anchors (1848927,11229265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_41 (anchors : AnchorCounts) : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b42 anchors (841440,11343268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_42 (anchors : AnchorCounts) : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b43 anchors (818895,11450429) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_43 (anchors : AnchorCounts) : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b43 anchors (1783344,11551059) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_44 (anchors : AnchorCounts) : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b44 anchors (591870,11645656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_45 (anchors : AnchorCounts) : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b44 anchors (1443243,11734473) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_46 (anchors : AnchorCounts) : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b45 anchors (145452,11817720) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_47 (anchors : AnchorCounts) : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b45 anchors (894675,11895976) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_48 (anchors : AnchorCounts) : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b45 anchors (1598979,11969229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_49 (anchors : AnchorCounts) : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b46 anchors (161112,12037912) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_50 (anchors : AnchorCounts) : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b46 anchors (779259,12102240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_51 (anchors : AnchorCounts) : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b47 anchors (309639,12162341) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_52 (anchors : AnchorCounts) : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b47 anchors (850548,12218713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_53 (anchors : AnchorCounts) : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b47 anchors (1357896,12271577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_54 (anchors : AnchorCounts) : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b47 anchors (1833672,12321251) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_55 (anchors : AnchorCounts) : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b48 anchors (183594,12367753) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_56 (anchors : AnchorCounts) : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b48 anchors (602112,12411160) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_57 (anchors : AnchorCounts) : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b48 anchors (992775,12451815) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_58 (anchors : AnchorCounts) : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b48 anchors (1358670,12489902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_59 (anchors : AnchorCounts) : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b48 anchors (1701453,12525394) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_60 (anchors : AnchorCounts) : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b48 anchors (2020881,12558576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_61 (anchors : AnchorCounts) : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b49 anchors (222375,12589712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_62 (anchors : AnchorCounts) : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b49 anchors (502599,12618707) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_63 (anchors : AnchorCounts) : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b49 anchors (763554,12645916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_64 (anchors : AnchorCounts) : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b49 anchors (1008435,12671346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_65 (anchors : AnchorCounts) : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b49 anchors (1237305,12695173) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_66 (anchors : AnchorCounts) : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b49 anchors (1451748,12717528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_67 (anchors : AnchorCounts) : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b49 anchors (1652943,12738372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_68 (anchors : AnchorCounts) : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b49 anchors (1840539,12757818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_69 (anchors : AnchorCounts) : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b49 anchors (2015553,12775908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_70 (anchors : AnchorCounts) : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b50 anchors (81219,12792900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_71 (anchors : AnchorCounts) : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b50 anchors (234147,12808652) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_72 (anchors : AnchorCounts) : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b50 anchors (375915,12823288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_73 (anchors : AnchorCounts) : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b50 anchors (507639,12836950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_74 (anchors : AnchorCounts) : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b50 anchors (630597,12849594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_75 (anchors : AnchorCounts) : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b50 anchors (744393,12861441) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_76 (anchors : AnchorCounts) : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b50 anchors (851016,12872459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_77 (anchors : AnchorCounts) : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b50 anchors (950178,12882748) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_78 (anchors : AnchorCounts) : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b50 anchors (1042779,12892531) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_79 (anchors : AnchorCounts) : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b50 anchors (1130826,12901647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_80 (anchors : AnchorCounts) : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b50 anchors (1212870,12910144) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_81 (anchors : AnchorCounts) : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b50 anchors (1289343,12918171) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_82 (anchors : AnchorCounts) : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b50 anchors (1361586,12925629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_83 (anchors : AnchorCounts) : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b50 anchors (1428708,12932640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_84 (anchors : AnchorCounts) : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b50 anchors (1491807,12939105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_85 (anchors : AnchorCounts) : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b50 anchors (1549992,12945127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_86 (anchors : AnchorCounts) : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b51 anchors (31332,12950743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_87 (anchors : AnchorCounts) : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b51 anchors (81876,12956017) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_88 (anchors : AnchorCounts) : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b51 anchors (129342,12960997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_89 (anchors : AnchorCounts) : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b51 anchors (174162,12965640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_90 (anchors : AnchorCounts) : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b51 anchors (215949,12969986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_91 (anchors : AnchorCounts) : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b51 anchors (255063,12974005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_92 (anchors : AnchorCounts) : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b51 anchors (291234,12977712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_93 (anchors : AnchorCounts) : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b51 anchors (324597,12981233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_94 (anchors : AnchorCounts) : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b51 anchors (356286,12984525) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_95 (anchors : AnchorCounts) : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b51 anchors (385914,12987561) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_96 (anchors : AnchorCounts) : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b51 anchors (413238,12990385) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_97 (anchors : AnchorCounts) : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b51 anchors (438654,12993045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_98 (anchors : AnchorCounts) : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b51 anchors (462594,12995564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_99 (anchors : AnchorCounts) : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b51 anchors (485265,12997910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_100 (anchors : AnchorCounts) : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b51 anchors (506379,13000114) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_101 (anchors : AnchorCounts) : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b51 anchors (526215,13002228) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_102 (anchors : AnchorCounts) : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b51 anchors (545241,13004187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_103 (anchors : AnchorCounts) : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b51 anchors (562872,13006038) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_104 (anchors : AnchorCounts) : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b51 anchors (579531,13007743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_105 (anchors : AnchorCounts) : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b51 anchors (594876,13009324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_106 (anchors : AnchorCounts) : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b51 anchors (609105,13010826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_107 (anchors : AnchorCounts) : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b51 anchors (622623,13012229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_108 (anchors : AnchorCounts) : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b51 anchors (635250,13013550) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_109 (anchors : AnchorCounts) : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b51 anchors (647139,13014794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_110 (anchors : AnchorCounts) : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b51 anchors (658335,13015973) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_111 (anchors : AnchorCounts) : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b51 anchors (668946,13017052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_112 (anchors : AnchorCounts) : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b51 anchors (678657,13018055) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_113 (anchors : AnchorCounts) : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b51 anchors (687684,13018986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_114 (anchors : AnchorCounts) : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b51 anchors (696063,13019852) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_115 (anchors : AnchorCounts) : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b51 anchors (703857,13020660) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_116 (anchors : AnchorCounts) : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b51 anchors (711129,13021426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_117 (anchors : AnchorCounts) : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b51 anchors (718023,13022157) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_118 (anchors : AnchorCounts) : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b51 anchors (724602,13022798) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_119 (anchors : AnchorCounts) : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b51 anchors (730371,13023405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_120 (anchors : AnchorCounts) : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b51 anchors (735834,13023981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_121 (anchors : AnchorCounts) : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b51 anchors (741018,13024540) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_122 (anchors : AnchorCounts) : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b51 anchors (746049,13025054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_123 (anchors : AnchorCounts) : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b51 anchors (750675,13025530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_124 (anchors : AnchorCounts) : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b51 anchors (754959,13025983) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_125 (anchors : AnchorCounts) : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b51 anchors (759036,13026387) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_126 (anchors : AnchorCounts) : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b51 anchors (762672,13026755) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_127 (anchors : AnchorCounts) : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b51 anchors (765984,13027102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_128 (anchors : AnchorCounts) : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b51 anchors (769107,13027418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_129 (anchors : AnchorCounts) : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b51 anchors (771951,13027717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_130 (anchors : AnchorCounts) : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b51 anchors (774642,13027996) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_131 (anchors : AnchorCounts) : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b51 anchors (777153,13028239) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_132 (anchors : AnchorCounts) : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b51 anchors (779340,13028475) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_133 (anchors : AnchorCounts) : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b51 anchors (781464,13028711) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_134 (anchors : AnchorCounts) : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b51 anchors (783588,13028928) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_135 (anchors : AnchorCounts) : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b51 anchors (785541,13029120) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_136 (anchors : AnchorCounts) : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b51 anchors (787269,13029301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_137 (anchors : AnchorCounts) : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b51 anchors (788898,13029470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_138 (anchors : AnchorCounts) : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b51 anchors (790419,13029635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_139 (anchors : AnchorCounts) : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b51 anchors (791904,13029785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_140 (anchors : AnchorCounts) : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b51 anchors (793254,13029936) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_141 (anchors : AnchorCounts) : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b51 anchors (794613,13030083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_142 (anchors : AnchorCounts) : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b51 anchors (795936,13030227) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_143 (anchors : AnchorCounts) : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b51 anchors (797232,13030361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_144 (anchors : AnchorCounts) : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b51 anchors (798438,13030480) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_145 (anchors : AnchorCounts) : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b51 anchors (799509,13030590) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_146 (anchors : AnchorCounts) : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b51 anchors (800499,13030694) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_147 (anchors : AnchorCounts) : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b51 anchors (801435,13030799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_148 (anchors : AnchorCounts) : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b51 anchors (802380,13030897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_149 (anchors : AnchorCounts) : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b51 anchors (803262,13030995) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_150 (anchors : AnchorCounts) : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b51 anchors (804144,13031086) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_151 (anchors : AnchorCounts) : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b51 anchors (804963,13031172) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_152 (anchors : AnchorCounts) : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b51 anchors (805737,13031263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_153 (anchors : AnchorCounts) : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b51 anchors (806556,13031351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_154 (anchors : AnchorCounts) : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b51 anchors (807348,13031437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_155 (anchors : AnchorCounts) : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b51 anchors (808122,13031518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_156 (anchors : AnchorCounts) : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b51 anchors (808851,13031585) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_157 (anchors : AnchorCounts) : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b51 anchors (809454,13031655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_158 (anchors : AnchorCounts) : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b51 anchors (810084,13031721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_159 (anchors : AnchorCounts) : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b51 anchors (810678,13031783) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_160 (anchors : AnchorCounts) : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b51 anchors (811236,13031844) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_161 (anchors : AnchorCounts) : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b51 anchors (811785,13031900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_162 (anchors : AnchorCounts) : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b51 anchors (812289,13031958) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_163 (anchors : AnchorCounts) : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b51 anchors (812811,13032012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_164 (anchors : AnchorCounts) : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b51 anchors (813297,13032058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_165 (anchors : AnchorCounts) : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b51 anchors (813711,13032100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_166 (anchors : AnchorCounts) : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b51 anchors (814089,13032127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_167 (anchors : AnchorCounts) : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b51 anchors (814332,13032152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_168 (anchors : AnchorCounts) : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b51 anchors (814557,13032182) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_169 (anchors : AnchorCounts) : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b51 anchors (814827,13032204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_170 (anchors : AnchorCounts) : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b51 anchors (815025,13032220) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_171 (anchors : AnchorCounts) : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b51 anchors (815169,13032234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_172 (anchors : AnchorCounts) : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b51 anchors (815295,13032248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_173 (anchors : AnchorCounts) : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b51 anchors (815421,13032260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_174 (anchors : AnchorCounts) : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b51 anchors (815529,13032270) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_175 (anchors : AnchorCounts) : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b51 anchors (815619,13032276) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_176 (anchors : AnchorCounts) : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b51 anchors (815673,13032280) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_177 (anchors : AnchorCounts) : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b51 anchors (815709,13032283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_178 (anchors : AnchorCounts) : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b51 anchors (815736,13032288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_179 (anchors : AnchorCounts) : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b51 anchors (815781,13032291) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_180 (anchors : AnchorCounts) : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b51 anchors (815808,13032294) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_181 (anchors : AnchorCounts) : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b51 anchors (815835,13032298) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_182 (anchors : AnchorCounts) : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b51 anchors (815871,13032301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_183 (anchors : AnchorCounts) : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b51 anchors (815898,13032303) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_184 (anchors : AnchorCounts) : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b51 anchors (815916,13032305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_185 (anchors : AnchorCounts) : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b51 anchors (815934,13032307) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_186 (anchors : AnchorCounts) : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b51 anchors (815952,13032310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_187 (anchors : AnchorCounts) : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b51 anchors (815979,13032314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_188 (anchors : AnchorCounts) : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b51 anchors (816015,13032316) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_189 (anchors : AnchorCounts) : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b51 anchors (816033,13032318) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_190 (anchors : AnchorCounts) : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b51 anchors (816051,13032321) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_191 (anchors : AnchorCounts) : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b51 anchors (816078,13032324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_192 (anchors : AnchorCounts) : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b51 anchors (816105,13032330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_193 (anchors : AnchorCounts) : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b51 anchors (816159,13032333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_194 (anchors : AnchorCounts) : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b51 anchors (816186,13032337) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_195 (anchors : AnchorCounts) : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b51 anchors (816222,13032342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_196 (anchors : AnchorCounts) : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b51 anchors (816267,13032351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_197 (anchors : AnchorCounts) : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b51 anchors (816348,13032361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_198 (anchors : AnchorCounts) : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b51 anchors (816438,13032372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_199 (anchors : AnchorCounts) : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b51 anchors (816537,13032383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_200 (anchors : AnchorCounts) : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b51 anchors (816636,13032390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_201 (anchors : AnchorCounts) : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b51 anchors (816699,13032397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_202 (anchors : AnchorCounts) : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b51 anchors (816762,13032405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_203 (anchors : AnchorCounts) : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b51 anchors (816834,13032415) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_204 (anchors : AnchorCounts) : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b51 anchors (816924,13032426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_205 (anchors : AnchorCounts) : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b51 anchors (817023,13032439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_206 (anchors : AnchorCounts) : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b51 anchors (817140,13032453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_207 (anchors : AnchorCounts) : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b51 anchors (817266,13032464) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_208 (anchors : AnchorCounts) : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b51 anchors (817365,13032482) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_209 (anchors : AnchorCounts) : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b51 anchors (817527,13032504) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_210 (anchors : AnchorCounts) : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b51 anchors (817725,13032521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_211 (anchors : AnchorCounts) : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b51 anchors (817878,13032536) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_212 (anchors : AnchorCounts) : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b51 anchors (818013,13032554) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_213 (anchors : AnchorCounts) : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b51 anchors (818175,13032572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_214 (anchors : AnchorCounts) : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b51 anchors (818337,13032588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_215 (anchors : AnchorCounts) : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b51 anchors (818481,13032609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_216 (anchors : AnchorCounts) : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b51 anchors (818670,13032633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_217 (anchors : AnchorCounts) : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b51 anchors (818886,13032664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_218 (anchors : AnchorCounts) : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b51 anchors (819165,13032690) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_219 (anchors : AnchorCounts) : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b51 anchors (819399,13032714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_220 (anchors : AnchorCounts) : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b51 anchors (819615,13032731) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_221 (anchors : AnchorCounts) : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b51 anchors (819768,13032746) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_222 (anchors : AnchorCounts) : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b51 anchors (819903,13032758) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_223 (anchors : AnchorCounts) : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b51 anchors (820011,13032774) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_224 (anchors : AnchorCounts) : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b51 anchors (820155,13032784) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_225 (anchors : AnchorCounts) : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b51 anchors (820245,13032799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_226 (anchors : AnchorCounts) : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b51 anchors (820380,13032818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_227 (anchors : AnchorCounts) : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b51 anchors (820551,13032833) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_228 (anchors : AnchorCounts) : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b51 anchors (820686,13032847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_229 (anchors : AnchorCounts) : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b51 anchors (820812,13032867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_230 (anchors : AnchorCounts) : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b51 anchors (820992,13032884) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_231 (anchors : AnchorCounts) : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b51 anchors (821145,13032897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_232 (anchors : AnchorCounts) : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b51 anchors (821262,13032908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_233 (anchors : AnchorCounts) : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b51 anchors (821361,13032915) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_234 (anchors : AnchorCounts) : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b51 anchors (821424,13032917) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_1 (anchors : AnchorCounts) : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b3 anchors (29187,297063) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_2 (anchors : AnchorCounts) : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b5 anchors (255496,658710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_3 (anchors : AnchorCounts) : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b7 anchors (21140,1077750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_4 (anchors : AnchorCounts) : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b8 anchors (1904876,1550468) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_5 (anchors : AnchorCounts) : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b12 anchors (66736,2073026) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_6 (anchors : AnchorCounts) : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b14 anchors (874278,2641125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_7 (anchors : AnchorCounts) : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b18 anchors (1552645,3250630) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_8 (anchors : AnchorCounts) : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b21 anchors (1575796,3897142) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_9 (anchors : AnchorCounts) : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b24 anchors (1426228,4576011) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_10 (anchors : AnchorCounts) : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b28 anchors (1059766,5282543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_11 (anchors : AnchorCounts) : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b31 anchors (926300,6012268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_12 (anchors : AnchorCounts) : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (a7 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_13 (anchors : AnchorCounts) : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (a10 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_14 (anchors : AnchorCounts) : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b34 anchors (217021,8294860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_15 (anchors : AnchorCounts) : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b35 anchors (1157347,9072581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_16 (anchors : AnchorCounts) : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b37 anchors (196541,9852785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_17 (anchors : AnchorCounts) : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b39 anchors (333377,10631614) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_18 (anchors : AnchorCounts) : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b43 anchors (392248,11405867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_19 (anchors : AnchorCounts) : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b47 anchors (407648,12172628) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_20 (anchors : AnchorCounts) : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b50 anchors (1400445,12929712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_21 (anchors : AnchorCounts) : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (a25 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_22 (anchors : AnchorCounts) : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (a26 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_23 (anchors : AnchorCounts) : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (a27 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_24 (anchors : AnchorCounts) : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (a28 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_25 (anchors : AnchorCounts) : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (a29 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_26 (anchors : AnchorCounts) : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (a30 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_27 (anchors : AnchorCounts) : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (a31 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_28 (anchors : AnchorCounts) : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (a32 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_29 (anchors : AnchorCounts) : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (a33 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_30 (anchors : AnchorCounts) : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (a34 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_31 (anchors : AnchorCounts) : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (a35 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_32 (anchors : AnchorCounts) : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (a36 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_33 (anchors : AnchorCounts) : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (a37 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_34 (anchors : AnchorCounts) : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (a38 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_35 (anchors : AnchorCounts) : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (a39 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_36 (anchors : AnchorCounts) : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (a40 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_37 (anchors : AnchorCounts) : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (a41 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_38 (anchors : AnchorCounts) : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (a42 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_39 (anchors : AnchorCounts) : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (a43 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_40 (anchors : AnchorCounts) : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (a44 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_41 (anchors : AnchorCounts) : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (a45 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_42 (anchors : AnchorCounts) : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (a46 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_43 (anchors : AnchorCounts) : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (a47 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_44 (anchors : AnchorCounts) : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (a48 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_45 (anchors : AnchorCounts) : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (a49 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_46 (anchors : AnchorCounts) : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (a50 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_47 (anchors : AnchorCounts) : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (a51 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_48 (anchors : AnchorCounts) : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (a52 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_49 (anchors : AnchorCounts) : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (a53 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_50 (anchors : AnchorCounts) : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (a54 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_51 (anchors : AnchorCounts) : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (a55 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_52 (anchors : AnchorCounts) : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (a56 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_53 (anchors : AnchorCounts) : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (a57 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_54 (anchors : AnchorCounts) : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (a58 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_55 (anchors : AnchorCounts) : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (a59 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_56 (anchors : AnchorCounts) : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (a60 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_57 (anchors : AnchorCounts) : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (a61 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_58 (anchors : AnchorCounts) : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (a62 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_59 (anchors : AnchorCounts) : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (a63 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_60 (anchors : AnchorCounts) : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b53 anchors (378958,28748793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_61 (anchors : AnchorCounts) : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b53 anchors (1588213,28869152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_62 (anchors : AnchorCounts) : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b54 anchors (634479,28982951) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_63 (anchors : AnchorCounts) : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b55 anchors (142712,29090274) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_64 (anchors : AnchorCounts) : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b55 anchors (1162280,29191500) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_65 (anchors : AnchorCounts) : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b56 anchors (26783,29287090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_66 (anchors : AnchorCounts) : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b56 anchors (934888,29377179) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_67 (anchors : AnchorCounts) : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b56 anchors (1790734,29462189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_68 (anchors : AnchorCounts) : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b57 anchors (501185,29542326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_69 (anchors : AnchorCounts) : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b57 anchors (1262486,29617767) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_70 (anchors : AnchorCounts) : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b57 anchors (1979176,29688920) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_71 (anchors : AnchorCounts) : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b58 anchors (557985,29755993) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_72 (anchors : AnchorCounts) : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b58 anchors (1195179,29819218) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_73 (anchors : AnchorCounts) : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b58 anchors (1795816,29878629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_74 (anchors : AnchorCounts) : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b59 anchors (263077,29934603) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_75 (anchors : AnchorCounts) : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b59 anchors (794830,29987462) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_76 (anchors : AnchorCounts) : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b59 anchors (1296990,30037296) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_77 (anchors : AnchorCounts) : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b59 anchors (1770413,30084238) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_78 (anchors : AnchorCounts) : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b60 anchors (119218,30128383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_79 (anchors : AnchorCounts) : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b60 anchors (538596,30170060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_80 (anchors : AnchorCounts) : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b60 anchors (934527,30209289) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_81 (anchors : AnchorCounts) : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b60 anchors (1307203,30246151) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_82 (anchors : AnchorCounts) : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b61 anchors (84534,30280850) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_83 (anchors : AnchorCounts) : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b61 anchors (414174,30313651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_84 (anchors : AnchorCounts) : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b61 anchors (725784,30344458) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_85 (anchors : AnchorCounts) : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b61 anchors (1018450,30373577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_86 (anchors : AnchorCounts) : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b61 anchors (1295081,30400808) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_87 (anchors : AnchorCounts) : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b61 anchors (1553775,30426533) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_88 (anchors : AnchorCounts) : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b61 anchors (1798163,30450764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_89 (anchors : AnchorCounts) : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b61 anchors (2028357,30473651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_90 (anchors : AnchorCounts) : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b62 anchors (148640,30495204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_91 (anchors : AnchorCounts) : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b62 anchors (353393,30515645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_92 (anchors : AnchorCounts) : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b62 anchors (547583,30534789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_93 (anchors : AnchorCounts) : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b62 anchors (729451,30552692) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_94 (anchors : AnchorCounts) : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b62 anchors (899529,30569641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_95 (anchors : AnchorCounts) : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b62 anchors (1060545,30585472) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_96 (anchors : AnchorCounts) : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b62 anchors (1210939,30600338) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_97 (anchors : AnchorCounts) : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b62 anchors (1352166,30614459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_98 (anchors : AnchorCounts) : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b62 anchors (1486316,30627635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_99 (anchors : AnchorCounts) : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b62 anchors (1611488,30639952) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_100 (anchors : AnchorCounts) : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b62 anchors (1728499,30651541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_101 (anchors : AnchorCounts) : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b62 anchors (1838595,30662563) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_102 (anchors : AnchorCounts) : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b62 anchors (1943304,30672916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_103 (anchors : AnchorCounts) : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b62 anchors (2041657,30682621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_104 (anchors : AnchorCounts) : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b63 anchors (36711,30691698) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_105 (anchors : AnchorCounts) : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b63 anchors (122942,30700292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_106 (anchors : AnchorCounts) : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b63 anchors (204585,30708417) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_107 (anchors : AnchorCounts) : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b63 anchors (281773,30716000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_108 (anchors : AnchorCounts) : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b63 anchors (353811,30723159) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_109 (anchors : AnchorCounts) : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b63 anchors (421822,30729790) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_110 (anchors : AnchorCounts) : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b63 anchors (484816,30736042) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_111 (anchors : AnchorCounts) : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b63 anchors (544210,30741905) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_112 (anchors : AnchorCounts) : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b63 anchors (599909,30747435) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_113 (anchors : AnchorCounts) : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b63 anchors (652444,30752648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_114 (anchors : AnchorCounts) : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b63 anchors (701967,30757459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_115 (anchors : AnchorCounts) : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b63 anchors (747672,30761943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_116 (anchors : AnchorCounts) : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b63 anchors (790270,30766158) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_117 (anchors : AnchorCounts) : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b63 anchors (830312,30770146) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_118 (anchors : AnchorCounts) : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b63 anchors (868198,30773949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_119 (anchors : AnchorCounts) : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b63 anchors (904327,30777576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_120 (anchors : AnchorCounts) : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b63 anchors (938783,30780985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_121 (anchors : AnchorCounts) : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b63 anchors (971169,30784213) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_122 (anchors : AnchorCounts) : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b63 anchors (1001835,30787306) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_123 (anchors : AnchorCounts) : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b63 anchors (1031218,30790232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_124 (anchors : AnchorCounts) : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b63 anchors (1059015,30792989) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_125 (anchors : AnchorCounts) : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b63 anchors (1085207,30795543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_126 (anchors : AnchorCounts) : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b63 anchors (1109470,30797979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_127 (anchors : AnchorCounts) : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b63 anchors (1132612,30800282) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_128 (anchors : AnchorCounts) : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b63 anchors (1154490,30802430) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_129 (anchors : AnchorCounts) : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b63 anchors (1174896,30804443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_130 (anchors : AnchorCounts) : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b63 anchors (1194020,30806373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_131 (anchors : AnchorCounts) : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b63 anchors (1212355,30808150) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_132 (anchors : AnchorCounts) : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b63 anchors (1229236,30809827) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_133 (anchors : AnchorCounts) : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b63 anchors (1245168,30811413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_134 (anchors : AnchorCounts) : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b63 anchors (1260235,30812913) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_135 (anchors : AnchorCounts) : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b63 anchors (1274485,30814314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_136 (anchors : AnchorCounts) : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b63 anchors (1287794,30815656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_137 (anchors : AnchorCounts) : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b63 anchors (1300543,30816904) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_138 (anchors : AnchorCounts) : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b63 anchors (1312399,30818117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_139 (anchors : AnchorCounts) : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b63 anchors (1323923,30819267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_140 (anchors : AnchorCounts) : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b63 anchors (1334848,30820373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_141 (anchors : AnchorCounts) : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b63 anchors (1345355,30821418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_142 (anchors : AnchorCounts) : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b63 anchors (1355282,30822405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_143 (anchors : AnchorCounts) : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b63 anchors (1364659,30823330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_144 (anchors : AnchorCounts) : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b63 anchors (1373446,30824219) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_145 (anchors : AnchorCounts) : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b63 anchors (1381892,30825029) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_146 (anchors : AnchorCounts) : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b63 anchors (1389587,30825819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_147 (anchors : AnchorCounts) : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b63 anchors (1397092,30826565) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_148 (anchors : AnchorCounts) : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b63 anchors (1404179,30827305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_149 (anchors : AnchorCounts) : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b63 anchors (1411209,30827977) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_150 (anchors : AnchorCounts) : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b63 anchors (1417593,30828604) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_151 (anchors : AnchorCounts) : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b63 anchors (1423549,30829180) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_152 (anchors : AnchorCounts) : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b63 anchors (1429021,30829727) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_153 (anchors : AnchorCounts) : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b63 anchors (1434218,30830248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_154 (anchors : AnchorCounts) : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b63 anchors (1439167,30830743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_155 (anchors : AnchorCounts) : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b63 anchors (1443870,30831214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_156 (anchors : AnchorCounts) : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b63 anchors (1448344,30831663) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_157 (anchors : AnchorCounts) : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b63 anchors (1452610,30832052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_158 (anchors : AnchorCounts) : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b63 anchors (1456305,30832414) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_159 (anchors : AnchorCounts) : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b63 anchors (1459744,30832777) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_160 (anchors : AnchorCounts) : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b63 anchors (1463193,30833101) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_161 (anchors : AnchorCounts) : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b63 anchors (1466271,30833411) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_162 (anchors : AnchorCounts) : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b63 anchors (1469216,30833703) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_163 (anchors : AnchorCounts) : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b63 anchors (1471990,30833979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_164 (anchors : AnchorCounts) : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b63 anchors (1474612,30834225) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_165 (anchors : AnchorCounts) : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b63 anchors (1476949,30834460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_166 (anchors : AnchorCounts) : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b63 anchors (1479181,30834682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_167 (anchors : AnchorCounts) : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b63 anchors (1481290,30834903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_168 (anchors : AnchorCounts) : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b63 anchors (1483390,30835115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_169 (anchors : AnchorCounts) : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b63 anchors (1485404,30835311) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_170 (anchors : AnchorCounts) : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b63 anchors (1487266,30835503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_171 (anchors : AnchorCounts) : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b63 anchors (1489090,30835675) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_172 (anchors : AnchorCounts) : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b63 anchors (1490724,30835832) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_173 (anchors : AnchorCounts) : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b63 anchors (1492215,30835981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_174 (anchors : AnchorCounts) : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b63 anchors (1493631,30836122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_175 (anchors : AnchorCounts) : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b63 anchors (1494970,30836263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_176 (anchors : AnchorCounts) : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b63 anchors (1496310,30836393) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_177 (anchors : AnchorCounts) : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b63 anchors (1497545,30836511) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_178 (anchors : AnchorCounts) : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b63 anchors (1498666,30836613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_179 (anchors : AnchorCounts) : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b63 anchors (1499635,30836705) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_180 (anchors : AnchorCounts) : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b63 anchors (1500509,30836797) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_181 (anchors : AnchorCounts) : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b63 anchors (1501383,30836891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_182 (anchors : AnchorCounts) : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b63 anchors (1502276,30836982) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_183 (anchors : AnchorCounts) : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b63 anchors (1503140,30837074) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_184 (anchors : AnchorCounts) : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b63 anchors (1504014,30837164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_185 (anchors : AnchorCounts) : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b63 anchors (1504869,30837253) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_186 (anchors : AnchorCounts) : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b63 anchors (1505715,30837339) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_187 (anchors : AnchorCounts) : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b63 anchors (1506532,30837416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_188 (anchors : AnchorCounts) : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b63 anchors (1507263,30837490) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_189 (anchors : AnchorCounts) : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b63 anchors (1507966,30837569) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_190 (anchors : AnchorCounts) : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b63 anchors (1508717,30837645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_191 (anchors : AnchorCounts) : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b63 anchors (1509439,30837718) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_192 (anchors : AnchorCounts) : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b63 anchors (1510132,30837789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_193 (anchors : AnchorCounts) : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b63 anchors (1510807,30837847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_194 (anchors : AnchorCounts) : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b63 anchors (1511358,30837908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_195 (anchors : AnchorCounts) : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b63 anchors (1511937,30837959) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_196 (anchors : AnchorCounts) : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b63 anchors (1512422,30838002) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_197 (anchors : AnchorCounts) : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b63 anchors (1512830,30838046) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_198 (anchors : AnchorCounts) : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b63 anchors (1513248,30838092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_199 (anchors : AnchorCounts) : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b63 anchors (1513685,30838130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_200 (anchors : AnchorCounts) : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b63 anchors (1514046,30838168) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_201 (anchors : AnchorCounts) : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b63 anchors (1514407,30838202) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_202 (anchors : AnchorCounts) : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b63 anchors (1514730,30838231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_203 (anchors : AnchorCounts) : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b63 anchors (1515006,30838254) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_204 (anchors : AnchorCounts) : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b63 anchors (1515224,30838277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_205 (anchors : AnchorCounts) : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b63 anchors (1515443,30838300) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_206 (anchors : AnchorCounts) : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b63 anchors (1515661,30838319) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_207 (anchors : AnchorCounts) : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b63 anchors (1515842,30838342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_208 (anchors : AnchorCounts) : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b63 anchors (1516060,30838361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_209 (anchors : AnchorCounts) : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b63 anchors (1516241,30838375) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_210 (anchors : AnchorCounts) : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b63 anchors (1516374,30838390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_211 (anchors : AnchorCounts) : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b63 anchors (1516516,30838408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_212 (anchors : AnchorCounts) : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b63 anchors (1516687,30838422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_213 (anchors : AnchorCounts) : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b63 anchors (1516820,30838439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_214 (anchors : AnchorCounts) : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b63 anchors (1516982,30838453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_215 (anchors : AnchorCounts) : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b63 anchors (1517115,30838470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_216 (anchors : AnchorCounts) : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b63 anchors (1517276,30838485) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_217 (anchors : AnchorCounts) : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b63 anchors (1517419,30838503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_218 (anchors : AnchorCounts) : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b63 anchors (1517590,30838522) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_219 (anchors : AnchorCounts) : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b63 anchors (1517770,30838535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_220 (anchors : AnchorCounts) : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b63 anchors (1517894,30838544) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_221 (anchors : AnchorCounts) : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b63 anchors (1517979,30838552) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_222 (anchors : AnchorCounts) : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b63 anchors (1518055,30838559) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_223 (anchors : AnchorCounts) : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b63 anchors (1518122,30838567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_224 (anchors : AnchorCounts) : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b63 anchors (1518198,30838580) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_225 (anchors : AnchorCounts) : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b63 anchors (1518321,30838589) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_226 (anchors : AnchorCounts) : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b63 anchors (1518407,30838598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_227 (anchors : AnchorCounts) : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b63 anchors (1518492,30838602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_228 (anchors : AnchorCounts) : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b63 anchors (1518530,30838605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_229 (anchors : AnchorCounts) : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b63 anchors (1518559,30838608) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_230 (anchors : AnchorCounts) : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b63 anchors (1518587,30838610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_231 (anchors : AnchorCounts) : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b63 anchors (1518606,30838611) (by decide)) (by decide)

end W854.Hybrid

#print axioms W854.Hybrid.anchorToFc
#print axioms W854.Hybrid.q16_183
#print axioms W854.Hybrid.q17_169
#print axioms W854.Hybrid.q18_234
#print axioms W854.Hybrid.q19_231
