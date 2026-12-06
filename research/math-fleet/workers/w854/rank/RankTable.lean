import SegmentRanks

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF
set_option maxRecDepth 250000


abbrev F := Fc 24301
abbrev Good (A : ℕ) (rows : List (ℕ × ℕ)) := ∀ p ∈ rows, F (A+p.1) = p.2
theorem certifyBlock (A S k c : ℕ) (rows : List (ℕ × ℕ))
    (bounds : 3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S (filt k H2FL.FL)) S 0 c rows = true) : Good A rows :=
  verify_correct (k := k) (o := 0) (c := c)
    (H2FL.okF (k := k) (by omega) bounds.2.1) bounds.1 bounds.2.2.2
    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok

theorem primeCut : Nat.primeCounting 24300 = 2700 :=
  (H2TargetRank.primeCount_list (H2FL.okF (k := 24301) (by decide) (by decide))).trans (by decide +kernel)
theorem read {n i c : ℕ} (h : F i = c) (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = i) :
    Nat.primeCounting' n = c+2700-1 :=
  prime_equation (by omega) (by decide) bounds.2.1 bounds.1 (bounds.2.2.symm ▸ h) primeCut

theorem initial : F 0 = 0 := by simp [F, Fc]

def r0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]
theorem b0 : Good 0 r0 := certifyBlock 0 524286 24301 0 r0 (by decide) initial (by decide +kernel)
theorem e0 : F 524286 = 79325 := b0 (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
theorem b1 : Good 524286 r1 := certifyBlock 524286 524286 2048 79325 r1 (by decide) e0 (by decide +kernel)
theorem e1 : F 1048572 = 152912 := b1 (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849)]
theorem b2 : Good 1048572 r2 := certifyBlock 1048572 524286 2048 152912 r2 (by decide) e1 (by decide +kernel)
theorem e2 : F 1572858 = 223849 := b2 (524286,223849) (by decide)

def r3 : List (ℕ × ℕ) := [(266038,259214),(351857,270587),(524286,293247)]
theorem b3 : Good 1572858 r3 := certifyBlock 1572858 524286 2048 223849 r3 (by decide) e2 (by decide +kernel)
theorem e3 : F 2097144 = 293247 := b3 (524286,293247) (by decide)

def r4 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495)]
theorem b4 : Good 2097144 r4 := certifyBlock 2097144 524286 4096 293247 r4 (by decide) e3 (by decide +kernel)
theorem e4 : F 2621430 = 361495 := b4 (524286,361495) (by decide)

def r5 : List (ℕ × ℕ) := [(131621,378497),(408996,414051),(524286,428801)]
theorem b5 : Good 2621430 r5 := certifyBlock 2621430 524286 4096 361495 r5 (by decide) e4 (by decide +kernel)
theorem e5 : F 3145716 = 428801 := b5 (524286,428801) (by decide)

def r6 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477)]
theorem b6 : Good 3145716 r6 := certifyBlock 3145716 524286 4096 428801 r6 (by decide) e5 (by decide +kernel)
theorem e6 : F 3670002 = 495477 := b6 (524286,495477) (by decide)

def r7 : List (ℕ × ℕ) := [(431153,549761),(524286,561461)]
theorem b7 : Good 3670002 r7 := certifyBlock 3670002 524286 4096 495477 r7 (by decide) e6 (by decide +kernel)
theorem e7 : F 4194288 = 561461 := b7 (524286,561461) (by decide)

def r8 : List (ℕ × ℕ) := [(152253,580583),(368475,607542),(524286,626984)]
theorem b8 : Good 4194288 r8 := certifyBlock 4194288 524286 4096 561461 r8 (by decide) e7 (by decide +kernel)
theorem e8 : F 4718574 = 626984 := b8 (524286,626984) (by decide)

def r9 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014)]
theorem b9 : Good 4718574 r9 := certifyBlock 4718574 524286 4096 626984 r9 (by decide) e8 (by decide +kernel)
theorem e9 : F 5242860 = 692014 := b9 (524286,692014) (by decide)

def r10 : List (ℕ × ℕ) := [(241911,721957),(368418,737558),(519203,756056),(524286,756700)]
theorem b10 : Good 5242860 r10 := certifyBlock 5242860 524286 4096 692014 r10 (by decide) e9 (by decide +kernel)
theorem e10 : F 5767146 = 756700 := b10 (524286,756700) (by decide)

def r11 : List (ℕ × ℕ) := [(173185,778032),(524286,821049)]
theorem b11 : Good 5767146 r11 := certifyBlock 5767146 524286 4096 756700 r11 (by decide) e10 (by decide +kernel)
theorem e11 : F 6291432 = 821049 := b11 (524286,821049) (by decide)

def r12 : List (ℕ × ℕ) := [(97499,833041),(524286,884941)]
theorem b12 : Good 6291432 r12 := certifyBlock 6291432 524286 4096 821049 r12 (by decide) e11 (by decide +kernel)
theorem e12 : F 6815718 = 884941 := b12 (524286,884941) (by decide)

def r13 : List (ℕ × ℕ) := [(13285,886567),(437865,938197),(441493,938634),(524286,948650)]
theorem b13 : Good 6815718 r13 := certifyBlock 6815718 524286 4096 884941 r13 (by decide) e12 (by decide +kernel)
theorem e13 : F 7340004 = 948650 := b13 (524286,948650) (by decide)

def r14 : List (ℕ × ℕ) := [(333743,989022),(524286,1012032)]
theorem b14 : Good 7340004 r14 := certifyBlock 7340004 524286 4096 948650 r14 (by decide) e13 (by decide +kernel)
theorem e14 : F 7864290 = 1012032 := b14 (524286,1012032) (by decide)

def r15 : List (ℕ × ℕ) := [(212561,1037655),(263271,1043763),(524286,1075168)]
theorem b15 : Good 7864290 r15 := certifyBlock 7864290 524286 4096 1012032 r15 (by decide) e14 (by decide +kernel)
theorem e15 : F 8388576 = 1075168 := b15 (524286,1075168) (by decide)

def r16 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175)]
theorem b16 : Good 8388576 r16 := certifyBlock 8388576 524286 8192 1075168 r16 (by decide) e15 (by decide +kernel)
theorem e16 : F 8912862 = 1138175 := b16 (524286,1138175) (by decide)

def r17 : List (ℕ × ℕ) := [(287749,1172591),(524286,1200863)]
theorem b17 : Good 8912862 r17 := certifyBlock 8912862 524286 8192 1138175 r17 (by decide) e16 (by decide +kernel)
theorem e17 : F 9437148 = 1200863 := b17 (524286,1200863) (by decide)

def r18 : List (ℕ × ℕ) := [(108255,1213752),(437543,1252941),(524286,1263309)]
theorem b18 : Good 9437148 r18 := certifyBlock 9437148 524286 8192 1200863 r18 (by decide) e17 (by decide +kernel)
theorem e18 : F 9961434 = 1263309 := b18 (524286,1263309) (by decide)

def r19 : List (ℕ × ℕ) := [(226769,1290264),(427349,1314108),(524286,1325528)]
theorem b19 : Good 9961434 r19 := certifyBlock 9961434 524286 8192 1263309 r19 (by decide) e18 (by decide +kernel)
theorem e19 : F 10485720 = 1325528 := b19 (524286,1325528) (by decide)

def r20 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735)]
theorem b20 : Good 10485720 r20 := certifyBlock 10485720 524286 8192 1325528 r20 (by decide) e19 (by decide +kernel)
theorem e20 : F 11010006 = 1387735 := b20 (524286,1387735) (by decide)

def r21 : List (ℕ × ℕ) := [(28589,1391148),(283853,1421189),(524181,1449598),(524286,1449611)]
theorem b21 : Good 11010006 r21 := certifyBlock 11010006 524286 8192 1387735 r21 (by decide) e20 (by decide +kernel)
theorem e21 : F 11534292 = 1449611 := b21 (524286,1449611) (by decide)

def r22 : List (ℕ × ℕ) := [(227167,1476358),(441247,1501549),(462733,1504069),(524286,1511319)]
theorem b22 : Good 11534292 r22 := certifyBlock 11534292 524286 8192 1449611 r22 (by decide) e21 (by decide +kernel)
theorem e22 : F 12058578 = 1511319 := b22 (524286,1511319) (by decide)

def r23 : List (ℕ × ℕ) := [(118489,1525314),(308609,1547708),(332018,1550468),(487761,1568682),(524286,1572957)]
theorem b23 : Good 12058578 r23 := certifyBlock 12058578 524286 8192 1511319 r23 (by decide) e22 (by decide +kernel)
theorem e23 : F 12582864 = 1572957 := b23 (524286,1572957) (by decide)

def r24 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
theorem b24 : Good 12582864 r24 := certifyBlock 12582864 524286 8192 1572957 r24 (by decide) e23 (by decide +kernel)
theorem e24 : F 13107150 = 1634349 := b24 (524286,1634349) (by decide)

def r25 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715)]
theorem b25 : Good 13107150 r25 := certifyBlock 13107150 524286 8192 1634349 r25 (by decide) e24 (by decide +kernel)
theorem e25 : F 13631436 = 1695715 := b25 (524286,1695715) (by decide)

def r26 : List (ℕ × ℕ) := [(93623,1706648),(186423,1717509),(212529,1720515),(273311,1727637),(354335,1737100),(430039,1745897),(500415,1754116),(524286,1756945)]
theorem b26 : Good 13631436 r26 := certifyBlock 13631436 524286 8192 1695715 r26 (by decide) e25 (by decide +kernel)
theorem e26 : F 14155722 = 1756945 := b26 (524286,1756945) (by decide)

def r27 : List (ℕ × ℕ) := [(41881,1761794),(103305,1768975),(160753,1775674),(214345,1781902),(264169,1787641),(310081,1793021),(353121,1798005),(392993,1802624),(429945,1806890),(464073,1810823),(495537,1814541),(524286,1817940)]
theorem b27 : Good 14155722 r27 := certifyBlock 14155722 524286 8192 1756945 r27 (by decide) e26 (by decide +kernel)
theorem e27 : F 14680008 = 1817940 := b27 (524286,1817940) (by decide)

def r28 : List (ℕ × ℕ) := [(995,1818058),(29131,1821287),(54963,1824240),(78587,1826994),(100619,1829558),(121131,1831957),(140323,1834178),(158091,1836260),(174747,1838208),(190331,1840060),(205147,1841709),(218339,1843230),(230507,1844631),(241715,1845937),(252163,1847196),(262235,1848384),(271739,1849502),(280683,1850535),(288947,1851509),(296739,1852452),(304283,1853313),(311171,1854111),(317555,1854874),(323659,1855594),(329419,1856283),(334931,1856921),(340035,1857512),(344763,1858065),(349187,1858572),(353243,1859051),(357075,1859495),(360627,1859923),(364051,1860346),(367435,1860734),(370539,1861084),(373339,1861397),(375843,1861685),(378147,1861938),(380171,1862192),(382203,1862413),(383971,1862629),(385699,1862841),(387395,1863044),(389019,1863233),(390531,1863400),(391867,1863575),(393267,1863745),(394627,1863910),(395947,1864054),(397099,1864183),(398131,1864299),(399059,1864418),(400011,1864521),(400835,1864607),(401523,1864683),(402131,1864750),(402667,1864806),(403115,1864854),(403499,1864901),(403875,1864946),(404235,1864985),(404547,1865012),(404763,1865044),(405019,1865077),(405283,1865108),(405531,1865135),(405747,1865162),(405963,1865187),(406163,1865215),(406387,1865245),(406627,1865262),(406763,1865277),(406883,1865295),(407027,1865315),(407187,1865334),(407339,1865353),(407491,1865367),(407603,1865380),(407707,1865392),(407803,1865400),(407867,1865408),(407931,1865416),(407995,1865425),(408067,1865436),(408155,1865443),(408211,1865453),(408291,1865465),(408387,1865477),(408483,1865484),(408539,1865491),(408595,1865496),(408635,1865502),(408683,1865506),(408715,1865510),(408747,1865518),(408811,1865528),(408891,1865537),(408963,1865545),(409027,1865553),(409091,1865556),(409115,1865558),(409131,1865560),(409147,1865562),(409163,1865564),(409179,1865566),(409195,1865568),(409211,1865571),(409235,1865576),(409275,1865581),(409315,1865586),(409355,1865592),(409403,1865599),(409459,1865605),(409507,1865609),(409539,1865611),(409555,1865613),(409571,1865616),(409595,1865619),(409619,1865620),(409627,1865621),(409635,1865622),(524286,1879012)]
theorem b28 : Good 14680008 r28 := certifyBlock 14680008 524286 8192 1817940 r28 (by decide) e27 (by decide +kernel)
theorem e28 : F 15204294 = 1879012 := b28 (524286,1879012) (by decide)

def r29 : List (ℕ × ℕ) := [(16926,1880891),(524286,1939679)]
theorem b29 : Good 15204294 r29 := certifyBlock 15204294 524286 8192 1879012 r29 (by decide) e28 (by decide +kernel)
theorem e29 : F 15728580 = 1939679 := b29 (524286,1939679) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,2000385)]
theorem b30 : Good 15728580 r30 := certifyBlock 15728580 524286 8192 1939679 r30 (by decide) e29 (by decide +kernel)
theorem e30 : F 16252866 = 2000385 := b30 (524286,2000385) (by decide)

def r31 : List (ℕ × ℕ) := [(524286,2060984)]
theorem b31 : Good 16252866 r31 := certifyBlock 16252866 524286 8192 2000385 r31 (by decide) e30 (by decide +kernel)
theorem e31 : F 16777152 = 2060984 := b31 (524286,2060984) (by decide)

def r32 : List (ℕ × ℕ) := [(37529,2065290),(104265,2073026),(197022,2083732),(524286,2121262)]
theorem b32 : Good 16777152 r32 := certifyBlock 16777152 524286 8192 2060984 r32 (by decide) e31 (by decide +kernel)
theorem e32 : F 17301438 = 2121262 := b32 (524286,2121262) (by decide)

def r33 : List (ℕ × ℕ) := [(524286,2181545)]
theorem b33 : Good 17301438 r33 := certifyBlock 17301438 524286 8192 2121262 r33 (by decide) e32 (by decide +kernel)
theorem e33 : F 17825724 = 2181545 := b33 (524286,2181545) (by decide)

def r34 : List (ℕ × ℕ) := [(524286,2241774)]
theorem b34 : Good 17825724 r34 := certifyBlock 17825724 524286 8192 2181545 r34 (by decide) e33 (by decide +kernel)
theorem e34 : F 18350010 = 2241774 := b34 (524286,2241774) (by decide)

def r35 : List (ℕ × ℕ) := [(32062,2245457),(524286,2301947)]
theorem b35 : Good 18350010 r35 := certifyBlock 18350010 524286 8192 2241774 r35 (by decide) e34 (by decide +kernel)
theorem e35 : F 18874296 = 2301947 := b35 (524286,2301947) (by decide)

def r36 : List (ℕ × ℕ) := [(524286,2362082)]
theorem b36 : Good 18874296 r36 := certifyBlock 18874296 524286 8192 2301947 r36 (by decide) e35 (by decide +kernel)
theorem e36 : F 19398582 = 2362082 := b36 (524286,2362082) (by decide)

def r37 : List (ℕ × ℕ) := [(514910,2421123),(524286,2422195)]
theorem b37 : Good 19398582 r37 := certifyBlock 19398582 524286 8192 2362082 r37 (by decide) e36 (by decide +kernel)
theorem e37 : F 19922868 = 2422195 := b37 (524286,2422195) (by decide)

def r38 : List (ℕ × ℕ) := [(320259,2458763),(524286,2482062)]
theorem b38 : Good 19922868 r38 := certifyBlock 19922868 524286 8192 2422195 r38 (by decide) e37 (by decide +kernel)
theorem e38 : F 20447154 = 2482062 := b38 (524286,2482062) (by decide)

def r39 : List (ℕ × ℕ) := [(524286,2541694)]
theorem b39 : Good 20447154 r39 := certifyBlock 20447154 524286 8192 2482062 r39 (by decide) e38 (by decide +kernel)
theorem e39 : F 20971440 = 2541694 := b39 (524286,2541694) (by decide)

def r40 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343)]
theorem b40 : Good 20971440 r40 := certifyBlock 20971440 524286 8192 2541694 r40 (by decide) e39 (by decide +kernel)
theorem e40 : F 21495726 = 2601343 := b40 (524286,2601343) (by decide)

def r41 : List (ℕ × ℕ) := [(349992,2641125),(524286,2660947)]
theorem b41 : Good 21495726 r41 := certifyBlock 21495726 524286 8192 2601343 r41 (by decide) e40 (by decide +kernel)
theorem e41 : F 22020012 = 2660947 := b41 (524286,2660947) (by decide)

def r42 : List (ℕ × ℕ) := [(524286,2720557)]
theorem b42 : Good 22020012 r42 := certifyBlock 22020012 524286 8192 2660947 r42 (by decide) e41 (by decide +kernel)
theorem e42 : F 22544298 = 2720557 := b42 (524286,2720557) (by decide)

def r43 : List (ℕ × ℕ) := [(308944,2755710),(524286,2780095)]
theorem b43 : Good 22544298 r43 := certifyBlock 22544298 524286 8192 2720557 r43 (by decide) e42 (by decide +kernel)
theorem e43 : F 23068584 = 2780095 := b43 (524286,2780095) (by decide)

def r44 : List (ℕ × ℕ) := [(524286,2839484)]
theorem b44 : Good 23068584 r44 := certifyBlock 23068584 524286 8192 2780095 r44 (by decide) e43 (by decide +kernel)
theorem e44 : F 23592870 = 2839484 := b44 (524286,2839484) (by decide)

def r45 : List (ℕ × ℕ) := [(25536,2842361),(524286,2898602)]
theorem b45 : Good 23592870 r45 := certifyBlock 23592870 524286 8192 2839484 r45 (by decide) e44 (by decide +kernel)
theorem e45 : F 24117156 = 2898602 := b45 (524286,2898602) (by decide)

def r46 : List (ℕ × ℕ) := [(133486,2913717),(524286,2957829)]
theorem b46 : Good 24117156 r46 := certifyBlock 24117156 524286 8192 2898602 r46 (by decide) e45 (by decide +kernel)
theorem e46 : F 24641442 = 2957829 := b46 (524286,2957829) (by decide)

def r47 : List (ℕ × ℕ) := [(524286,3017109)]
theorem b47 : Good 24641442 r47 := certifyBlock 24641442 524286 8192 2957829 r47 (by decide) e46 (by decide +kernel)
theorem e47 : F 25165728 = 3017109 := b47 (524286,3017109) (by decide)

def r48 : List (ℕ × ℕ) := [(427974,3065309),(524286,3076191)]
theorem b48 : Good 25165728 r48 := certifyBlock 25165728 524286 8192 3017109 r48 (by decide) e47 (by decide +kernel)
theorem e48 : F 25690014 = 3076191 := b48 (524286,3076191) (by decide)

def r49 : List (ℕ × ℕ) := [(524286,3135202)]
theorem b49 : Good 25690014 r49 := certifyBlock 25690014 524286 8192 3076191 r49 (by decide) e48 (by decide +kernel)
theorem e49 : F 26214300 = 3135202 := b49 (524286,3135202) (by decide)

def r50 : List (ℕ × ℕ) := [(524286,3194166)]
theorem b50 : Good 26214300 r50 := certifyBlock 26214300 524286 8192 3135202 r50 (by decide) e49 (by decide +kernel)
theorem e50 : F 26738586 = 3194166 := b50 (524286,3194166) (by decide)

def r51 : List (ℕ × ℕ) := [(143648,3210262),(332202,3231448),(504073,3250630),(524286,3252896)]
theorem b51 : Good 26738586 r51 := certifyBlock 26738586 524286 8192 3194166 r51 (by decide) e50 (by decide +kernel)
theorem e51 : F 27262872 = 3252896 := b51 (524286,3252896) (by decide)

def r52 : List (ℕ × ℕ) := [(524286,3311699)]
theorem b52 : Good 27262872 r52 := certifyBlock 27262872 524286 8192 3252896 r52 (by decide) e51 (by decide +kernel)
theorem e52 : F 27787158 = 3311699 := b52 (524286,3311699) (by decide)

def r53 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533)]
theorem b53 : Good 27787158 r53 := certifyBlock 27787158 524286 8192 3311699 r53 (by decide) e52 (by decide +kernel)
theorem e53 : F 28311444 = 3370533 := b53 (524286,3370533) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,3429368)]
theorem b54 : Good 28311444 r54 := certifyBlock 28311444 524286 8192 3370533 r54 (by decide) e53 (by decide +kernel)
theorem e54 : F 28835730 = 3429368 := b54 (524286,3429368) (by decide)

def r55 : List (ℕ × ℕ) := [(454010,3480088),(524286,3487941)]
theorem b55 : Good 28835730 r55 := certifyBlock 28835730 524286 8192 3429368 r55 (by decide) e54 (by decide +kernel)
theorem e55 : F 29360016 = 3487941 := b55 (524286,3487941) (by decide)

def r56 : List (ℕ × ℕ) := [(524286,3546473)]
theorem b56 : Good 29360016 r56 := certifyBlock 29360016 524286 8192 3487941 r56 (by decide) e55 (by decide +kernel)
theorem e56 : F 29884302 = 3546473 := b56 (524286,3546473) (by decide)

def r57 : List (ℕ × ℕ) := [(523553,3604998),(524286,3605076)]
theorem b57 : Good 29884302 r57 := certifyBlock 29884302 524286 8192 3546473 r57 (by decide) e56 (by decide +kernel)
theorem e57 : F 30408588 = 3605076 := b57 (524286,3605076) (by decide)

def r58 : List (ℕ × ℕ) := [(163983,3623389),(524286,3663427)]
theorem b58 : Good 30408588 r58 := certifyBlock 30408588 524286 8192 3605076 r58 (by decide) e57 (by decide +kernel)
theorem e58 : F 30932874 = 3663427 := b58 (524286,3663427) (by decide)

def r59 : List (ℕ × ℕ) := [(524286,3721869)]
theorem b59 : Good 30932874 r59 := certifyBlock 30932874 524286 8192 3663427 r59 (by decide) e58 (by decide +kernel)
theorem e59 : F 31457160 = 3721869 := b59 (524286,3721869) (by decide)

def r60 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329)]
theorem b60 : Good 31457160 r60 := certifyBlock 31457160 524286 8192 3721869 r60 (by decide) e59 (by decide +kernel)
theorem e60 : F 31981446 = 3780329 := b60 (524286,3780329) (by decide)

def r61 : List (ℕ × ℕ) := [(493150,3835033),(524286,3838484)]
theorem b61 : Good 31981446 r61 := certifyBlock 31981446 524286 8192 3780329 r61 (by decide) e60 (by decide +kernel)
theorem e61 : F 32505732 = 3838484 := b61 (524286,3838484) (by decide)

def r62 : List (ℕ × ℕ) := [(524286,3896796)]
theorem b62 : Good 32505732 r62 := certifyBlock 32505732 524286 8192 3838484 r62 (by decide) e61 (by decide +kernel)
theorem e62 : F 33030018 = 3896796 := b62 (524286,3896796) (by decide)

def r63 : List (ℕ × ℕ) := [(2938,3897142),(394870,3940713),(524286,3955092)]
theorem b63 : Good 33030018 r63 := certifyBlock 33030018 524286 8192 3896796 r63 (by decide) e62 (by decide +kernel)
theorem e63 : F 33554304 = 3955092 := b63 (524286,3955092) (by decide)

def r64 : List (ℕ × ℕ) := [(524286,4013328)]
theorem b64 : Good 33554304 r64 := certifyBlock 33554304 524286 12288 3955092 r64 (by decide) e63 (by decide +kernel)
theorem e64 : F 34078590 = 4013328 := b64 (524286,4013328) (by decide)

def r65 : List (ℕ × ℕ) := [(21450,4015700),(244578,4040390),(524286,4071329)]
theorem b65 : Good 34078590 r65 := certifyBlock 34078590 524286 12288 4013328 r65 (by decide) e64 (by decide +kernel)
theorem e65 : F 34602876 = 4071329 := b65 (524286,4071329) (by decide)

def r66 : List (ℕ × ℕ) := [(524286,4129445)]
theorem b66 : Good 34602876 r66 := certifyBlock 34602876 524286 12288 4071329 r66 (by decide) e65 (by decide +kernel)
theorem e66 : F 35127162 = 4129445 := b66 (524286,4129445) (by decide)

def r67 : List (ℕ × ℕ) := [(43260,4134242),(524286,4187438)]
theorem b67 : Good 35127162 r67 := certifyBlock 35127162 524286 12288 4129445 r67 (by decide) e66 (by decide +kernel)
theorem e67 : F 35651448 = 4187438 := b67 (524286,4187438) (by decide)

def r68 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556)]
theorem b68 : Good 35651448 r68 := certifyBlock 35651448 524286 12288 4187438 r68 (by decide) e67 (by decide +kernel)
theorem e68 : F 36175734 = 4245556 := b68 (524286,4245556) (by decide)

def r69 : List (ℕ × ℕ) := [(524286,4303427)]
theorem b69 : Good 36175734 r69 := certifyBlock 36175734 524286 12288 4245556 r69 (by decide) e68 (by decide +kernel)
theorem e69 : F 36700020 = 4303427 := b69 (524286,4303427) (by decide)

def r70 : List (ℕ × ℕ) := [(18303,4305404),(524286,4361229)]
theorem b70 : Good 36700020 r70 := certifyBlock 36700020 524286 12288 4303427 r70 (by decide) e69 (by decide +kernel)
theorem e70 : F 37224306 = 4361229 := b70 (524286,4361229) (by decide)

def r71 : List (ℕ × ℕ) := [(198735,4383125),(406533,4406072),(524286,4419102)]
theorem b71 : Good 37224306 r71 := certifyBlock 37224306 524286 12288 4361229 r71 (by decide) e70 (by decide +kernel)
theorem e71 : F 37748592 = 4419102 := b71 (524286,4419102) (by decide)

def r72 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865)]
theorem b72 : Good 37748592 r72 := certifyBlock 37748592 524286 12288 4419102 r72 (by decide) e71 (by decide +kernel)
theorem e72 : F 38272878 = 4476865 := b72 (524286,4476865) (by decide)

def r73 : List (ℕ × ℕ) := [(431173,4524314),(524286,4534562)]
theorem b73 : Good 38272878 r73 := certifyBlock 38272878 524286 12288 4476865 r73 (by decide) e72 (by decide +kernel)
theorem e73 : F 38797164 = 4534562 := b73 (524286,4534562) (by decide)

def r74 : List (ℕ × ℕ) := [(377656,4576011),(486612,4587988),(524286,4592117)]
theorem b74 : Good 38797164 r74 := certifyBlock 38797164 524286 12288 4534562 r74 (by decide) e73 (by decide +kernel)
theorem e74 : F 39321450 = 4592117 := b74 (524286,4592117) (by decide)

def r75 : List (ℕ × ℕ) := [(503555,4647520),(524286,4649771)]
theorem b75 : Good 39321450 r75 := certifyBlock 39321450 524286 12288 4592117 r75 (by decide) e74 (by decide +kernel)
theorem e75 : F 39845736 = 4649771 := b75 (524286,4649771) (by decide)

def r76 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349)]
theorem b76 : Good 39845736 r76 := certifyBlock 39845736 524286 12288 4649771 r76 (by decide) e75 (by decide +kernel)
theorem e76 : F 40370022 = 4707349 := b76 (524286,4707349) (by decide)

def r77 : List (ℕ × ℕ) := [(433265,4755110),(524286,4765088)]
theorem b77 : Good 40370022 r77 := certifyBlock 40370022 524286 12288 4707349 r77 (by decide) e76 (by decide +kernel)
theorem e77 : F 40894308 = 4765088 := b77 (524286,4765088) (by decide)

def r78 : List (ℕ × ℕ) := [(249879,4792474),(351234,4803602),(524286,4822660)]
theorem b78 : Good 40894308 r78 := certifyBlock 40894308 524286 12288 4765088 r78 (by decide) e77 (by decide +kernel)
theorem e78 : F 41418594 = 4822660 := b78 (524286,4822660) (by decide)

def r79 : List (ℕ × ℕ) := [(239130,4848793),(524286,4880089)]
theorem b79 : Good 41418594 r79 := certifyBlock 41418594 524286 12288 4822660 r79 (by decide) e78 (by decide +kernel)
theorem e79 : F 41942880 = 4880089 := b79 (524286,4880089) (by decide)

def r80 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
theorem b80 : Good 41942880 r80 := certifyBlock 41942880 524286 12288 4880089 r80 (by decide) e79 (by decide +kernel)
theorem e80 : F 42467166 = 4937398 := b80 (524286,4937398) (by decide)

def r81 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851)]
theorem b81 : Good 42467166 r81 := certifyBlock 42467166 524286 12288 4937398 r81 (by decide) e80 (by decide +kernel)
theorem e81 : F 42991452 = 4994851 := b81 (524286,4994851) (by decide)

def r82 : List (ℕ × ℕ) := [(51713,5000558),(340398,5032102),(524286,5052244)]
theorem b82 : Good 42991452 r82 := certifyBlock 42991452 524286 12288 4994851 r82 (by decide) e81 (by decide +kernel)
theorem e82 : F 43515738 = 5052244 := b82 (524286,5052244) (by decide)

def r83 : List (ℕ × ℕ) := [(84236,5061419),(333431,5088618),(524286,5109559)]
theorem b83 : Good 43515738 r83 := certifyBlock 43515738 524286 12288 5052244 r83 (by decide) e82 (by decide +kernel)
theorem e83 : F 44040024 = 5109559 := b83 (524286,5109559) (by decide)

def r84 : List (ℕ × ℕ) := [(40336,5113938),(255556,5137403),(455009,5159323),(524286,5166863)]
theorem b84 : Good 44040024 r84 := certifyBlock 44040024 524286 12288 5109559 r84 (by decide) e83 (by decide +kernel)
theorem e84 : F 44564310 = 5166863 := b84 (524286,5166863) (by decide)

def r85 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021)]
theorem b85 : Good 44564310 r85 := certifyBlock 44564310 524286 12288 5166863 r85 (by decide) e84 (by decide +kernel)
theorem e85 : F 45088596 = 5224021 := b85 (524286,5224021) (by decide)

def r86 : List (ℕ × ℕ) := [(72743,5231992),(210443,5247020),(338181,5260950),(456586,5273893),(524286,5281322)]
theorem b86 : Good 45088596 r86 := certifyBlock 45088596 524286 12288 5224021 r86 (by decide) e85 (by decide +kernel)
theorem e86 : F 45612882 = 5281322 := b86 (524286,5281322) (by decide)

def r87 : List (ℕ × ℕ) := [(11194,5282543),(42316,5286005),(145268,5297154),(240034,5307546),(328366,5317100),(409575,5325971),(484979,5334206),(524286,5338482)]
theorem b87 : Good 45612882 r87 := certifyBlock 45612882 524286 12288 5281322 r87 (by decide) e86 (by decide +kernel)
theorem e87 : F 46137168 = 5338482 := b87 (524286,5338482) (by decide)

def r88 : List (ℕ × ℕ) := [(30690,5341800),(95239,5348845),(155122,5355368),(210567,5361437),(262154,5367061),(309958,5372301),(354498,5377109),(395366,5381494),(432638,5385526),(466910,5389323),(499185,5392820),(524286,5395526)]
theorem b88 : Good 46137168 r88 := certifyBlock 46137168 524286 12288 5338482 r88 (by decide) e87 (by decide +kernel)
theorem e88 : F 46661454 = 5395526 := b88 (524286,5395526) (by decide)

def r89 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
theorem b89 : Good 46661454 r89 := certifyBlock 46661454 524286 12288 5395526 r89 (by decide) e88 (by decide +kernel)
theorem e89 : F 47185740 = 5452661 := b89 (524286,5452661) (by decide)

def r90 : List (ℕ × ℕ) := [(524286,5509882)]
theorem b90 : Good 47185740 r90 := certifyBlock 47185740 524286 12288 5452661 r90 (by decide) e89 (by decide +kernel)
theorem e90 : F 47710026 = 5509882 := b90 (524286,5509882) (by decide)

def r91 : List (ℕ × ℕ) := [(338259,5546699),(524286,5566912)]
theorem b91 : Good 47710026 r91 := certifyBlock 47710026 524286 12288 5509882 r91 (by decide) e90 (by decide +kernel)
theorem e91 : F 48234312 = 5566912 := b91 (524286,5566912) (by decide)

def r92 : List (ℕ × ℕ) := [(524286,5623986)]
theorem b92 : Good 48234312 r92 := certifyBlock 48234312 524286 12288 5566912 r92 (by decide) e91 (by decide +kernel)
theorem e92 : F 48758598 = 5623986 := b92 (524286,5623986) (by decide)

def r93 : List (ℕ × ℕ) := [(524286,5681030)]
theorem b93 : Good 48758598 r93 := certifyBlock 48758598 524286 12288 5623986 r93 (by decide) e92 (by decide +kernel)
theorem e93 : F 49282884 = 5681030 := b93 (524286,5681030) (by decide)

def r94 : List (ℕ × ℕ) := [(524286,5737830)]
theorem b94 : Good 49282884 r94 := certifyBlock 49282884 524286 12288 5681030 r94 (by decide) e93 (by decide +kernel)
theorem e94 : F 49807170 = 5737830 := b94 (524286,5737830) (by decide)

def r95 : List (ℕ × ℕ) := [(524286,5794685)]
theorem b95 : Good 49807170 r95 := certifyBlock 49807170 524286 12288 5737830 r95 (by decide) e94 (by decide +kernel)
theorem e95 : F 50331456 = 5794685 := b95 (524286,5794685) (by decide)

def r96 : List (ℕ × ℕ) := [(524286,5851586)]
theorem b96 : Good 50331456 r96 := certifyBlock 50331456 524286 12288 5794685 r96 (by decide) e95 (by decide +kernel)
theorem e96 : F 50855742 = 5851586 := b96 (524286,5851586) (by decide)

def r97 : List (ℕ × ℕ) := [(524286,5908635)]
theorem b97 : Good 50855742 r97 := certifyBlock 50855742 524286 12288 5851586 r97 (by decide) e96 (by decide +kernel)
theorem e97 : F 51380028 = 5908635 := b97 (524286,5908635) (by decide)

def r98 : List (ℕ × ℕ) := [(29802,5911813),(524286,5965377)]
theorem b98 : Good 51380028 r98 := certifyBlock 51380028 524286 12288 5908635 r98 (by decide) e97 (by decide +kernel)
theorem e98 : F 51904314 = 5965377 := b98 (524286,5965377) (by decide)

def r99 : List (ℕ × ℕ) := [(431816,6012268),(524286,6022289)]
theorem b99 : Good 51904314 r99 := certifyBlock 51904314 524286 12288 5965377 r99 (by decide) e98 (by decide +kernel)
theorem e99 : F 52428600 = 6022289 := b99 (524286,6022289) (by decide)

def r100 : List (ℕ × ℕ) := [(524286,6079010)]
theorem b100 : Good 52428600 r100 := certifyBlock 52428600 524286 12288 6022289 r100 (by decide) e99 (by decide +kernel)
theorem e100 : F 52952886 = 6079010 := b100 (524286,6079010) (by decide)

def r101 : List (ℕ × ℕ) := [(524286,6135637)]
theorem b101 : Good 52952886 r101 := certifyBlock 52952886 524286 12288 6079010 r101 (by decide) e100 (by decide +kernel)
theorem e101 : F 53477172 = 6135637 := b101 (524286,6135637) (by decide)

def r102 : List (ℕ × ℕ) := [(524286,6192425)]
theorem b102 : Good 53477172 r102 := certifyBlock 53477172 524286 12288 6135637 r102 (by decide) e101 (by decide +kernel)
theorem e102 : F 54001458 = 6192425 := b102 (524286,6192425) (by decide)

def r103 : List (ℕ × ℕ) := [(524286,6249261)]
theorem b103 : Good 54001458 r103 := certifyBlock 54001458 524286 12288 6192425 r103 (by decide) e102 (by decide +kernel)
theorem e103 : F 54525744 = 6249261 := b103 (524286,6249261) (by decide)

def r104 : List (ℕ × ℕ) := [(170112,6267631),(524286,6306116)]
theorem b104 : Good 54525744 r104 := certifyBlock 54525744 524286 12288 6249261 r104 (by decide) e103 (by decide +kernel)
theorem e104 : F 55050030 = 6306116 := b104 (524286,6306116) (by decide)

def r105 : List (ℕ × ℕ) := [(524286,6362519)]
theorem b105 : Good 55050030 r105 := certifyBlock 55050030 524286 12288 6306116 r105 (by decide) e104 (by decide +kernel)
theorem e105 : F 55574316 = 6362519 := b105 (524286,6362519) (by decide)

def r106 : List (ℕ × ℕ) := [(524286,6419141)]
theorem b106 : Good 55574316 r106 := certifyBlock 55574316 524286 12288 6362519 r106 (by decide) e105 (by decide +kernel)
theorem e106 : F 56098602 = 6419141 := b106 (524286,6419141) (by decide)

def r107 : List (ℕ × ℕ) := [(524286,6475671)]
theorem b107 : Good 56098602 r107 := certifyBlock 56098602 524286 12288 6419141 r107 (by decide) e106 (by decide +kernel)
theorem e107 : F 56622888 = 6475671 := b107 (524286,6475671) (by decide)

def r108 : List (ℕ × ℕ) := [(524286,6532038)]
theorem b108 : Good 56622888 r108 := certifyBlock 56622888 524286 12288 6475671 r108 (by decide) e107 (by decide +kernel)
theorem e108 : F 57147174 = 6532038 := b108 (524286,6532038) (by decide)

def r109 : List (ℕ × ℕ) := [(524286,6588424)]
theorem b109 : Good 57147174 r109 := certifyBlock 57147174 524286 12288 6532038 r109 (by decide) e108 (by decide +kernel)
theorem e109 : F 57671460 = 6588424 := b109 (524286,6588424) (by decide)

def r110 : List (ℕ × ℕ) := [(226758,6612841),(524286,6645017)]
theorem b110 : Good 57671460 r110 := certifyBlock 57671460 524286 12288 6588424 r110 (by decide) e109 (by decide +kernel)
theorem e110 : F 58195746 = 6645017 := b110 (524286,6645017) (by decide)

def r111 : List (ℕ × ℕ) := [(524286,6701370)]
theorem b111 : Good 58195746 r111 := certifyBlock 58195746 524286 12288 6645017 r111 (by decide) e110 (by decide +kernel)
theorem e111 : F 58720032 = 6701370 := b111 (524286,6701370) (by decide)

def r112 : List (ℕ × ℕ) := [(524286,6757832)]
theorem b112 : Good 58720032 r112 := certifyBlock 58720032 524286 12288 6701370 r112 (by decide) e111 (by decide +kernel)
theorem e112 : F 59244318 = 6757832 := b112 (524286,6757832) (by decide)

def r113 : List (ℕ × ℕ) := [(24199,6760431),(524286,6814027)]
theorem b113 : Good 59244318 r113 := certifyBlock 59244318 524286 12288 6757832 r113 (by decide) e112 (by decide +kernel)
theorem e113 : F 59768604 = 6814027 := b113 (524286,6814027) (by decide)

def r114 : List (ℕ × ℕ) := [(524286,6870381)]
theorem b114 : Good 59768604 r114 := certifyBlock 59768604 524286 12288 6814027 r114 (by decide) e113 (by decide +kernel)
theorem e114 : F 60292890 = 6870381 := b114 (524286,6870381) (by decide)

def r115 : List (ℕ × ℕ) := [(524286,6926703)]
theorem b115 : Good 60292890 r115 := certifyBlock 60292890 524286 12288 6870381 r115 (by decide) e114 (by decide +kernel)
theorem e115 : F 60817176 = 6926703 := b115 (524286,6926703) (by decide)

def r116 : List (ℕ × ℕ) := [(187932,6946893),(524286,6982901)]
theorem b116 : Good 60817176 r116 := certifyBlock 60817176 524286 12288 6926703 r116 (by decide) e115 (by decide +kernel)
theorem e116 : F 61341462 = 6982901 := b116 (524286,6982901) (by decide)

def r117 : List (ℕ × ℕ) := [(524286,7039293)]
theorem b117 : Good 61341462 r117 := certifyBlock 61341462 524286 12288 6982901 r117 (by decide) e116 (by decide +kernel)
theorem e117 : F 61865748 = 7039293 := b117 (524286,7039293) (by decide)

def r118 : List (ℕ × ℕ) := [(524286,7095649)]
theorem b118 : Good 61865748 r118 := certifyBlock 61865748 524286 12288 7039293 r118 (by decide) e117 (by decide +kernel)
theorem e118 : F 62390034 = 7095649 := b118 (524286,7095649) (by decide)

def r119 : List (ℕ × ℕ) := [(524286,7151904)]
theorem b119 : Good 62390034 r119 := certifyBlock 62390034 524286 12288 7095649 r119 (by decide) e118 (by decide +kernel)
theorem e119 : F 62914320 = 7151904 := b119 (524286,7151904) (by decide)

def r120 : List (ℕ × ℕ) := [(524286,7208153)]
theorem b120 : Good 62914320 r120 := certifyBlock 62914320 524286 12288 7151904 r120 (by decide) e119 (by decide +kernel)
theorem e120 : F 63438606 = 7208153 := b120 (524286,7208153) (by decide)

def r121 : List (ℕ × ℕ) := [(524286,7264276)]
theorem b121 : Good 63438606 r121 := certifyBlock 63438606 524286 12288 7208153 r121 (by decide) e120 (by decide +kernel)
theorem e121 : F 63962892 = 7264276 := b121 (524286,7264276) (by decide)

def r122 : List (ℕ × ℕ) := [(48684,7269584),(524286,7320623)]
theorem b122 : Good 63962892 r122 := certifyBlock 63962892 524286 12288 7264276 r122 (by decide) e121 (by decide +kernel)
theorem e122 : F 64487178 = 7320623 := b122 (524286,7320623) (by decide)

def r123 : List (ℕ × ℕ) := [(524286,7376681)]
theorem b123 : Good 64487178 r123 := certifyBlock 64487178 524286 12288 7320623 r123 (by decide) e122 (by decide +kernel)
theorem e123 : F 65011464 = 7376681 := b123 (524286,7376681) (by decide)

def r124 : List (ℕ × ℕ) := [(524286,7432876)]
theorem b124 : Good 65011464 r124 := certifyBlock 65011464 524286 12288 7376681 r124 (by decide) e123 (by decide +kernel)
theorem e124 : F 65535750 = 7432876 := b124 (524286,7432876) (by decide)

def r125 : List (ℕ × ℕ) := [(524286,7488859)]
theorem b125 : Good 65535750 r125 := certifyBlock 65535750 524286 12288 7432876 r125 (by decide) e124 (by decide +kernel)
theorem e125 : F 66060036 = 7488859 := b125 (524286,7488859) (by decide)

def r126 : List (ℕ × ℕ) := [(316030,7522641),(524286,7544974)]
theorem b126 : Good 66060036 r126 := certifyBlock 66060036 524286 12288 7488859 r126 (by decide) e125 (by decide +kernel)
theorem e126 : F 66584322 = 7544974 := b126 (524286,7544974) (by decide)

def r127 : List (ℕ × ℕ) := [(331473,7580265),(524286,7600828)]
theorem b127 : Good 66584322 r127 := certifyBlock 66584322 524286 12288 7544974 r127 (by decide) e126 (by decide +kernel)
theorem e127 : F 67108608 = 7600828 := b127 (524286,7600828) (by decide)

def r128 : List (ℕ × ℕ) := [(524286,7656979)]
theorem b128 : Good 67108608 r128 := certifyBlock 67108608 524286 12288 7600828 r128 (by decide) e127 (by decide +kernel)
theorem e128 : F 67632894 = 7656979 := b128 (524286,7656979) (by decide)

def r129 : List (ℕ × ℕ) := [(524286,7712763)]
theorem b129 : Good 67632894 r129 := certifyBlock 67632894 524286 12288 7656979 r129 (by decide) e128 (by decide +kernel)
theorem e129 : F 68157180 = 7712763 := b129 (524286,7712763) (by decide)

def r130 : List (ℕ × ℕ) := [(524286,7768837)]
theorem b130 : Good 68157180 r130 := certifyBlock 68157180 524286 12288 7712763 r130 (by decide) e129 (by decide +kernel)
theorem e130 : F 68681466 = 7768837 := b130 (524286,7768837) (by decide)

def r131 : List (ℕ × ℕ) := [(524286,7824689)]
theorem b131 : Good 68681466 r131 := certifyBlock 68681466 524286 12288 7768837 r131 (by decide) e130 (by decide +kernel)
theorem e131 : F 69205752 = 7824689 := b131 (524286,7824689) (by decide)

def r132 : List (ℕ × ℕ) := [(506172,7878721),(524286,7880642)]
theorem b132 : Good 69205752 r132 := certifyBlock 69205752 524286 12288 7824689 r132 (by decide) e131 (by decide +kernel)
theorem e132 : F 69730038 = 7880642 := b132 (524286,7880642) (by decide)

def r133 : List (ℕ × ℕ) := [(524286,7936534)]
theorem b133 : Good 69730038 r133 := certifyBlock 69730038 524286 12288 7880642 r133 (by decide) e132 (by decide +kernel)
theorem e133 : F 70254324 = 7936534 := b133 (524286,7936534) (by decide)

def r134 : List (ℕ × ℕ) := [(524286,7992299)]
theorem b134 : Good 70254324 r134 := certifyBlock 70254324 524286 12288 7936534 r134 (by decide) e133 (by decide +kernel)
theorem e134 : F 70778610 = 7992299 := b134 (524286,7992299) (by decide)

def r135 : List (ℕ × ℕ) := [(524286,8048308)]
theorem b135 : Good 70778610 r135 := certifyBlock 70778610 524286 12288 7992299 r135 (by decide) e134 (by decide +kernel)
theorem e135 : F 71302896 = 8048308 := b135 (524286,8048308) (by decide)

def r136 : List (ℕ × ℕ) := [(524286,8104287)]
theorem b136 : Good 71302896 r136 := certifyBlock 71302896 524286 12288 8048308 r136 (by decide) e135 (by decide +kernel)
theorem e136 : F 71827182 = 8104287 := b136 (524286,8104287) (by decide)

def r137 : List (ℕ × ℕ) := [(524286,8160198)]
theorem b137 : Good 71827182 r137 := certifyBlock 71827182 524286 12288 8104287 r137 (by decide) e136 (by decide +kernel)
theorem e137 : F 72351468 = 8160198 := b137 (524286,8160198) (by decide)

def r138 : List (ℕ × ℕ) := [(46560,8165104),(524286,8215860)]
theorem b138 : Good 72351468 r138 := certifyBlock 72351468 524286 12288 8160198 r138 (by decide) e137 (by decide +kernel)
theorem e138 : F 72875754 = 8215860 := b138 (524286,8215860) (by decide)

def r139 : List (ℕ × ℕ) := [(524286,8271700)]
theorem b139 : Good 72875754 r139 := certifyBlock 72875754 524286 12288 8215860 r139 (by decide) e138 (by decide +kernel)
theorem e139 : F 73400040 = 8271700 := b139 (524286,8271700) (by decide)

def r140 : List (ℕ × ℕ) := [(217021,8294860),(524286,8327438)]
theorem b140 : Good 73400040 r140 := certifyBlock 73400040 524286 12288 8271700 r140 (by decide) e139 (by decide +kernel)
theorem e140 : F 73924326 = 8327438 := b140 (524286,8327438) (by decide)

def r141 : List (ℕ × ℕ) := [(524286,8383211)]
theorem b141 : Good 73924326 r141 := certifyBlock 73924326 524286 12288 8327438 r141 (by decide) e140 (by decide +kernel)
theorem e141 : F 74448612 = 8383211 := b141 (524286,8383211) (by decide)

def r142 : List (ℕ × ℕ) := [(524286,8438857)]
theorem b142 : Good 74448612 r142 := certifyBlock 74448612 524286 12288 8383211 r142 (by decide) e141 (by decide +kernel)
theorem e142 : F 74972898 = 8438857 := b142 (524286,8438857) (by decide)

def r143 : List (ℕ × ℕ) := [(2577,8439145),(524286,8494397)]
theorem b143 : Good 74972898 r143 := certifyBlock 74972898 524286 12288 8438857 r143 (by decide) e142 (by decide +kernel)
theorem e143 : F 75497184 = 8494397 := b143 (524286,8494397) (by decide)

def r144 : List (ℕ × ℕ) := [(524286,8550012)]
theorem b144 : Good 75497184 r144 := certifyBlock 75497184 524286 16384 8494397 r144 (by decide) e143 (by decide +kernel)
theorem e144 : F 76021470 = 8550012 := b144 (524286,8550012) (by decide)

def r145 : List (ℕ × ℕ) := [(524286,8605646)]
theorem b145 : Good 76021470 r145 := certifyBlock 76021470 524286 16384 8550012 r145 (by decide) e144 (by decide +kernel)
theorem e145 : F 76545756 = 8605646 := b145 (524286,8605646) (by decide)

def r146 : List (ℕ × ℕ) := [(524286,8661253)]
theorem b146 : Good 76545756 r146 := certifyBlock 76545756 524286 16384 8605646 r146 (by decide) e145 (by decide +kernel)
theorem e146 : F 77070042 = 8661253 := b146 (524286,8661253) (by decide)

def r147 : List (ℕ × ℕ) := [(371802,8700695),(524286,8716891)]
theorem b147 : Good 77070042 r147 := certifyBlock 77070042 524286 16384 8661253 r147 (by decide) e146 (by decide +kernel)
theorem e147 : F 77594328 = 8716891 := b147 (524286,8716891) (by decide)

def r148 : List (ℕ × ℕ) := [(524286,8772516)]
theorem b148 : Good 77594328 r148 := certifyBlock 77594328 524286 16384 8716891 r148 (by decide) e147 (by decide +kernel)
theorem e148 : F 78118614 = 8772516 := b148 (524286,8772516) (by decide)

def r149 : List (ℕ × ℕ) := [(524286,8828116)]
theorem b149 : Good 78118614 r149 := certifyBlock 78118614 524286 16384 8772516 r149 (by decide) e148 (by decide +kernel)
theorem e149 : F 78642900 = 8828116 := b149 (524286,8828116) (by decide)

def r150 : List (ℕ × ℕ) := [(524286,8883626)]
theorem b150 : Good 78642900 r150 := certifyBlock 78642900 524286 16384 8828116 r150 (by decide) e149 (by decide +kernel)
theorem e150 : F 79167186 = 8883626 := b150 (524286,8883626) (by decide)

def r151 : List (ℕ × ℕ) := [(524286,8939071)]
theorem b151 : Good 79167186 r151 := certifyBlock 79167186 524286 16384 8883626 r151 (by decide) e150 (by decide +kernel)
theorem e151 : F 79691472 = 8939071 := b151 (524286,8939071) (by decide)

def r152 : List (ℕ × ℕ) := [(104322,8950090),(524286,8994588)]
theorem b152 : Good 79691472 r152 := certifyBlock 79691472 524286 16384 8939071 r152 (by decide) e151 (by decide +kernel)
theorem e152 : F 80215758 = 8994588 := b152 (524286,8994588) (by decide)

def r153 : List (ℕ × ℕ) := [(524286,9050065)]
theorem b153 : Good 80215758 r153 := certifyBlock 80215758 524286 16384 8994588 r153 (by decide) e152 (by decide +kernel)
theorem e153 : F 80740044 = 9050065 := b153 (524286,9050065) (by decide)

def r154 : List (ℕ × ℕ) := [(213097,9072581),(524286,9105494)]
theorem b154 : Good 80740044 r154 := certifyBlock 80740044 524286 16384 9050065 r154 (by decide) e153 (by decide +kernel)
theorem e154 : F 81264330 = 9105494 := b154 (524286,9105494) (by decide)

def r155 : List (ℕ × ℕ) := [(524286,9161089)]
theorem b155 : Good 81264330 r155 := certifyBlock 81264330 524286 16384 9105494 r155 (by decide) e154 (by decide +kernel)
theorem e155 : F 81788616 = 9161089 := b155 (524286,9161089) (by decide)

def r156 : List (ℕ × ℕ) := [(251733,9187710),(524286,9216537)]
theorem b156 : Good 81788616 r156 := certifyBlock 81788616 524286 16384 9161089 r156 (by decide) e155 (by decide +kernel)
theorem e156 : F 82312902 = 9216537 := b156 (524286,9216537) (by decide)

def r157 : List (ℕ × ℕ) := [(524286,9271724)]
theorem b157 : Good 82312902 r157 := certifyBlock 82312902 524286 16384 9216537 r157 (by decide) e156 (by decide +kernel)
theorem e157 : F 82837188 = 9271724 := b157 (524286,9271724) (by decide)

def r158 : List (ℕ × ℕ) := [(524286,9327234)]
theorem b158 : Good 82837188 r158 := certifyBlock 82837188 524286 16384 9271724 r158 (by decide) e157 (by decide +kernel)
theorem e158 : F 83361474 = 9327234 := b158 (524286,9327234) (by decide)

def r159 : List (ℕ × ℕ) := [(524286,9382664)]
theorem b159 : Good 83361474 r159 := certifyBlock 83361474 524286 16384 9327234 r159 (by decide) e158 (by decide +kernel)
theorem e159 : F 83885760 = 9382664 := b159 (524286,9382664) (by decide)

def r160 : List (ℕ × ℕ) := [(293169,9413625),(524286,9438001)]
theorem b160 : Good 83885760 r160 := certifyBlock 83885760 524286 16384 9382664 r160 (by decide) e159 (by decide +kernel)
theorem e160 : F 84410046 = 9438001 := b160 (524286,9438001) (by decide)

def r161 : List (ℕ × ℕ) := [(524286,9493486)]
theorem b161 : Good 84410046 r161 := certifyBlock 84410046 524286 16384 9438001 r161 (by decide) e160 (by decide +kernel)
theorem e161 : F 84934332 = 9493486 := b161 (524286,9493486) (by decide)

def r162 : List (ℕ × ℕ) := [(524286,9548763)]
theorem b162 : Good 84934332 r162 := certifyBlock 84934332 524286 16384 9493486 r162 (by decide) e161 (by decide +kernel)
theorem e162 : F 85458618 = 9548763 := b162 (524286,9548763) (by decide)

def r163 : List (ℕ × ℕ) := [(524286,9604212)]
theorem b163 : Good 85458618 r163 := certifyBlock 85458618 524286 16384 9548763 r163 (by decide) e162 (by decide +kernel)
theorem e163 : F 85982904 = 9604212 := b163 (524286,9604212) (by decide)

def r164 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461)]
theorem b164 : Good 85982904 r164 := certifyBlock 85982904 524286 16384 9604212 r164 (by decide) e163 (by decide +kernel)
theorem e164 : F 86507190 = 9659461 := b164 (524286,9659461) (by decide)

def r165 : List (ℕ × ℕ) := [(524286,9714833)]
theorem b165 : Good 86507190 r165 := certifyBlock 86507190 524286 16384 9659461 r165 (by decide) e164 (by decide +kernel)
theorem e165 : F 87031476 = 9714833 := b165 (524286,9714833) (by decide)

def r166 : List (ℕ × ℕ) := [(524286,9769949)]
theorem b166 : Good 87031476 r166 := certifyBlock 87031476 524286 16384 9714833 r166 (by decide) e165 (by decide +kernel)
theorem e166 : F 87555762 = 9769949 := b166 (524286,9769949) (by decide)

def r167 : List (ℕ × ℕ) := [(524286,9825296)]
theorem b167 : Good 87555762 r167 := certifyBlock 87555762 524286 16384 9769949 r167 (by decide) e166 (by decide +kernel)
theorem e167 : F 88080048 = 9825296 := b167 (524286,9825296) (by decide)

def r168 : List (ℕ × ℕ) := [(64902,9832119),(261443,9852785),(524286,9880625)]
theorem b168 : Good 88080048 r168 := certifyBlock 88080048 524286 16384 9825296 r168 (by decide) e167 (by decide +kernel)
theorem e168 : F 88604334 = 9880625 := b168 (524286,9880625) (by decide)

def r169 : List (ℕ × ℕ) := [(524286,9935956)]
theorem b169 : Good 88604334 r169 := certifyBlock 88604334 524286 16384 9880625 r169 (by decide) e168 (by decide +kernel)
theorem e169 : F 89128620 = 9935956 := b169 (524286,9935956) (by decide)

def r170 : List (ℕ × ℕ) := [(524286,9991005)]
theorem b170 : Good 89128620 r170 := certifyBlock 89128620 524286 16384 9935956 r170 (by decide) e169 (by decide +kernel)
theorem e170 : F 89652906 = 9991005 := b170 (524286,9991005) (by decide)

def r171 : List (ℕ × ℕ) := [(325704,10025401),(524286,10046297)]
theorem b171 : Good 89652906 r171 := certifyBlock 89652906 524286 16384 9991005 r171 (by decide) e170 (by decide +kernel)
theorem e171 : F 90177192 = 10046297 := b171 (524286,10046297) (by decide)

def r172 : List (ℕ × ℕ) := [(524286,10101240)]
theorem b172 : Good 90177192 r172 := certifyBlock 90177192 524286 16384 10046297 r172 (by decide) e171 (by decide +kernel)
theorem e172 : F 90701478 = 10101240 := b172 (524286,10101240) (by decide)

def r173 : List (ℕ × ℕ) := [(524286,10156206)]
theorem b173 : Good 90701478 r173 := certifyBlock 90701478 524286 16384 10101240 r173 (by decide) e172 (by decide +kernel)
theorem e173 : F 91225764 = 10156206 := b173 (524286,10156206) (by decide)

def r174 : List (ℕ × ℕ) := [(492384,10207845),(524286,10211199)]
theorem b174 : Good 91225764 r174 := certifyBlock 91225764 524286 16384 10156206 r174 (by decide) e173 (by decide +kernel)
theorem e174 : F 91750050 = 10211199 := b174 (524286,10211199) (by decide)

def r175 : List (ℕ × ℕ) := [(524286,10266474)]
theorem b175 : Good 91750050 r175 := certifyBlock 91750050 524286 16384 10211199 r175 (by decide) e174 (by decide +kernel)
theorem e175 : F 92274336 = 10266474 := b175 (524286,10266474) (by decide)

def r176 : List (ℕ × ℕ) := [(524286,10321691)]
theorem b176 : Good 92274336 r176 := certifyBlock 92274336 524286 16384 10266474 r176 (by decide) e175 (by decide +kernel)
theorem e176 : F 92798622 = 10321691 := b176 (524286,10321691) (by decide)

def r177 : List (ℕ × ℕ) := [(524286,10376752)]
theorem b177 : Good 92798622 r177 := certifyBlock 92798622 524286 16384 10321691 r177 (by decide) e176 (by decide +kernel)
theorem e177 : F 93322908 = 10376752 := b177 (524286,10376752) (by decide)

def r178 : List (ℕ × ℕ) := [(37236,10380687),(524286,10431776)]
theorem b178 : Good 93322908 r178 := certifyBlock 93322908 524286 16384 10376752 r178 (by decide) e177 (by decide +kernel)
theorem e178 : F 93847194 = 10431776 := b178 (524286,10431776) (by decide)

def r179 : List (ℕ × ℕ) := [(524286,10486745)]
theorem b179 : Good 93847194 r179 := certifyBlock 93847194 524286 16384 10431776 r179 (by decide) e178 (by decide +kernel)
theorem e179 : F 94371480 = 10486745 := b179 (524286,10486745) (by decide)

def r180 : List (ℕ × ℕ) := [(524286,10541774)]
theorem b180 : Good 94371480 r180 := certifyBlock 94371480 524286 16384 10486745 r180 (by decide) e179 (by decide +kernel)
theorem e180 : F 94895766 = 10541774 := b180 (524286,10541774) (by decide)

def r181 : List (ℕ × ℕ) := [(19956,10543867),(524286,10596785)]
theorem b181 : Good 94895766 r181 := certifyBlock 94895766 524286 16384 10541774 r181 (by decide) e180 (by decide +kernel)
theorem e181 : F 95420052 = 10596785 := b181 (524286,10596785) (by decide)

def r182 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494)]
theorem b182 : Good 95420052 r182 := certifyBlock 95420052 524286 16384 10596785 r182 (by decide) e181 (by decide +kernel)
theorem e182 : F 95944338 = 10651494 := b182 (524286,10651494) (by decide)

def r183 : List (ℕ × ℕ) := [(440004,10697708),(524286,10706542)]
theorem b183 : Good 95944338 r183 := certifyBlock 95944338 524286 16384 10651494 r183 (by decide) e182 (by decide +kernel)
theorem e183 : F 96468624 = 10706542 := b183 (524286,10706542) (by decide)

def r184 : List (ℕ × ℕ) := [(524286,10761605)]
theorem b184 : Good 96468624 r184 := certifyBlock 96468624 524286 16384 10706542 r184 (by decide) e183 (by decide +kernel)
theorem e184 : F 96992910 = 10761605 := b184 (524286,10761605) (by decide)

def r185 : List (ℕ × ℕ) := [(524286,10816683)]
theorem b185 : Good 96992910 r185 := certifyBlock 96992910 524286 16384 10761605 r185 (by decide) e184 (by decide +kernel)
theorem e185 : F 97517196 = 10816683 := b185 (524286,10816683) (by decide)

def r186 : List (ℕ × ℕ) := [(251715,10842942),(524286,10871545)]
theorem b186 : Good 97517196 r186 := certifyBlock 97517196 524286 16384 10816683 r186 (by decide) e185 (by decide +kernel)
theorem e186 : F 98041482 = 10871545 := b186 (524286,10871545) (by decide)

def r187 : List (ℕ × ℕ) := [(524286,10926258)]
theorem b187 : Good 98041482 r187 := certifyBlock 98041482 524286 16384 10871545 r187 (by decide) e186 (by decide +kernel)
theorem e187 : F 98565768 = 10926258 := b187 (524286,10926258) (by decide)

def r188 : List (ℕ × ℕ) := [(510249,10979465),(524286,10980895)]
theorem b188 : Good 98565768 r188 := certifyBlock 98565768 524286 16384 10926258 r188 (by decide) e187 (by decide +kernel)
theorem e188 : F 99090054 = 10980895 := b188 (524286,10980895) (by decide)

def r189 : List (ℕ × ℕ) := [(524286,11035806)]
theorem b189 : Good 99090054 r189 := certifyBlock 99090054 524286 16384 10980895 r189 (by decide) e188 (by decide +kernel)
theorem e189 : F 99614340 = 11035806 := b189 (524286,11035806) (by decide)

def r190 : List (ℕ × ℕ) := [(524286,11090891)]
theorem b190 : Good 99614340 r190 := certifyBlock 99614340 524286 16384 11035806 r190 (by decide) e189 (by decide +kernel)
theorem e190 : F 100138626 = 11090891 := b190 (524286,11090891) (by decide)

def r191 : List (ℕ × ℕ) := [(166098,11108192),(524286,11145640)]
theorem b191 : Good 100138626 r191 := certifyBlock 100138626 524286 16384 11090891 r191 (by decide) e190 (by decide +kernel)
theorem e191 : F 100662912 = 11145640 := b191 (524286,11145640) (by decide)

def r192 : List (ℕ × ℕ) := [(524286,11200488)]
theorem b192 : Good 100662912 r192 := certifyBlock 100662912 524286 16384 11145640 r192 (by decide) e191 (by decide +kernel)
theorem e192 : F 101187198 = 11200488 := b192 (524286,11200488) (by decide)

def r193 : List (ℕ × ℕ) := [(276069,11229265),(524286,11255319)]
theorem b193 : Good 101187198 r193 := certifyBlock 101187198 524286 16384 11200488 r193 (by decide) e192 (by decide +kernel)
theorem e193 : F 101711484 = 11255319 := b193 (524286,11255319) (by decide)

def r194 : List (ℕ × ℕ) := [(524286,11310080)]
theorem b194 : Good 101711484 r194 := certifyBlock 101711484 524286 16384 11255319 r194 (by decide) e193 (by decide +kernel)
theorem e194 : F 102235770 = 11310080 := b194 (524286,11310080) (by decide)

def r195 : List (ℕ × ℕ) := [(317154,11343268),(524286,11364911)]
theorem b195 : Good 102235770 r195 := certifyBlock 102235770 524286 16384 11310080 r195 (by decide) e194 (by decide +kernel)
theorem e195 : F 102760056 = 11364911 := b195 (524286,11364911) (by decide)

def r196 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643)]
theorem b196 : Good 102760056 r196 := certifyBlock 102760056 524286 16384 11364911 r196 (by decide) e195 (by decide +kernel)
theorem e196 : F 103284342 = 11419643 := b196 (524286,11419643) (by decide)

def r197 : List (ℕ × ℕ) := [(294609,11450429),(524286,11474493)]
theorem b197 : Good 103284342 r197 := certifyBlock 103284342 524286 16384 11419643 r197 (by decide) e196 (by decide +kernel)
theorem e197 : F 103808628 = 11474493 := b197 (524286,11474493) (by decide)

def r198 : List (ℕ × ℕ) := [(524286,11529141)]
theorem b198 : Good 103808628 r198 := certifyBlock 103808628 524286 16384 11474493 r198 (by decide) e197 (by decide +kernel)
theorem e198 : F 104332914 = 11529141 := b198 (524286,11529141) (by decide)

def r199 : List (ℕ × ℕ) := [(210486,11551059),(524286,11584003)]
theorem b199 : Good 104332914 r199 := certifyBlock 104332914 524286 16384 11529141 r199 (by decide) e198 (by decide +kernel)
theorem e199 : F 104857200 = 11584003 := b199 (524286,11584003) (by decide)

def r200 : List (ℕ × ℕ) := [(524286,11638597)]
theorem b200 : Good 104857200 r200 := certifyBlock 104857200 524286 16384 11584003 r200 (by decide) e199 (by decide +kernel)
theorem e200 : F 105381486 = 11638597 := b200 (524286,11638597) (by decide)

def r201 : List (ℕ × ℕ) := [(67584,11645656),(524286,11693363)]
theorem b201 : Good 105381486 r201 := certifyBlock 105381486 524286 16384 11638597 r201 (by decide) e200 (by decide +kernel)
theorem e201 : F 105905772 = 11693363 := b201 (524286,11693363) (by decide)

def r202 : List (ℕ × ℕ) := [(394671,11734473),(524286,11747921)]
theorem b202 : Good 105905772 r202 := certifyBlock 105905772 524286 16384 11693363 r202 (by decide) e201 (by decide +kernel)
theorem e202 : F 106430058 = 11747921 := b202 (524286,11747921) (by decide)

def r203 : List (ℕ × ℕ) := [(524286,11802524)]
theorem b203 : Good 106430058 r203 := certifyBlock 106430058 524286 16384 11747921 r203 (by decide) e202 (by decide +kernel)
theorem e203 : F 106954344 = 11802524 := b203 (524286,11802524) (by decide)

def r204 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351)]
theorem b204 : Good 106954344 r204 := certifyBlock 106954344 524286 16384 11802524 r204 (by decide) e203 (by decide +kernel)
theorem e204 : F 107478630 = 11857351 := b204 (524286,11857351) (by decide)

def r205 : List (ℕ × ℕ) := [(370389,11895976),(524286,11912001)]
theorem b205 : Good 107478630 r205 := certifyBlock 107478630 524286 16384 11857351 r205 (by decide) e204 (by decide +kernel)
theorem e205 : F 108002916 = 11912001 := b205 (524286,11912001) (by decide)

def r206 : List (ℕ × ℕ) := [(524286,11966522)]
theorem b206 : Good 108002916 r206 := certifyBlock 108002916 524286 16384 11912001 r206 (by decide) e205 (by decide +kernel)
theorem e206 : F 108527202 = 11966522 := b206 (524286,11966522) (by decide)

def r207 : List (ℕ × ℕ) := [(26121,11969229),(524286,12021153)]
theorem b207 : Good 108527202 r207 := certifyBlock 108527202 524286 16384 11966522 r207 (by decide) e206 (by decide +kernel)
theorem e207 : F 109051488 = 12021153 := b207 (524286,12021153) (by decide)

def r208 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739)]
theorem b208 : Good 109051488 r208 := certifyBlock 109051488 524286 16384 12021153 r208 (by decide) e207 (by decide +kernel)
theorem e208 : F 109575774 = 12075739 := b208 (524286,12075739) (by decide)

def r209 : List (ℕ × ℕ) := [(254973,12102240),(524286,12130252)]
theorem b209 : Good 109575774 r209 := certifyBlock 109575774 524286 16384 12075739 r209 (by decide) e208 (by decide +kernel)
theorem e209 : F 110100060 = 12130252 := b209 (524286,12130252) (by decide)

def r210 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778)]
theorem b210 : Good 110100060 r210 := certifyBlock 110100060 524286 16384 12130252 r210 (by decide) e209 (by decide +kernel)
theorem e210 : F 110624346 = 12184778 := b210 (524286,12184778) (by decide)

def r211 : List (ℕ × ℕ) := [(326262,12218713),(524286,12239455)]
theorem b211 : Good 110624346 r211 := certifyBlock 110624346 524286 16384 12184778 r211 (by decide) e210 (by decide +kernel)
theorem e211 : F 111148632 = 12239455 := b211 (524286,12239455) (by decide)

def r212 : List (ℕ × ℕ) := [(309324,12271577),(524286,12294098)]
theorem b212 : Good 111148632 r212 := certifyBlock 111148632 524286 16384 12239455 r212 (by decide) e211 (by decide +kernel)
theorem e212 : F 111672918 = 12294098 := b212 (524286,12294098) (by decide)

def r213 : List (ℕ × ℕ) := [(260814,12321251),(524286,12348746)]
theorem b213 : Good 111672918 r213 := certifyBlock 111672918 524286 16384 12294098 r213 (by decide) e212 (by decide +kernel)
theorem e213 : F 112197204 = 12348746 := b213 (524286,12348746) (by decide)

def r214 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090)]
theorem b214 : Good 112197204 r214 := certifyBlock 112197204 524286 16384 12348746 r214 (by decide) e213 (by decide +kernel)
theorem e214 : F 112721490 = 12403090 := b214 (524286,12403090) (by decide)

def r215 : List (ℕ × ℕ) := [(77826,12411160),(468489,12451815),(524286,12457634)]
theorem b215 : Good 112721490 r215 := certifyBlock 112721490 524286 16384 12403090 r215 (by decide) e214 (by decide +kernel)
theorem e215 : F 113245776 = 12457634 := b215 (524286,12457634) (by decide)

def r216 : List (ℕ × ℕ) := [(310098,12489902),(524286,12512144)]
theorem b216 : Good 113245776 r216 := certifyBlock 113245776 524286 16384 12457634 r216 (by decide) e215 (by decide +kernel)
theorem e216 : F 113770062 = 12512144 := b216 (524286,12512144) (by decide)

def r217 : List (ℕ × ℕ) := [(128595,12525394),(448023,12558576),(524286,12566488)]
theorem b217 : Good 113770062 r217 := certifyBlock 113770062 524286 16384 12512144 r217 (by decide) e216 (by decide +kernel)
theorem e217 : F 114294348 = 12566488 := b217 (524286,12566488) (by decide)

def r218 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901)]
theorem b218 : Good 114294348 r218 := certifyBlock 114294348 524286 16384 12566488 r218 (by decide) e217 (by decide +kernel)
theorem e218 : F 114818634 = 12620901 := b218 (524286,12620901) (by decide)

def r219 : List (ℕ × ℕ) := [(239268,12645916),(484149,12671346),(524286,12675567)]
theorem b219 : Good 114818634 r219 := certifyBlock 114818634 524286 16384 12620901 r219 (by decide) e218 (by decide +kernel)
theorem e219 : F 115342920 = 12675567 := b219 (524286,12675567) (by decide)

def r220 : List (ℕ × ℕ) := [(188733,12695173),(403176,12717528),(524286,12730070)]
theorem b220 : Good 115342920 r220 := certifyBlock 115342920 524286 16384 12675567 r220 (by decide) e219 (by decide +kernel)
theorem e220 : F 115867206 = 12730070 := b220 (524286,12730070) (by decide)

def r221 : List (ℕ × ℕ) := [(80085,12738372),(267681,12757818),(442695,12775908),(524286,12784420)]
theorem b221 : Good 115867206 r221 := certifyBlock 115867206 524286 16384 12730070 r221 (by decide) e220 (by decide +kernel)
theorem e221 : F 116391492 = 12784420 := b221 (524286,12784420) (by decide)

def r222 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636)]
theorem b222 : Good 116391492 r222 := certifyBlock 116391492 524286 16384 12784420 r222 (by decide) e221 (by decide +kernel)
theorem e222 : F 116915778 = 12838636 := b222 (524286,12838636) (by decide)

def r223 : List (ℕ × ℕ) := [(106311,12849594),(220107,12861441),(326730,12872459),(425892,12882748),(518493,12892531),(524286,12893111)]
theorem b223 : Good 116915778 r223 := certifyBlock 116915778 524286 16384 12838636 r223 (by decide) e222 (by decide +kernel)
theorem e223 : F 117440064 = 12893111 := b223 (524286,12893111) (by decide)

def r224 : List (ℕ × ℕ) := [(82254,12901647),(164298,12910144),(240771,12918171),(313014,12925629),(351873,12929712),(380136,12932640),(443235,12939105),(501420,12945127),(524286,12947500)]
theorem b224 : Good 117440064 r224 := certifyBlock 117440064 524286 16384 12893111 r224 (by decide) e223 (by decide +kernel)
theorem e224 : F 117964350 = 12947500 := b224 (524286,12947500) (by decide)

def r225 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029)]
theorem b225 : Good 117964350 r225 := certifyBlock 117964350 524286 16384 12947500 r225 (by decide) e224 (by decide +kernel)
theorem e225 : F 118488636 = 13002029 := b225 (524286,13002029) (by decide)

def r226 : List (ℕ × ℕ) := [(1929,13002228),(20955,13004187),(38586,13006038),(55245,13007743),(70590,13009324),(84819,13010826),(98337,13012229),(110964,13013550),(122853,13014794),(134049,13015973),(144660,13017052),(154371,13018055),(163398,13018986),(171777,13019852),(179571,13020660),(186843,13021426),(193737,13022157),(200316,13022798),(206085,13023405),(211548,13023981),(216732,13024540),(221763,13025054),(226389,13025530),(230673,13025983),(234750,13026387),(238386,13026755),(241698,13027102),(244821,13027418),(247665,13027717),(250356,13027996),(252867,13028239),(255054,13028475),(257178,13028711),(259302,13028928),(261255,13029120),(262983,13029301),(264612,13029470),(266133,13029635),(267618,13029785),(268968,13029936),(270327,13030083),(271650,13030227),(272946,13030361),(274152,13030480),(275223,13030590),(276213,13030694),(277149,13030799),(278094,13030897),(278976,13030995),(279858,13031086),(280677,13031172),(281451,13031263),(282270,13031351),(283062,13031437),(283836,13031518),(284565,13031585),(285168,13031655),(285798,13031721),(286392,13031783),(286950,13031844),(287499,13031900),(288003,13031958),(288525,13032012),(289011,13032058),(289425,13032100),(289803,13032127),(290046,13032152),(290271,13032182),(290541,13032204),(290739,13032220),(290883,13032234),(291009,13032248),(291135,13032260),(291243,13032270),(291333,13032276),(291387,13032280),(291423,13032283),(291450,13032288),(291495,13032291),(291522,13032294),(291549,13032298),(291585,13032301),(291612,13032303),(291630,13032305),(291648,13032307),(291666,13032310),(291693,13032314),(291729,13032316),(291747,13032318),(291765,13032321),(291792,13032324),(291819,13032330),(291873,13032333),(291900,13032337),(291936,13032342),(291981,13032351),(292062,13032361),(292152,13032372),(292251,13032383),(292350,13032390),(292413,13032397),(292476,13032405),(292548,13032415),(292638,13032426),(292737,13032439),(292854,13032453),(292980,13032464),(293079,13032482),(293241,13032504),(293439,13032521),(293592,13032536),(293727,13032554),(293889,13032572),(294051,13032588),(294195,13032609),(294384,13032633),(294600,13032664),(294879,13032690),(295113,13032714),(295329,13032731),(295482,13032746),(295617,13032758),(295725,13032774),(295869,13032784),(295959,13032799),(296094,13032818),(296265,13032833),(296400,13032847),(296526,13032867),(296706,13032884),(296859,13032897),(296976,13032908),(297075,13032915),(297138,13032917),(524286,13056574)]
theorem b226 : Good 118488636 r226 := certifyBlock 118488636 524286 16384 13002029 r226 (by decide) e225 (by decide +kernel)
theorem e226 : F 119012922 = 13056574 := b226 (524286,13056574) (by decide)

def r227 : List (ℕ × ℕ) := [(524286,13110911)]
theorem b227 : Good 119012922 r227 := certifyBlock 119012922 524286 16384 13056574 r227 (by decide) e226 (by decide +kernel)
theorem e227 : F 119537208 = 13110911 := b227 (524286,13110911) (by decide)

def r228 : List (ℕ × ℕ) := [(524286,13165268)]
theorem b228 : Good 119537208 r228 := certifyBlock 119537208 524286 16384 13110911 r228 (by decide) e227 (by decide +kernel)
theorem e228 : F 120061494 = 13165268 := b228 (524286,13165268) (by decide)

def r229 : List (ℕ × ℕ) := [(524286,13219757)]
theorem b229 : Good 120061494 r229 := certifyBlock 120061494 524286 16384 13165268 r229 (by decide) e228 (by decide +kernel)
theorem e229 : F 120585780 = 13219757 := b229 (524286,13219757) (by decide)

def r230 : List (ℕ × ℕ) := [(524286,13273977)]
theorem b230 : Good 120585780 r230 := certifyBlock 120585780 524286 16384 13219757 r230 (by decide) e229 (by decide +kernel)
theorem e230 : F 121110066 = 13273977 := b230 (524286,13273977) (by decide)

def r231 : List (ℕ × ℕ) := [(524286,13328169)]
theorem b231 : Good 121110066 r231 := certifyBlock 121110066 524286 16384 13273977 r231 (by decide) e230 (by decide +kernel)
theorem e231 : F 121634352 = 13328169 := b231 (524286,13328169) (by decide)

def r232 : List (ℕ × ℕ) := [(524286,13382332)]
theorem b232 : Good 121634352 r232 := certifyBlock 121634352 524286 16384 13328169 r232 (by decide) e231 (by decide +kernel)
theorem e232 : F 122158638 = 13382332 := b232 (524286,13382332) (by decide)

def r233 : List (ℕ × ℕ) := [(524286,13436926)]
theorem b233 : Good 122158638 r233 := certifyBlock 122158638 524286 16384 13382332 r233 (by decide) e232 (by decide +kernel)
theorem e233 : F 122682924 = 13436926 := b233 (524286,13436926) (by decide)

def r234 : List (ℕ × ℕ) := [(524286,13491041)]
theorem b234 : Good 122682924 r234 := certifyBlock 122682924 524286 16384 13436926 r234 (by decide) e233 (by decide +kernel)
theorem e234 : F 123207210 = 13491041 := b234 (524286,13491041) (by decide)

def r235 : List (ℕ × ℕ) := [(524286,13545325)]
theorem b235 : Good 123207210 r235 := certifyBlock 123207210 524286 16384 13491041 r235 (by decide) e234 (by decide +kernel)
theorem e235 : F 123731496 = 13545325 := b235 (524286,13545325) (by decide)

def r236 : List (ℕ × ℕ) := [(524286,13599610)]
theorem b236 : Good 123731496 r236 := certifyBlock 123731496 524286 16384 13545325 r236 (by decide) e235 (by decide +kernel)
theorem e236 : F 124255782 = 13599610 := b236 (524286,13599610) (by decide)

def r237 : List (ℕ × ℕ) := [(524286,13653892)]
theorem b237 : Good 124255782 r237 := certifyBlock 124255782 524286 16384 13599610 r237 (by decide) e236 (by decide +kernel)
theorem e237 : F 124780068 = 13653892 := b237 (524286,13653892) (by decide)

def r238 : List (ℕ × ℕ) := [(204167,13675015),(524286,13708107)]
theorem b238 : Good 124780068 r238 := certifyBlock 124780068 524286 16384 13653892 r238 (by decide) e237 (by decide +kernel)
theorem e238 : F 125304354 = 13708107 := b238 (524286,13708107) (by decide)

def r239 : List (ℕ × ℕ) := [(524286,13762424)]
theorem b239 : Good 125304354 r239 := certifyBlock 125304354 524286 16384 13708107 r239 (by decide) e238 (by decide +kernel)
theorem e239 : F 125828640 = 13762424 := b239 (524286,13762424) (by decide)

def r240 : List (ℕ × ℕ) := [(524286,13816474)]
theorem b240 : Good 125828640 r240 := certifyBlock 125828640 524286 16384 13762424 r240 (by decide) e239 (by decide +kernel)
theorem e240 : F 126352926 = 13816474 := b240 (524286,13816474) (by decide)

def r241 : List (ℕ × ℕ) := [(524286,13870616)]
theorem b241 : Good 126352926 r241 := certifyBlock 126352926 524286 16384 13816474 r241 (by decide) e240 (by decide +kernel)
theorem e241 : F 126877212 = 13870616 := b241 (524286,13870616) (by decide)

def r242 : List (ℕ × ℕ) := [(524286,13924905)]
theorem b242 : Good 126877212 r242 := certifyBlock 126877212 524286 16384 13870616 r242 (by decide) e241 (by decide +kernel)
theorem e242 : F 127401498 = 13924905 := b242 (524286,13924905) (by decide)

def r243 : List (ℕ × ℕ) := [(524286,13979156)]
theorem b243 : Good 127401498 r243 := certifyBlock 127401498 524286 16384 13924905 r243 (by decide) e242 (by decide +kernel)
theorem e243 : F 127925784 = 13979156 := b243 (524286,13979156) (by decide)

def r244 : List (ℕ × ℕ) := [(524286,14033070)]
theorem b244 : Good 127925784 r244 := certifyBlock 127925784 524286 16384 13979156 r244 (by decide) e243 (by decide +kernel)
theorem e244 : F 128450070 = 14033070 := b244 (524286,14033070) (by decide)

def r245 : List (ℕ × ℕ) := [(524286,14087354)]
theorem b245 : Good 128450070 r245 := certifyBlock 128450070 524286 16384 14033070 r245 (by decide) e244 (by decide +kernel)
theorem e245 : F 128974356 = 14087354 := b245 (524286,14087354) (by decide)

def r246 : List (ℕ × ℕ) := [(524286,14141461)]
theorem b246 : Good 128974356 r246 := certifyBlock 128974356 524286 16384 14087354 r246 (by decide) e245 (by decide +kernel)
theorem e246 : F 129498642 = 14141461 := b246 (524286,14141461) (by decide)

def r247 : List (ℕ × ℕ) := [(524286,14195567)]
theorem b247 : Good 129498642 r247 := certifyBlock 129498642 524286 16384 14141461 r247 (by decide) e246 (by decide +kernel)
theorem e247 : F 130022928 = 14195567 := b247 (524286,14195567) (by decide)

def r248 : List (ℕ × ℕ) := [(524286,14249684)]
theorem b248 : Good 130022928 r248 := certifyBlock 130022928 524286 16384 14195567 r248 (by decide) e247 (by decide +kernel)
theorem e248 : F 130547214 = 14249684 := b248 (524286,14249684) (by decide)

def r249 : List (ℕ × ℕ) := [(524286,14303925)]
theorem b249 : Good 130547214 r249 := certifyBlock 130547214 524286 16384 14249684 r249 (by decide) e248 (by decide +kernel)
theorem e249 : F 131071500 = 14303925 := b249 (524286,14303925) (by decide)

def r250 : List (ℕ × ℕ) := [(524286,14358116)]
theorem b250 : Good 131071500 r250 := certifyBlock 131071500 524286 16384 14303925 r250 (by decide) e249 (by decide +kernel)
theorem e250 : F 131595786 = 14358116 := b250 (524286,14358116) (by decide)

def r251 : List (ℕ × ℕ) := [(468828,14406131),(524286,14411908)]
theorem b251 : Good 131595786 r251 := certifyBlock 131595786 524286 16384 14358116 r251 (by decide) e250 (by decide +kernel)
theorem e251 : F 132120072 = 14411908 := b251 (524286,14411908) (by decide)

def r252 : List (ℕ × ℕ) := [(524286,14465998)]
theorem b252 : Good 132120072 r252 := certifyBlock 132120072 524286 16384 14411908 r252 (by decide) e251 (by decide +kernel)
theorem e252 : F 132644358 = 14465998 := b252 (524286,14465998) (by decide)

def r253 : List (ℕ × ℕ) := [(524286,14520238)]
theorem b253 : Good 132644358 r253 := certifyBlock 132644358 524286 16384 14465998 r253 (by decide) e252 (by decide +kernel)
theorem e253 : F 133168644 = 14520238 := b253 (524286,14520238) (by decide)

def r254 : List (ℕ × ℕ) := [(524286,14574063)]
theorem b254 : Good 133168644 r254 := certifyBlock 133168644 524286 16384 14520238 r254 (by decide) e253 (by decide +kernel)
theorem e254 : F 133692930 = 14574063 := b254 (524286,14574063) (by decide)

def r255 : List (ℕ × ℕ) := [(524286,14628086)]
theorem b255 : Good 133692930 r255 := certifyBlock 133692930 524286 16384 14574063 r255 (by decide) e254 (by decide +kernel)
theorem e255 : F 134217216 = 14628086 := b255 (524286,14628086) (by decide)

def r256 : List (ℕ × ℕ) := [(524286,14682235)]
theorem b256 : Good 134217216 r256 := certifyBlock 134217216 524286 20480 14628086 r256 (by decide) e255 (by decide +kernel)
theorem e256 : F 134741502 = 14682235 := b256 (524286,14682235) (by decide)

def r257 : List (ℕ × ℕ) := [(524286,14736062)]
theorem b257 : Good 134741502 r257 := certifyBlock 134741502 524286 20480 14682235 r257 (by decide) e256 (by decide +kernel)
theorem e257 : F 135265788 = 14736062 := b257 (524286,14736062) (by decide)

def r258 : List (ℕ × ℕ) := [(524286,14789825)]
theorem b258 : Good 135265788 r258 := certifyBlock 135265788 524286 20480 14736062 r258 (by decide) e257 (by decide +kernel)
theorem e258 : F 135790074 = 14789825 := b258 (524286,14789825) (by decide)

def r259 : List (ℕ × ℕ) := [(524286,14844003)]
theorem b259 : Good 135790074 r259 := certifyBlock 135790074 524286 20480 14789825 r259 (by decide) e258 (by decide +kernel)
theorem e259 : F 136314360 = 14844003 := b259 (524286,14844003) (by decide)

def r260 : List (ℕ × ℕ) := [(524286,14897848)]
theorem b260 : Good 136314360 r260 := certifyBlock 136314360 524286 20480 14844003 r260 (by decide) e259 (by decide +kernel)
theorem e260 : F 136838646 = 14897848 := b260 (524286,14897848) (by decide)

def r261 : List (ℕ × ℕ) := [(524286,14952060)]
theorem b261 : Good 136838646 r261 := certifyBlock 136838646 524286 20480 14897848 r261 (by decide) e260 (by decide +kernel)
theorem e261 : F 137362932 = 14952060 := b261 (524286,14952060) (by decide)

def r262 : List (ℕ × ℕ) := [(524286,15006048)]
theorem b262 : Good 137362932 r262 := certifyBlock 137362932 524286 20480 14952060 r262 (by decide) e261 (by decide +kernel)
theorem e262 : F 137887218 = 15006048 := b262 (524286,15006048) (by decide)

def r263 : List (ℕ × ℕ) := [(524286,15059997)]
theorem b263 : Good 137887218 r263 := certifyBlock 137887218 524286 20480 15006048 r263 (by decide) e262 (by decide +kernel)
theorem e263 : F 138411504 = 15059997 := b263 (524286,15059997) (by decide)

def r264 : List (ℕ × ℕ) := [(524286,15114024)]
theorem b264 : Good 138411504 r264 := certifyBlock 138411504 524286 20480 15059997 r264 (by decide) e263 (by decide +kernel)
theorem e264 : F 138935790 = 15114024 := b264 (524286,15114024) (by decide)

def r265 : List (ℕ × ℕ) := [(74426,15121619),(524286,15167737)]
theorem b265 : Good 138935790 r265 := certifyBlock 138935790 524286 20480 15114024 r265 (by decide) e264 (by decide +kernel)
theorem e265 : F 139460076 = 15167737 := b265 (524286,15167737) (by decide)

def r266 : List (ℕ × ℕ) := [(524286,15221745)]
theorem b266 : Good 139460076 r266 := certifyBlock 139460076 524286 20480 15167737 r266 (by decide) e265 (by decide +kernel)
theorem e266 : F 139984362 = 15221745 := b266 (524286,15221745) (by decide)

def r267 : List (ℕ × ℕ) := [(524286,15275666)]
theorem b267 : Good 139984362 r267 := certifyBlock 139984362 524286 20480 15221745 r267 (by decide) e266 (by decide +kernel)
theorem e267 : F 140508648 = 15275666 := b267 (524286,15275666) (by decide)

def r268 : List (ℕ × ℕ) := [(524286,15329622)]
theorem b268 : Good 140508648 r268 := certifyBlock 140508648 524286 20480 15275666 r268 (by decide) e267 (by decide +kernel)
theorem e268 : F 141032934 = 15329622 := b268 (524286,15329622) (by decide)

def r269 : List (ℕ × ℕ) := [(524286,15383462)]
theorem b269 : Good 141032934 r269 := certifyBlock 141032934 524286 20480 15329622 r269 (by decide) e268 (by decide +kernel)
theorem e269 : F 141557220 = 15383462 := b269 (524286,15383462) (by decide)

def r270 : List (ℕ × ℕ) := [(524286,15437334)]
theorem b270 : Good 141557220 r270 := certifyBlock 141557220 524286 20480 15383462 r270 (by decide) e269 (by decide +kernel)
theorem e270 : F 142081506 = 15437334 := b270 (524286,15437334) (by decide)

def r271 : List (ℕ × ℕ) := [(524286,15490911)]
theorem b271 : Good 142081506 r271 := certifyBlock 142081506 524286 20480 15437334 r271 (by decide) e270 (by decide +kernel)
theorem e271 : F 142605792 = 15490911 := b271 (524286,15490911) (by decide)

def r272 : List (ℕ × ℕ) := [(524286,15544805)]
theorem b272 : Good 142605792 r272 := certifyBlock 142605792 524286 20480 15490911 r272 (by decide) e271 (by decide +kernel)
theorem e272 : F 143130078 = 15544805 := b272 (524286,15544805) (by decide)

def r273 : List (ℕ × ℕ) := [(524286,15598698)]
theorem b273 : Good 143130078 r273 := certifyBlock 143130078 524286 20480 15544805 r273 (by decide) e272 (by decide +kernel)
theorem e273 : F 143654364 = 15598698 := b273 (524286,15598698) (by decide)

def r274 : List (ℕ × ℕ) := [(524286,15652419)]
theorem b274 : Good 143654364 r274 := certifyBlock 143654364 524286 20480 15598698 r274 (by decide) e273 (by decide +kernel)
theorem e274 : F 144178650 = 15652419 := b274 (524286,15652419) (by decide)

def r275 : List (ℕ × ℕ) := [(524286,15706324)]
theorem b275 : Good 144178650 r275 := certifyBlock 144178650 524286 20480 15652419 r275 (by decide) e274 (by decide +kernel)
theorem e275 : F 144702936 = 15706324 := b275 (524286,15706324) (by decide)

def r276 : List (ℕ × ℕ) := [(524286,15760110)]
theorem b276 : Good 144702936 r276 := certifyBlock 144702936 524286 20480 15706324 r276 (by decide) e275 (by decide +kernel)
theorem e276 : F 145227222 = 15760110 := b276 (524286,15760110) (by decide)

def r277 : List (ℕ × ℕ) := [(524286,15813927)]
theorem b277 : Good 145227222 r277 := certifyBlock 145227222 524286 20480 15760110 r277 (by decide) e276 (by decide +kernel)
theorem e277 : F 145751508 = 15813927 := b277 (524286,15813927) (by decide)

def r278 : List (ℕ × ℕ) := [(55844,15819633),(524286,15867866)]
theorem b278 : Good 145751508 r278 := certifyBlock 145751508 524286 20480 15813927 r278 (by decide) e277 (by decide +kernel)
theorem e278 : F 146275794 = 15867866 := b278 (524286,15867866) (by decide)

def r279 : List (ℕ × ℕ) := [(524286,15921588)]
theorem b279 : Good 146275794 r279 := certifyBlock 146275794 524286 20480 15867866 r279 (by decide) e278 (by decide +kernel)
theorem e279 : F 146800080 = 15921588 := b279 (524286,15921588) (by decide)

def r280 : List (ℕ × ℕ) := [(524286,15975503)]
theorem b280 : Good 146800080 r280 := certifyBlock 146800080 524286 20480 15921588 r280 (by decide) e279 (by decide +kernel)
theorem e280 : F 147324366 = 15975503 := b280 (524286,15975503) (by decide)

def r281 : List (ℕ × ℕ) := [(524286,16029116)]
theorem b281 : Good 147324366 r281 := certifyBlock 147324366 524286 20480 15975503 r281 (by decide) e280 (by decide +kernel)
theorem e281 : F 147848652 = 16029116 := b281 (524286,16029116) (by decide)

def r282 : List (ℕ × ℕ) := [(524286,16082927)]
theorem b282 : Good 147848652 r282 := certifyBlock 147848652 524286 20480 16029116 r282 (by decide) e281 (by decide +kernel)
theorem e282 : F 148372938 = 16082927 := b282 (524286,16082927) (by decide)

def r283 : List (ℕ × ℕ) := [(524286,16136629)]
theorem b283 : Good 148372938 r283 := certifyBlock 148372938 524286 20480 16082927 r283 (by decide) e282 (by decide +kernel)
theorem e283 : F 148897224 = 16136629 := b283 (524286,16136629) (by decide)

def r284 : List (ℕ × ℕ) := [(524286,16190291)]
theorem b284 : Good 148897224 r284 := certifyBlock 148897224 524286 20480 16136629 r284 (by decide) e283 (by decide +kernel)
theorem e284 : F 149421510 = 16190291 := b284 (524286,16190291) (by decide)

def r285 : List (ℕ × ℕ) := [(524286,16244085)]
theorem b285 : Good 149421510 r285 := certifyBlock 149421510 524286 20480 16190291 r285 (by decide) e284 (by decide +kernel)
theorem e285 : F 149945796 = 16244085 := b285 (524286,16244085) (by decide)

def r286 : List (ℕ × ℕ) := [(524286,16297903)]
theorem b286 : Good 149945796 r286 := certifyBlock 149945796 524286 20480 16244085 r286 (by decide) e285 (by decide +kernel)
theorem e286 : F 150470082 = 16297903 := b286 (524286,16297903) (by decide)

def r287 : List (ℕ × ℕ) := [(524286,16351617)]
theorem b287 : Good 150470082 r287 := certifyBlock 150470082 524286 20480 16297903 r287 (by decide) e286 (by decide +kernel)
theorem e287 : F 150994368 = 16351617 := b287 (524286,16351617) (by decide)

def r288 : List (ℕ × ℕ) := [(524286,16405208)]
theorem b288 : Good 150994368 r288 := certifyBlock 150994368 524286 20480 16351617 r288 (by decide) e287 (by decide +kernel)
theorem e288 : F 151518654 = 16405208 := b288 (524286,16405208) (by decide)

def r289 : List (ℕ × ℕ) := [(524286,16458703)]
theorem b289 : Good 151518654 r289 := certifyBlock 151518654 524286 20480 16405208 r289 (by decide) e288 (by decide +kernel)
theorem e289 : F 152042940 = 16458703 := b289 (524286,16458703) (by decide)

def r290 : List (ℕ × ℕ) := [(395545,16499383),(524286,16512617)]
theorem b290 : Good 152042940 r290 := certifyBlock 152042940 524286 20480 16458703 r290 (by decide) e289 (by decide +kernel)
theorem e290 : F 152567226 = 16512617 := b290 (524286,16512617) (by decide)

def r291 : List (ℕ × ℕ) := [(524286,16566281)]
theorem b291 : Good 152567226 r291 := certifyBlock 152567226 524286 20480 16512617 r291 (by decide) e290 (by decide +kernel)
theorem e291 : F 153091512 = 16566281 := b291 (524286,16566281) (by decide)

def r292 : List (ℕ × ℕ) := [(524286,16619995)]
theorem b292 : Good 153091512 r292 := certifyBlock 153091512 524286 20480 16566281 r292 (by decide) e291 (by decide +kernel)
theorem e292 : F 153615798 = 16619995 := b292 (524286,16619995) (by decide)

def r293 : List (ℕ × ℕ) := [(524286,16673752)]
theorem b293 : Good 153615798 r293 := certifyBlock 153615798 524286 20480 16619995 r293 (by decide) e292 (by decide +kernel)
theorem e293 : F 154140084 = 16673752 := b293 (524286,16673752) (by decide)

def r294 : List (ℕ × ℕ) := [(524286,16727464)]
theorem b294 : Good 154140084 r294 := certifyBlock 154140084 524286 20480 16673752 r294 (by decide) e293 (by decide +kernel)
theorem e294 : F 154664370 = 16727464 := b294 (524286,16727464) (by decide)

def r295 : List (ℕ × ℕ) := [(524286,16781111)]
theorem b295 : Good 154664370 r295 := certifyBlock 154664370 524286 20480 16727464 r295 (by decide) e294 (by decide +kernel)
theorem e295 : F 155188656 = 16781111 := b295 (524286,16781111) (by decide)

def r296 : List (ℕ × ℕ) := [(524286,16834572)]
theorem b296 : Good 155188656 r296 := certifyBlock 155188656 524286 20480 16781111 r296 (by decide) e295 (by decide +kernel)
theorem e296 : F 155712942 = 16834572 := b296 (524286,16834572) (by decide)

def r297 : List (ℕ × ℕ) := [(524286,16888286)]
theorem b297 : Good 155712942 r297 := certifyBlock 155712942 524286 20480 16834572 r297 (by decide) e296 (by decide +kernel)
theorem e297 : F 156237228 = 16888286 := b297 (524286,16888286) (by decide)

def r298 : List (ℕ × ℕ) := [(524286,16941846)]
theorem b298 : Good 156237228 r298 := certifyBlock 156237228 524286 20480 16888286 r298 (by decide) e297 (by decide +kernel)
theorem e298 : F 156761514 = 16941846 := b298 (524286,16941846) (by decide)

def r299 : List (ℕ × ℕ) := [(524286,16995507)]
theorem b299 : Good 156761514 r299 := certifyBlock 156761514 524286 20480 16941846 r299 (by decide) e298 (by decide +kernel)
theorem e299 : F 157285800 = 16995507 := b299 (524286,16995507) (by decide)

def r300 : List (ℕ × ℕ) := [(524286,17049033)]
theorem b300 : Good 157285800 r300 := certifyBlock 157285800 524286 20480 16995507 r300 (by decide) e299 (by decide +kernel)
theorem e300 : F 157810086 = 17049033 := b300 (524286,17049033) (by decide)

def r301 : List (ℕ × ℕ) := [(524286,17102565)]
theorem b301 : Good 157810086 r301 := certifyBlock 157810086 524286 20480 17049033 r301 (by decide) e300 (by decide +kernel)
theorem e301 : F 158334372 = 17102565 := b301 (524286,17102565) (by decide)

def r302 : List (ℕ × ℕ) := [(524286,17156120)]
theorem b302 : Good 158334372 r302 := certifyBlock 158334372 524286 20480 17102565 r302 (by decide) e301 (by decide +kernel)
theorem e302 : F 158858658 = 17156120 := b302 (524286,17156120) (by decide)

def r303 : List (ℕ × ℕ) := [(37452,17159934),(524286,17209600)]
theorem b303 : Good 158858658 r303 := certifyBlock 158858658 524286 20480 17156120 r303 (by decide) e302 (by decide +kernel)
theorem e303 : F 159382944 = 17209600 := b303 (524286,17209600) (by decide)

def r304 : List (ℕ × ℕ) := [(524286,17263030)]
theorem b304 : Good 159382944 r304 := certifyBlock 159382944 524286 20480 17209600 r304 (by decide) e303 (by decide +kernel)
theorem e304 : F 159907230 = 17263030 := b304 (524286,17263030) (by decide)

def r305 : List (ℕ × ℕ) := [(524286,17316669)]
theorem b305 : Good 159907230 r305 := certifyBlock 159907230 524286 20480 17263030 r305 (by decide) e304 (by decide +kernel)
theorem e305 : F 160431516 = 17316669 := b305 (524286,17316669) (by decide)

def r306 : List (ℕ × ℕ) := [(524286,17370019)]
theorem b306 : Good 160431516 r306 := certifyBlock 160431516 524286 20480 17316669 r306 (by decide) e305 (by decide +kernel)
theorem e306 : F 160955802 = 17370019 := b306 (524286,17370019) (by decide)

def r307 : List (ℕ × ℕ) := [(524286,17423546)]
theorem b307 : Good 160955802 r307 := certifyBlock 160955802 524286 20480 17370019 r307 (by decide) e306 (by decide +kernel)
theorem e307 : F 161480088 = 17423546 := b307 (524286,17423546) (by decide)

def r308 : List (ℕ × ℕ) := [(524286,17477161)]
theorem b308 : Good 161480088 r308 := certifyBlock 161480088 524286 20480 17423546 r308 (by decide) e307 (by decide +kernel)
theorem e308 : F 162004374 = 17477161 := b308 (524286,17477161) (by decide)

def r309 : List (ℕ × ℕ) := [(524286,17530598)]
theorem b309 : Good 162004374 r309 := certifyBlock 162004374 524286 20480 17477161 r309 (by decide) e308 (by decide +kernel)
theorem e309 : F 162528660 = 17530598 := b309 (524286,17530598) (by decide)

def r310 : List (ℕ × ℕ) := [(524286,17584123)]
theorem b310 : Good 162528660 r310 := certifyBlock 162528660 524286 20480 17530598 r310 (by decide) e309 (by decide +kernel)
theorem e310 : F 163052946 = 17584123 := b310 (524286,17584123) (by decide)

def r311 : List (ℕ × ℕ) := [(524286,17637602)]
theorem b311 : Good 163052946 r311 := certifyBlock 163052946 524286 20480 17584123 r311 (by decide) e310 (by decide +kernel)
theorem e311 : F 163577232 = 17637602 := b311 (524286,17637602) (by decide)

def r312 : List (ℕ × ℕ) := [(524286,17691126)]
theorem b312 : Good 163577232 r312 := certifyBlock 163577232 524286 20480 17637602 r312 (by decide) e311 (by decide +kernel)
theorem e312 : F 164101518 = 17691126 := b312 (524286,17691126) (by decide)

def r313 : List (ℕ × ℕ) := [(524286,17744487)]
theorem b313 : Good 164101518 r313 := certifyBlock 164101518 524286 20480 17691126 r313 (by decide) e312 (by decide +kernel)
theorem e313 : F 164625804 = 17744487 := b313 (524286,17744487) (by decide)

def r314 : List (ℕ × ℕ) := [(524286,17797932)]
theorem b314 : Good 164625804 r314 := certifyBlock 164625804 524286 20480 17744487 r314 (by decide) e313 (by decide +kernel)
theorem e314 : F 165150090 = 17797932 := b314 (524286,17797932) (by decide)

def r315 : List (ℕ × ℕ) := [(21254,17800064),(524286,17851365)]
theorem b315 : Good 165150090 r315 := certifyBlock 165150090 524286 20480 17797932 r315 (by decide) e314 (by decide +kernel)
theorem e315 : F 165674376 = 17851365 := b315 (524286,17851365) (by decide)

def r316 : List (ℕ × ℕ) := [(524286,17904678)]
theorem b316 : Good 165674376 r316 := certifyBlock 165674376 524286 20480 17851365 r316 (by decide) e315 (by decide +kernel)
theorem e316 : F 166198662 = 17904678 := b316 (524286,17904678) (by decide)

def r317 : List (ℕ × ℕ) := [(524286,17958207)]
theorem b317 : Good 166198662 r317 := certifyBlock 166198662 524286 20480 17904678 r317 (by decide) e316 (by decide +kernel)
theorem e317 : F 166722948 = 17958207 := b317 (524286,17958207) (by decide)

def r318 : List (ℕ × ℕ) := [(524286,18011598)]
theorem b318 : Good 166722948 r318 := certifyBlock 166722948 524286 20480 17958207 r318 (by decide) e317 (by decide +kernel)
theorem e318 : F 167247234 = 18011598 := b318 (524286,18011598) (by decide)

def r319 : List (ℕ × ℕ) := [(524286,18065167)]
theorem b319 : Good 167247234 r319 := certifyBlock 167247234 524286 20480 18011598 r319 (by decide) e318 (by decide +kernel)
theorem e319 : F 167771520 = 18065167 := b319 (524286,18065167) (by decide)

def r320 : List (ℕ × ℕ) := [(524286,18118455)]
theorem b320 : Good 167771520 r320 := certifyBlock 167771520 524286 20480 18065167 r320 (by decide) e319 (by decide +kernel)
theorem e320 : F 168295806 = 18118455 := b320 (524286,18118455) (by decide)

def r321 : List (ℕ × ℕ) := [(524286,18171867)]
theorem b321 : Good 168295806 r321 := certifyBlock 168295806 524286 20480 18118455 r321 (by decide) e320 (by decide +kernel)
theorem e321 : F 168820092 = 18171867 := b321 (524286,18171867) (by decide)

def r322 : List (ℕ × ℕ) := [(524286,18225106)]
theorem b322 : Good 168820092 r322 := certifyBlock 168820092 524286 20480 18171867 r322 (by decide) e321 (by decide +kernel)
theorem e322 : F 169344378 = 18225106 := b322 (524286,18225106) (by decide)

def r323 : List (ℕ × ℕ) := [(524286,18278572)]
theorem b323 : Good 169344378 r323 := certifyBlock 169344378 524286 20480 18225106 r323 (by decide) e322 (by decide +kernel)
theorem e323 : F 169868664 = 18278572 := b323 (524286,18278572) (by decide)

def r324 : List (ℕ × ℕ) := [(524286,18332085)]
theorem b324 : Good 169868664 r324 := certifyBlock 169868664 524286 20480 18278572 r324 (by decide) e323 (by decide +kernel)
theorem e324 : F 170392950 = 18332085 := b324 (524286,18332085) (by decide)

def r325 : List (ℕ × ℕ) := [(524286,18385503)]
theorem b325 : Good 170392950 r325 := certifyBlock 170392950 524286 20480 18332085 r325 (by decide) e324 (by decide +kernel)
theorem e325 : F 170917236 = 18385503 := b325 (524286,18385503) (by decide)

def r326 : List (ℕ × ℕ) := [(335343,18419642),(524286,18438746)]
theorem b326 : Good 170917236 r326 := certifyBlock 170917236 524286 20480 18385503 r326 (by decide) e325 (by decide +kernel)
theorem e326 : F 171441522 = 18438746 := b326 (524286,18438746) (by decide)

def r327 : List (ℕ × ℕ) := [(524286,18492221)]
theorem b327 : Good 171441522 r327 := certifyBlock 171441522 524286 20480 18438746 r327 (by decide) e326 (by decide +kernel)
theorem e327 : F 171965808 = 18492221 := b327 (524286,18492221) (by decide)

def r328 : List (ℕ × ℕ) := [(524286,18545613)]
theorem b328 : Good 171965808 r328 := certifyBlock 171965808 524286 20480 18492221 r328 (by decide) e327 (by decide +kernel)
theorem e328 : F 172490094 = 18545613 := b328 (524286,18545613) (by decide)

def r329 : List (ℕ × ℕ) := [(524286,18598916)]
theorem b329 : Good 172490094 r329 := certifyBlock 172490094 524286 20480 18545613 r329 (by decide) e328 (by decide +kernel)
theorem e329 : F 173014380 = 18598916 := b329 (524286,18598916) (by decide)

def r330 : List (ℕ × ℕ) := [(524286,18652227)]
theorem b330 : Good 173014380 r330 := certifyBlock 173014380 524286 20480 18598916 r330 (by decide) e329 (by decide +kernel)
theorem e330 : F 173538666 = 18652227 := b330 (524286,18652227) (by decide)

def r331 : List (ℕ × ℕ) := [(524286,18705392)]
theorem b331 : Good 173538666 r331 := certifyBlock 173538666 524286 20480 18652227 r331 (by decide) e330 (by decide +kernel)
theorem e331 : F 174062952 = 18705392 := b331 (524286,18705392) (by decide)

def r332 : List (ℕ × ℕ) := [(524286,18758648)]
theorem b332 : Good 174062952 r332 := certifyBlock 174062952 524286 20480 18705392 r332 (by decide) e331 (by decide +kernel)
theorem e332 : F 174587238 = 18758648 := b332 (524286,18758648) (by decide)

def r333 : List (ℕ × ℕ) := [(524286,18812168)]
theorem b333 : Good 174587238 r333 := certifyBlock 174587238 524286 20480 18758648 r333 (by decide) e332 (by decide +kernel)
theorem e333 : F 175111524 = 18812168 := b333 (524286,18812168) (by decide)

def r334 : List (ℕ × ℕ) := [(524286,18865468)]
theorem b334 : Good 175111524 r334 := certifyBlock 175111524 524286 20480 18812168 r334 (by decide) e333 (by decide +kernel)
theorem e334 : F 175635810 = 18865468 := b334 (524286,18865468) (by decide)

def r335 : List (ℕ × ℕ) := [(524286,18918545)]
theorem b335 : Good 175635810 r335 := certifyBlock 175635810 524286 20480 18865468 r335 (by decide) e334 (by decide +kernel)
theorem e335 : F 176160096 = 18918545 := b335 (524286,18918545) (by decide)

def r336 : List (ℕ × ℕ) := [(524286,18971934)]
theorem b336 : Good 176160096 r336 := certifyBlock 176160096 524286 20480 18918545 r336 (by decide) e335 (by decide +kernel)
theorem e336 : F 176684382 = 18971934 := b336 (524286,18971934) (by decide)

def r337 : List (ℕ × ℕ) := [(454188,19018123),(524286,19025249)]
theorem b337 : Good 176684382 r337 := certifyBlock 176684382 524286 20480 18971934 r337 (by decide) e336 (by decide +kernel)
theorem e337 : F 177208668 = 19025249 := b337 (524286,19025249) (by decide)

def r338 : List (ℕ × ℕ) := [(524286,19078511)]
theorem b338 : Good 177208668 r338 := certifyBlock 177208668 524286 20480 19025249 r338 (by decide) e337 (by decide +kernel)
theorem e338 : F 177732954 = 19078511 := b338 (524286,19078511) (by decide)

def r339 : List (ℕ × ℕ) := [(524286,19131748)]
theorem b339 : Good 177732954 r339 := certifyBlock 177732954 524286 20480 19078511 r339 (by decide) e338 (by decide +kernel)
theorem e339 : F 178257240 = 19131748 := b339 (524286,19131748) (by decide)

def r340 : List (ℕ × ℕ) := [(524286,19184945)]
theorem b340 : Good 178257240 r340 := certifyBlock 178257240 524286 20480 19131748 r340 (by decide) e339 (by decide +kernel)
theorem e340 : F 178781526 = 19184945 := b340 (524286,19184945) (by decide)

def r341 : List (ℕ × ℕ) := [(524286,19238118)]
theorem b341 : Good 178781526 r341 := certifyBlock 178781526 524286 20480 19184945 r341 (by decide) e340 (by decide +kernel)
theorem e341 : F 179305812 = 19238118 := b341 (524286,19238118) (by decide)

def r342 : List (ℕ × ℕ) := [(524286,19291357)]
theorem b342 : Good 179305812 r342 := certifyBlock 179305812 524286 20480 19238118 r342 (by decide) e341 (by decide +kernel)
theorem e342 : F 179830098 = 19291357 := b342 (524286,19291357) (by decide)

def r343 : List (ℕ × ℕ) := [(524286,19344307)]
theorem b343 : Good 179830098 r343 := certifyBlock 179830098 524286 20480 19291357 r343 (by decide) e342 (by decide +kernel)
theorem e343 : F 180354384 = 19344307 := b343 (524286,19344307) (by decide)

def r344 : List (ℕ × ℕ) := [(524286,19397667)]
theorem b344 : Good 180354384 r344 := certifyBlock 180354384 524286 20480 19344307 r344 (by decide) e343 (by decide +kernel)
theorem e344 : F 180878670 = 19397667 := b344 (524286,19397667) (by decide)

def r345 : List (ℕ × ℕ) := [(524286,19450771)]
theorem b345 : Good 180878670 r345 := certifyBlock 180878670 524286 20480 19397667 r345 (by decide) e344 (by decide +kernel)
theorem e345 : F 181402956 = 19450771 := b345 (524286,19450771) (by decide)

def r346 : List (ℕ × ℕ) := [(524286,19504113)]
theorem b346 : Good 181402956 r346 := certifyBlock 181402956 524286 20480 19450771 r346 (by decide) e345 (by decide +kernel)
theorem e346 : F 181927242 = 19504113 := b346 (524286,19504113) (by decide)

def r347 : List (ℕ × ℕ) := [(524286,19557151)]
theorem b347 : Good 181927242 r347 := certifyBlock 181927242 524286 20480 19504113 r347 (by decide) e346 (by decide +kernel)
theorem e347 : F 182451528 = 19557151 := b347 (524286,19557151) (by decide)

def r348 : List (ℕ × ℕ) := [(372612,19595149),(524286,19610435)]
theorem b348 : Good 182451528 r348 := certifyBlock 182451528 524286 20480 19557151 r348 (by decide) e347 (by decide +kernel)
theorem e348 : F 182975814 = 19610435 := b348 (524286,19610435) (by decide)

def r349 : List (ℕ × ℕ) := [(524286,19663748)]
theorem b349 : Good 182975814 r349 := certifyBlock 182975814 524286 20480 19610435 r349 (by decide) e348 (by decide +kernel)
theorem e349 : F 183500100 = 19663748 := b349 (524286,19663748) (by decide)

def r350 : List (ℕ × ℕ) := [(524286,19716957)]
theorem b350 : Good 183500100 r350 := certifyBlock 183500100 524286 20480 19663748 r350 (by decide) e349 (by decide +kernel)
theorem e350 : F 184024386 = 19716957 := b350 (524286,19716957) (by decide)

def r351 : List (ℕ × ℕ) := [(524286,19769981)]
theorem b351 : Good 184024386 r351 := certifyBlock 184024386 524286 20480 19716957 r351 (by decide) e350 (by decide +kernel)
theorem e351 : F 184548672 = 19769981 := b351 (524286,19769981) (by decide)

def r352 : List (ℕ × ℕ) := [(524286,19823045)]
theorem b352 : Good 184548672 r352 := certifyBlock 184548672 524286 20480 19769981 r352 (by decide) e351 (by decide +kernel)
theorem e352 : F 185072958 = 19823045 := b352 (524286,19823045) (by decide)

def r353 : List (ℕ × ℕ) := [(524286,19876071)]
theorem b353 : Good 185072958 r353 := certifyBlock 185072958 524286 20480 19823045 r353 (by decide) e352 (by decide +kernel)
theorem e353 : F 185597244 = 19876071 := b353 (524286,19876071) (by decide)

def r354 : List (ℕ × ℕ) := [(524286,19929245)]
theorem b354 : Good 185597244 r354 := certifyBlock 185597244 524286 20480 19876071 r354 (by decide) e353 (by decide +kernel)
theorem e354 : F 186121530 = 19929245 := b354 (524286,19929245) (by decide)

def r355 : List (ℕ × ℕ) := [(524286,19982234)]
theorem b355 : Good 186121530 r355 := certifyBlock 186121530 524286 20480 19929245 r355 (by decide) e354 (by decide +kernel)
theorem e355 : F 186645816 = 19982234 := b355 (524286,19982234) (by decide)

def r356 : List (ℕ × ℕ) := [(524286,20035415)]
theorem b356 : Good 186645816 r356 := certifyBlock 186645816 524286 20480 19982234 r356 (by decide) e355 (by decide +kernel)
theorem e356 : F 187170102 = 20035415 := b356 (524286,20035415) (by decide)

def r357 : List (ℕ × ℕ) := [(524286,20088795)]
theorem b357 : Good 187170102 r357 := certifyBlock 187170102 524286 20480 20035415 r357 (by decide) e356 (by decide +kernel)
theorem e357 : F 187694388 = 20088795 := b357 (524286,20088795) (by decide)

def r358 : List (ℕ × ℕ) := [(524286,20141932)]
theorem b358 : Good 187694388 r358 := certifyBlock 187694388 524286 20480 20088795 r358 (by decide) e357 (by decide +kernel)
theorem e358 : F 188218674 = 20141932 := b358 (524286,20141932) (by decide)

def r359 : List (ℕ × ℕ) := [(87213,20150826),(524286,20195128)]
theorem b359 : Good 188218674 r359 := certifyBlock 188218674 524286 20480 20141932 r359 (by decide) e358 (by decide +kernel)
theorem e359 : F 188742960 = 20195128 := b359 (524286,20195128) (by decide)

def r360 : List (ℕ × ℕ) := [(524286,20248518)]
theorem b360 : Good 188742960 r360 := certifyBlock 188742960 524286 20480 20195128 r360 (by decide) e359 (by decide +kernel)
theorem e360 : F 189267246 = 20248518 := b360 (524286,20248518) (by decide)

def r361 : List (ℕ × ℕ) := [(524286,20301538)]
theorem b361 : Good 189267246 r361 := certifyBlock 189267246 524286 20480 20248518 r361 (by decide) e360 (by decide +kernel)
theorem e361 : F 189791532 = 20301538 := b361 (524286,20301538) (by decide)

def r362 : List (ℕ × ℕ) := [(524286,20354787)]
theorem b362 : Good 189791532 r362 := certifyBlock 189791532 524286 20480 20301538 r362 (by decide) e361 (by decide +kernel)
theorem e362 : F 190315818 = 20354787 := b362 (524286,20354787) (by decide)

def r363 : List (ℕ × ℕ) := [(524286,20407915)]
theorem b363 : Good 190315818 r363 := certifyBlock 190315818 524286 20480 20354787 r363 (by decide) e362 (by decide +kernel)
theorem e363 : F 190840104 = 20407915 := b363 (524286,20407915) (by decide)

def r364 : List (ℕ × ℕ) := [(524286,20460961)]
theorem b364 : Good 190840104 r364 := certifyBlock 190840104 524286 20480 20407915 r364 (by decide) e363 (by decide +kernel)
theorem e364 : F 191364390 = 20460961 := b364 (524286,20460961) (by decide)

def r365 : List (ℕ × ℕ) := [(524286,20514005)]
theorem b365 : Good 191364390 r365 := certifyBlock 191364390 524286 20480 20460961 r365 (by decide) e364 (by decide +kernel)
theorem e365 : F 191888676 = 20514005 := b365 (524286,20514005) (by decide)

def r366 : List (ℕ × ℕ) := [(524286,20566952)]
theorem b366 : Good 191888676 r366 := certifyBlock 191888676 524286 20480 20514005 r366 (by decide) e365 (by decide +kernel)
theorem e366 : F 192412962 = 20566952 := b366 (524286,20566952) (by decide)

def r367 : List (ℕ × ℕ) := [(524286,20619912)]
theorem b367 : Good 192412962 r367 := certifyBlock 192412962 524286 20480 20566952 r367 (by decide) e366 (by decide +kernel)
theorem e367 : F 192937248 = 20619912 := b367 (524286,20619912) (by decide)

def r368 : List (ℕ × ℕ) := [(524286,20672881)]
theorem b368 : Good 192937248 r368 := certifyBlock 192937248 524286 20480 20619912 r368 (by decide) e367 (by decide +kernel)
theorem e368 : F 193461534 = 20672881 := b368 (524286,20672881) (by decide)

def r369 : List (ℕ × ℕ) := [(123284,20685390),(524286,20726041)]
theorem b369 : Good 193461534 r369 := certifyBlock 193461534 524286 20480 20672881 r369 (by decide) e368 (by decide +kernel)
theorem e369 : F 193985820 = 20726041 := b369 (524286,20726041) (by decide)

def r370 : List (ℕ × ℕ) := [(524286,20778973)]
theorem b370 : Good 193985820 r370 := certifyBlock 193985820 524286 20480 20726041 r370 (by decide) e369 (by decide +kernel)
theorem e370 : F 194510106 = 20778973 := b370 (524286,20778973) (by decide)

def r371 : List (ℕ × ℕ) := [(524286,20831931)]
theorem b371 : Good 194510106 r371 := certifyBlock 194510106 524286 20480 20778973 r371 (by decide) e370 (by decide +kernel)
theorem e371 : F 195034392 = 20831931 := b371 (524286,20831931) (by decide)

def r372 : List (ℕ × ℕ) := [(524286,20884819)]
theorem b372 : Good 195034392 r372 := certifyBlock 195034392 524286 20480 20831931 r372 (by decide) e371 (by decide +kernel)
theorem e372 : F 195558678 = 20884819 := b372 (524286,20884819) (by decide)

def r373 : List (ℕ × ℕ) := [(524286,20937952)]
theorem b373 : Good 195558678 r373 := certifyBlock 195558678 524286 20480 20884819 r373 (by decide) e372 (by decide +kernel)
theorem e373 : F 196082964 = 20937952 := b373 (524286,20937952) (by decide)

def r374 : List (ℕ × ℕ) := [(524286,20990849)]
theorem b374 : Good 196082964 r374 := certifyBlock 196082964 524286 20480 20937952 r374 (by decide) e373 (by decide +kernel)
theorem e374 : F 196607250 = 20990849 := b374 (524286,20990849) (by decide)

def r375 : List (ℕ × ℕ) := [(524286,21043890)]
theorem b375 : Good 196607250 r375 := certifyBlock 196607250 524286 20480 20990849 r375 (by decide) e374 (by decide +kernel)
theorem e375 : F 197131536 = 21043890 := b375 (524286,21043890) (by decide)

def r376 : List (ℕ × ℕ) := [(524286,21096945)]
theorem b376 : Good 197131536 r376 := certifyBlock 197131536 524286 20480 21043890 r376 (by decide) e375 (by decide +kernel)
theorem e376 : F 197655822 = 21096945 := b376 (524286,21096945) (by decide)

def r377 : List (ℕ × ℕ) := [(524286,21149623)]
theorem b377 : Good 197655822 r377 := certifyBlock 197655822 524286 20480 21096945 r377 (by decide) e376 (by decide +kernel)
theorem e377 : F 198180108 = 21149623 := b377 (524286,21149623) (by decide)

def r378 : List (ℕ × ℕ) := [(483068,21198448),(524286,21202608)]
theorem b378 : Good 198180108 r378 := certifyBlock 198180108 524286 20480 21149623 r378 (by decide) e377 (by decide +kernel)
theorem e378 : F 198704394 = 21202608 := b378 (524286,21202608) (by decide)

def r379 : List (ℕ × ℕ) := [(524286,21255697)]
theorem b379 : Good 198704394 r379 := certifyBlock 198704394 524286 20480 21202608 r379 (by decide) e378 (by decide +kernel)
theorem e379 : F 199228680 = 21255697 := b379 (524286,21255697) (by decide)

def r380 : List (ℕ × ℕ) := [(524286,21308476)]
theorem b380 : Good 199228680 r380 := certifyBlock 199228680 524286 20480 21255697 r380 (by decide) e379 (by decide +kernel)
theorem e380 : F 199752966 = 21308476 := b380 (524286,21308476) (by decide)

def r381 : List (ℕ × ℕ) := [(524286,21361528)]
theorem b381 : Good 199752966 r381 := certifyBlock 199752966 524286 20480 21308476 r381 (by decide) e380 (by decide +kernel)
theorem e381 : F 200277252 = 21361528 := b381 (524286,21361528) (by decide)

def r382 : List (ℕ × ℕ) := [(524286,21414389)]
theorem b382 : Good 200277252 r382 := certifyBlock 200277252 524286 20480 21361528 r382 (by decide) e381 (by decide +kernel)
theorem e382 : F 200801538 = 21414389 := b382 (524286,21414389) (by decide)

def r383 : List (ℕ × ℕ) := [(524286,21467360)]
theorem b383 : Good 200801538 r383 := certifyBlock 200801538 524286 20480 21414389 r383 (by decide) e382 (by decide +kernel)
theorem e383 : F 201325824 = 21467360 := b383 (524286,21467360) (by decide)

def r384 : List (ℕ × ℕ) := [(524286,21520354)]
theorem b384 : Good 201325824 r384 := certifyBlock 201325824 524286 20480 21467360 r384 (by decide) e383 (by decide +kernel)
theorem e384 : F 201850110 = 21520354 := b384 (524286,21520354) (by decide)

def r385 : List (ℕ × ℕ) := [(524286,21573198)]
theorem b385 : Good 201850110 r385 := certifyBlock 201850110 524286 20480 21520354 r385 (by decide) e384 (by decide +kernel)
theorem e385 : F 202374396 = 21573198 := b385 (524286,21573198) (by decide)

def r386 : List (ℕ × ℕ) := [(524286,21626140)]
theorem b386 : Good 202374396 r386 := certifyBlock 202374396 524286 20480 21573198 r386 (by decide) e385 (by decide +kernel)
theorem e386 : F 202898682 = 21626140 := b386 (524286,21626140) (by decide)

def r387 : List (ℕ × ℕ) := [(524286,21679019)]
theorem b387 : Good 202898682 r387 := certifyBlock 202898682 524286 20480 21626140 r387 (by decide) e386 (by decide +kernel)
theorem e387 : F 203422968 = 21679019 := b387 (524286,21679019) (by decide)

def r388 : List (ℕ × ℕ) := [(114259,21690651),(524286,21731937)]
theorem b388 : Good 203422968 r388 := certifyBlock 203422968 524286 20480 21679019 r388 (by decide) e387 (by decide +kernel)
theorem e388 : F 203947254 = 21731937 := b388 (524286,21731937) (by decide)

def r389 : List (ℕ × ℕ) := [(524286,21784787)]
theorem b389 : Good 203947254 r389 := certifyBlock 203947254 524286 20480 21731937 r389 (by decide) e388 (by decide +kernel)
theorem e389 : F 204471540 = 21784787 := b389 (524286,21784787) (by decide)

def r390 : List (ℕ × ℕ) := [(524286,21837597)]
theorem b390 : Good 204471540 r390 := certifyBlock 204471540 524286 20480 21784787 r390 (by decide) e389 (by decide +kernel)
theorem e390 : F 204995826 = 21837597 := b390 (524286,21837597) (by decide)

def r391 : List (ℕ × ℕ) := [(524286,21890517)]
theorem b391 : Good 204995826 r391 := certifyBlock 204995826 524286 20480 21837597 r391 (by decide) e390 (by decide +kernel)
theorem e391 : F 205520112 = 21890517 := b391 (524286,21890517) (by decide)

def r392 : List (ℕ × ℕ) := [(524286,21943374)]
theorem b392 : Good 205520112 r392 := certifyBlock 205520112 524286 20480 21890517 r392 (by decide) e391 (by decide +kernel)
theorem e392 : F 206044398 = 21943374 := b392 (524286,21943374) (by decide)

def r393 : List (ℕ × ℕ) := [(524286,21996241)]
theorem b393 : Good 206044398 r393 := certifyBlock 206044398 524286 20480 21943374 r393 (by decide) e392 (by decide +kernel)
theorem e393 : F 206568684 = 21996241 := b393 (524286,21996241) (by decide)

def r394 : List (ℕ × ℕ) := [(524286,22049107)]
theorem b394 : Good 206568684 r394 := certifyBlock 206568684 524286 20480 21996241 r394 (by decide) e393 (by decide +kernel)
theorem e394 : F 207092970 = 22049107 := b394 (524286,22049107) (by decide)

def r395 : List (ℕ × ℕ) := [(524286,22101998)]
theorem b395 : Good 207092970 r395 := certifyBlock 207092970 524286 20480 22049107 r395 (by decide) e394 (by decide +kernel)
theorem e395 : F 207617256 = 22101998 := b395 (524286,22101998) (by decide)

def r396 : List (ℕ × ℕ) := [(524286,22154769)]
theorem b396 : Good 207617256 r396 := certifyBlock 207617256 524286 20480 22101998 r396 (by decide) e395 (by decide +kernel)
theorem e396 : F 208141542 = 22154769 := b396 (524286,22154769) (by decide)

def r397 : List (ℕ × ℕ) := [(71614,22162010),(524286,22207720)]
theorem b397 : Good 208141542 r397 := certifyBlock 208141542 524286 20480 22154769 r397 (by decide) e396 (by decide +kernel)
theorem e397 : F 208665828 = 22207720 := b397 (524286,22207720) (by decide)

def r398 : List (ℕ × ℕ) := [(524286,22260465)]
theorem b398 : Good 208665828 r398 := certifyBlock 208665828 524286 20480 22207720 r398 (by decide) e397 (by decide +kernel)
theorem e398 : F 209190114 = 22260465 := b398 (524286,22260465) (by decide)

def r399 : List (ℕ × ℕ) := [(524286,22313139)]
theorem b399 : Good 209190114 r399 := certifyBlock 209190114 524286 20480 22260465 r399 (by decide) e398 (by decide +kernel)
theorem e399 : F 209714400 = 22313139 := b399 (524286,22313139) (by decide)

def r400 : List (ℕ × ℕ) := [(524286,22365788)]
theorem b400 : Good 209714400 r400 := certifyBlock 209714400 524286 24301 22313139 r400 (by decide) e399 (by decide +kernel)
theorem e400 : F 210238686 = 22365788 := b400 (524286,22365788) (by decide)

def r401 : List (ℕ × ℕ) := [(524286,22418676)]
theorem b401 : Good 210238686 r401 := certifyBlock 210238686 524286 24301 22365788 r401 (by decide) e400 (by decide +kernel)
theorem e401 : F 210762972 = 22418676 := b401 (524286,22418676) (by decide)

def r402 : List (ℕ × ℕ) := [(524286,22471494)]
theorem b402 : Good 210762972 r402 := certifyBlock 210762972 524286 24301 22418676 r402 (by decide) e401 (by decide +kernel)
theorem e402 : F 211287258 = 22471494 := b402 (524286,22471494) (by decide)

def r403 : List (ℕ × ℕ) := [(524286,22524384)]
theorem b403 : Good 211287258 r403 := certifyBlock 211287258 524286 24301 22471494 r403 (by decide) e402 (by decide +kernel)
theorem e403 : F 211811544 = 22524384 := b403 (524286,22524384) (by decide)

def r404 : List (ℕ × ℕ) := [(524286,22577288)]
theorem b404 : Good 211811544 r404 := certifyBlock 211811544 524286 24301 22524384 r404 (by decide) e403 (by decide +kernel)
theorem e404 : F 212335830 = 22577288 := b404 (524286,22577288) (by decide)

def r405 : List (ℕ × ℕ) := [(355236,22613050),(524286,22630175)]
theorem b405 : Good 212335830 r405 := certifyBlock 212335830 524286 24301 22577288 r405 (by decide) e404 (by decide +kernel)
theorem e405 : F 212860116 = 22630175 := b405 (524286,22630175) (by decide)

def r406 : List (ℕ × ℕ) := [(524286,22682867)]
theorem b406 : Good 212860116 r406 := certifyBlock 212860116 524286 24301 22630175 r406 (by decide) e405 (by decide +kernel)
theorem e406 : F 213384402 = 22682867 := b406 (524286,22682867) (by decide)

def r407 : List (ℕ × ℕ) := [(524286,22735544)]
theorem b407 : Good 213384402 r407 := certifyBlock 213384402 524286 24301 22682867 r407 (by decide) e406 (by decide +kernel)
theorem e407 : F 213908688 = 22735544 := b407 (524286,22735544) (by decide)

def r408 : List (ℕ × ℕ) := [(524286,22788393)]
theorem b408 : Good 213908688 r408 := certifyBlock 213908688 524286 24301 22735544 r408 (by decide) e407 (by decide +kernel)
theorem e408 : F 214432974 = 22788393 := b408 (524286,22788393) (by decide)

def r409 : List (ℕ × ℕ) := [(524286,22841022)]
theorem b409 : Good 214432974 r409 := certifyBlock 214432974 524286 24301 22788393 r409 (by decide) e408 (by decide +kernel)
theorem e409 : F 214957260 = 22841022 := b409 (524286,22841022) (by decide)

def r410 : List (ℕ × ℕ) := [(524286,22893811)]
theorem b410 : Good 214957260 r410 := certifyBlock 214957260 524286 24301 22841022 r410 (by decide) e409 (by decide +kernel)
theorem e410 : F 215481546 = 22893811 := b410 (524286,22893811) (by decide)

def r411 : List (ℕ × ℕ) := [(524286,22946474)]
theorem b411 : Good 215481546 r411 := certifyBlock 215481546 524286 24301 22893811 r411 (by decide) e410 (by decide +kernel)
theorem e411 : F 216005832 = 22946474 := b411 (524286,22946474) (by decide)

def r412 : List (ℕ × ℕ) := [(524286,22999118)]
theorem b412 : Good 216005832 r412 := certifyBlock 216005832 524286 24301 22946474 r412 (by decide) e411 (by decide +kernel)
theorem e412 : F 216530118 = 22999118 := b412 (524286,22999118) (by decide)

def r413 : List (ℕ × ℕ) := [(445828,23043839),(524286,23051757)]
theorem b413 : Good 216530118 r413 := certifyBlock 216530118 524286 24301 22999118 r413 (by decide) e412 (by decide +kernel)
theorem e413 : F 217054404 = 23051757 := b413 (524286,23051757) (by decide)

def r414 : List (ℕ × ℕ) := [(524286,23104580)]
theorem b414 : Good 217054404 r414 := certifyBlock 217054404 524286 24301 23051757 r414 (by decide) e413 (by decide +kernel)
theorem e414 : F 217578690 = 23104580 := b414 (524286,23104580) (by decide)

def r415 : List (ℕ × ℕ) := [(524286,23157169)]
theorem b415 : Good 217578690 r415 := certifyBlock 217578690 524286 24301 23104580 r415 (by decide) e414 (by decide +kernel)
theorem e415 : F 218102976 = 23157169 := b415 (524286,23157169) (by decide)

def r416 : List (ℕ × ℕ) := [(524286,23209911)]
theorem b416 : Good 218102976 r416 := certifyBlock 218102976 524286 24301 23157169 r416 (by decide) e415 (by decide +kernel)
theorem e416 : F 218627262 = 23209911 := b416 (524286,23209911) (by decide)

def r417 : List (ℕ × ℕ) := [(524286,23262591)]
theorem b417 : Good 218627262 r417 := certifyBlock 218627262 524286 24301 23209911 r417 (by decide) e416 (by decide +kernel)
theorem e417 : F 219151548 = 23262591 := b417 (524286,23262591) (by decide)

def r418 : List (ℕ × ℕ) := [(524286,23315343)]
theorem b418 : Good 219151548 r418 := certifyBlock 219151548 524286 24301 23262591 r418 (by decide) e417 (by decide +kernel)
theorem e418 : F 219675834 = 23315343 := b418 (524286,23315343) (by decide)

def r419 : List (ℕ × ℕ) := [(524286,23367958)]
theorem b419 : Good 219675834 r419 := certifyBlock 219675834 524286 24301 23315343 r419 (by decide) e418 (by decide +kernel)
theorem e419 : F 220200120 = 23367958 := b419 (524286,23367958) (by decide)

def r420 : List (ℕ × ℕ) := [(524286,23420839)]
theorem b420 : Good 220200120 r420 := certifyBlock 220200120 524286 24301 23367958 r420 (by decide) e419 (by decide +kernel)
theorem e420 : F 220724406 = 23420839 := b420 (524286,23420839) (by decide)

def r421 : List (ℕ × ℕ) := [(344036,23455428),(524286,23473524)]
theorem b421 : Good 220724406 r421 := certifyBlock 220724406 524286 24301 23420839 r421 (by decide) e420 (by decide +kernel)
theorem e421 : F 221248692 = 23473524 := b421 (524286,23473524) (by decide)

def r422 : List (ℕ × ℕ) := [(524286,23526455)]
theorem b422 : Good 221248692 r422 := certifyBlock 221248692 524286 24301 23473524 r422 (by decide) e421 (by decide +kernel)
theorem e422 : F 221772978 = 23526455 := b422 (524286,23526455) (by decide)

def r423 : List (ℕ × ℕ) := [(524286,23578982)]
theorem b423 : Good 221772978 r423 := certifyBlock 221772978 524286 24301 23526455 r423 (by decide) e422 (by decide +kernel)
theorem e423 : F 222297264 = 23578982 := b423 (524286,23578982) (by decide)

def r424 : List (ℕ × ℕ) := [(524286,23631516)]
theorem b424 : Good 222297264 r424 := certifyBlock 222297264 524286 24301 23578982 r424 (by decide) e423 (by decide +kernel)
theorem e424 : F 222821550 = 23631516 := b424 (524286,23631516) (by decide)

def r425 : List (ℕ × ℕ) := [(524286,23684204)]
theorem b425 : Good 222821550 r425 := certifyBlock 222821550 524286 24301 23631516 r425 (by decide) e424 (by decide +kernel)
theorem e425 : F 223345836 = 23684204 := b425 (524286,23684204) (by decide)

def r426 : List (ℕ × ℕ) := [(524286,23736931)]
theorem b426 : Good 223345836 r426 := certifyBlock 223345836 524286 24301 23684204 r426 (by decide) e425 (by decide +kernel)
theorem e426 : F 223870122 = 23736931 := b426 (524286,23736931) (by decide)

def r427 : List (ℕ × ℕ) := [(524286,23789477)]
theorem b427 : Good 223870122 r427 := certifyBlock 223870122 524286 24301 23736931 r427 (by decide) e426 (by decide +kernel)
theorem e427 : F 224394408 = 23789477 := b427 (524286,23789477) (by decide)

def r428 : List (ℕ × ℕ) := [(524286,23842196)]
theorem b428 : Good 224394408 r428 := certifyBlock 224394408 524286 24301 23789477 r428 (by decide) e427 (by decide +kernel)
theorem e428 : F 224918694 = 23842196 := b428 (524286,23842196) (by decide)

def r429 : List (ℕ × ℕ) := [(59843,23848170),(524286,23894672)]
theorem b429 : Good 224918694 r429 := certifyBlock 224918694 524286 24301 23842196 r429 (by decide) e428 (by decide +kernel)
theorem e429 : F 225442980 = 23894672 := b429 (524286,23894672) (by decide)

def r430 : List (ℕ × ℕ) := [(524286,23947370)]
theorem b430 : Good 225442980 r430 := certifyBlock 225442980 524286 24301 23894672 r430 (by decide) e429 (by decide +kernel)
theorem e430 : F 225967266 = 23947370 := b430 (524286,23947370) (by decide)

def r431 : List (ℕ × ℕ) := [(524286,23999927)]
theorem b431 : Good 225967266 r431 := certifyBlock 225967266 524286 24301 23947370 r431 (by decide) e430 (by decide +kernel)
theorem e431 : F 226491552 = 23999927 := b431 (524286,23999927) (by decide)

def r432 : List (ℕ × ℕ) := [(524286,24052598)]
theorem b432 : Good 226491552 r432 := certifyBlock 226491552 524286 24301 23999927 r432 (by decide) e431 (by decide +kernel)
theorem e432 : F 227015838 = 24052598 := b432 (524286,24052598) (by decide)

def r433 : List (ℕ × ℕ) := [(524286,24105104)]
theorem b433 : Good 227015838 r433 := certifyBlock 227015838 524286 24301 24052598 r433 (by decide) e432 (by decide +kernel)
theorem e433 : F 227540124 = 24105104 := b433 (524286,24105104) (by decide)

def r434 : List (ℕ × ℕ) := [(524286,24157844)]
theorem b434 : Good 227540124 r434 := certifyBlock 227540124 524286 24301 24105104 r434 (by decide) e433 (by decide +kernel)
theorem e434 : F 228064410 = 24157844 := b434 (524286,24157844) (by decide)

def r435 : List (ℕ × ℕ) := [(524286,24210504)]
theorem b435 : Good 228064410 r435 := certifyBlock 228064410 524286 24301 24157844 r435 (by decide) e434 (by decide +kernel)
theorem e435 : F 228588696 = 24210504 := b435 (524286,24210504) (by decide)

def r436 : List (ℕ × ℕ) := [(120890,24222530),(524286,24262978)]
theorem b436 : Good 228588696 r436 := certifyBlock 228588696 524286 24301 24210504 r436 (by decide) e435 (by decide +kernel)
theorem e436 : F 229112982 = 24262978 := b436 (524286,24262978) (by decide)

def r437 : List (ℕ × ℕ) := [(524286,24315531)]
theorem b437 : Good 229112982 r437 := certifyBlock 229112982 524286 24301 24262978 r437 (by decide) e436 (by decide +kernel)
theorem e437 : F 229637268 = 24315531 := b437 (524286,24315531) (by decide)

def r438 : List (ℕ × ℕ) := [(524286,24368031)]
theorem b438 : Good 229637268 r438 := certifyBlock 229637268 524286 24301 24315531 r438 (by decide) e437 (by decide +kernel)
theorem e438 : F 230161554 = 24368031 := b438 (524286,24368031) (by decide)

def r439 : List (ℕ × ℕ) := [(524286,24420585)]
theorem b439 : Good 230161554 r439 := certifyBlock 230161554 524286 24301 24368031 r439 (by decide) e438 (by decide +kernel)
theorem e439 : F 230685840 = 24420585 := b439 (524286,24420585) (by decide)

def r440 : List (ℕ × ℕ) := [(524286,24473081)]
theorem b440 : Good 230685840 r440 := certifyBlock 230685840 524286 24301 24420585 r440 (by decide) e439 (by decide +kernel)
theorem e440 : F 231210126 = 24473081 := b440 (524286,24473081) (by decide)

def r441 : List (ℕ × ℕ) := [(524286,24525792)]
theorem b441 : Good 231210126 r441 := certifyBlock 231210126 524286 24301 24473081 r441 (by decide) e440 (by decide +kernel)
theorem e441 : F 231734412 = 24525792 := b441 (524286,24525792) (by decide)

def r442 : List (ℕ × ℕ) := [(524286,24578379)]
theorem b442 : Good 231734412 r442 := certifyBlock 231734412 524286 24301 24525792 r442 (by decide) e441 (by decide +kernel)
theorem e442 : F 232258698 = 24578379 := b442 (524286,24578379) (by decide)

def r443 : List (ℕ × ℕ) := [(7308,24579085),(524286,24630835)]
theorem b443 : Good 232258698 r443 := certifyBlock 232258698 524286 24301 24578379 r443 (by decide) e442 (by decide +kernel)
theorem e443 : F 232782984 = 24630835 := b443 (524286,24630835) (by decide)

def r444 : List (ℕ × ℕ) := [(524286,24683507)]
theorem b444 : Good 232782984 r444 := certifyBlock 232782984 524286 24301 24630835 r444 (by decide) e443 (by decide +kernel)
theorem e444 : F 233307270 = 24683507 := b444 (524286,24683507) (by decide)

def r445 : List (ℕ × ℕ) := [(524286,24736097)]
theorem b445 : Good 233307270 r445 := certifyBlock 233307270 524286 24301 24683507 r445 (by decide) e444 (by decide +kernel)
theorem e445 : F 233831556 = 24736097 := b445 (524286,24736097) (by decide)

def r446 : List (ℕ × ℕ) := [(524286,24788656)]
theorem b446 : Good 233831556 r446 := certifyBlock 233831556 524286 24301 24736097 r446 (by decide) e445 (by decide +kernel)
theorem e446 : F 234355842 = 24788656 := b446 (524286,24788656) (by decide)

def r447 : List (ℕ × ℕ) := [(524286,24841029)]
theorem b447 : Good 234355842 r447 := certifyBlock 234355842 524286 24301 24788656 r447 (by decide) e446 (by decide +kernel)
theorem e447 : F 234880128 = 24841029 := b447 (524286,24841029) (by decide)

def r448 : List (ℕ × ℕ) := [(524286,24893597)]
theorem b448 : Good 234880128 r448 := certifyBlock 234880128 524286 24301 24841029 r448 (by decide) e447 (by decide +kernel)
theorem e448 : F 235404414 = 24893597 := b448 (524286,24893597) (by decide)

def r449 : List (ℕ × ℕ) := [(248865,24918558),(524286,24946114)]
theorem b449 : Good 235404414 r449 := certifyBlock 235404414 524286 24301 24893597 r449 (by decide) e448 (by decide +kernel)
theorem e449 : F 235928700 = 24946114 := b449 (524286,24946114) (by decide)

def r450 : List (ℕ × ℕ) := [(524286,24998512)]
theorem b450 : Good 235928700 r450 := certifyBlock 235928700 524286 24301 24946114 r450 (by decide) e449 (by decide +kernel)
theorem e450 : F 236452986 = 24998512 := b450 (524286,24998512) (by decide)

def r451 : List (ℕ × ℕ) := [(524286,25050883)]
theorem b451 : Good 236452986 r451 := certifyBlock 236452986 524286 24301 24998512 r451 (by decide) e450 (by decide +kernel)
theorem e451 : F 236977272 = 25050883 := b451 (524286,25050883) (by decide)

def r452 : List (ℕ × ℕ) := [(524286,25103296)]
theorem b452 : Good 236977272 r452 := certifyBlock 236977272 524286 24301 25050883 r452 (by decide) e451 (by decide +kernel)
theorem e452 : F 237501558 = 25103296 := b452 (524286,25103296) (by decide)

def r453 : List (ℕ × ℕ) := [(524286,25155759)]
theorem b453 : Good 237501558 r453 := certifyBlock 237501558 524286 24301 25103296 r453 (by decide) e452 (by decide +kernel)
theorem e453 : F 238025844 = 25155759 := b453 (524286,25155759) (by decide)

def r454 : List (ℕ × ℕ) := [(524286,25208282)]
theorem b454 : Good 238025844 r454 := certifyBlock 238025844 524286 24301 25155759 r454 (by decide) e453 (by decide +kernel)
theorem e454 : F 238550130 = 25208282 := b454 (524286,25208282) (by decide)

def r455 : List (ℕ × ℕ) := [(328142,25241231),(524286,25260942)]
theorem b455 : Good 238550130 r455 := certifyBlock 238550130 524286 24301 25208282 r455 (by decide) e454 (by decide +kernel)
theorem e455 : F 239074416 = 25260942 := b455 (524286,25260942) (by decide)

def r456 : List (ℕ × ℕ) := [(524286,25313454)]
theorem b456 : Good 239074416 r456 := certifyBlock 239074416 524286 24301 25260942 r456 (by decide) e455 (by decide +kernel)
theorem e456 : F 239598702 = 25313454 := b456 (524286,25313454) (by decide)

def r457 : List (ℕ × ℕ) := [(524286,25366097)]
theorem b457 : Good 239598702 r457 := certifyBlock 239598702 524286 24301 25313454 r457 (by decide) e456 (by decide +kernel)
theorem e457 : F 240122988 = 25366097 := b457 (524286,25366097) (by decide)

def r458 : List (ℕ × ℕ) := [(524286,25418472)]
theorem b458 : Good 240122988 r458 := certifyBlock 240122988 524286 24301 25366097 r458 (by decide) e457 (by decide +kernel)
theorem e458 : F 240647274 = 25418472 := b458 (524286,25418472) (by decide)

def r459 : List (ℕ × ℕ) := [(524286,25470849)]
theorem b459 : Good 240647274 r459 := certifyBlock 240647274 524286 24301 25418472 r459 (by decide) e458 (by decide +kernel)
theorem e459 : F 241171560 = 25470849 := b459 (524286,25470849) (by decide)

def r460 : List (ℕ × ℕ) := [(524286,25523299)]
theorem b460 : Good 241171560 r460 := certifyBlock 241171560 524286 24301 25470849 r460 (by decide) e459 (by decide +kernel)
theorem e460 : F 241695846 = 25523299 := b460 (524286,25523299) (by decide)

def r461 : List (ℕ × ℕ) := [(247820,25548053),(524286,25575789)]
theorem b461 : Good 241695846 r461 := certifyBlock 241695846 524286 24301 25523299 r461 (by decide) e460 (by decide +kernel)
theorem e461 : F 242220132 = 25575789 := b461 (524286,25575789) (by decide)

def r462 : List (ℕ × ℕ) := [(524286,25628168)]
theorem b462 : Good 242220132 r462 := certifyBlock 242220132 524286 24301 25575789 r462 (by decide) e461 (by decide +kernel)
theorem e462 : F 242744418 = 25628168 := b462 (524286,25628168) (by decide)

def r463 : List (ℕ × ℕ) := [(524286,25680622)]
theorem b463 : Good 242744418 r463 := certifyBlock 242744418 524286 24301 25628168 r463 (by decide) e462 (by decide +kernel)
theorem e463 : F 243268704 = 25680622 := b463 (524286,25680622) (by decide)

def r464 : List (ℕ × ℕ) := [(524286,25732967)]
theorem b464 : Good 243268704 r464 := certifyBlock 243268704 524286 24301 25680622 r464 (by decide) e463 (by decide +kernel)
theorem e464 : F 243792990 = 25732967 := b464 (524286,25732967) (by decide)

def r465 : List (ℕ × ℕ) := [(524286,25785334)]
theorem b465 : Good 243792990 r465 := certifyBlock 243792990 524286 24301 25732967 r465 (by decide) e464 (by decide +kernel)
theorem e465 : F 244317276 = 25785334 := b465 (524286,25785334) (by decide)

def r466 : List (ℕ × ℕ) := [(524286,25837723)]
theorem b466 : Good 244317276 r466 := certifyBlock 244317276 524286 24301 25785334 r466 (by decide) e465 (by decide +kernel)
theorem e466 : F 244841562 = 25837723 := b466 (524286,25837723) (by decide)

def r467 : List (ℕ × ℕ) := [(16913,25839438),(524286,25890203)]
theorem b467 : Good 244841562 r467 := certifyBlock 244841562 524286 24301 25837723 r467 (by decide) e466 (by decide +kernel)
theorem e467 : F 245365848 = 25890203 := b467 (524286,25890203) (by decide)

def r468 : List (ℕ × ℕ) := [(524286,25942593)]
theorem b468 : Good 245365848 r468 := certifyBlock 245365848 524286 24301 25890203 r468 (by decide) e467 (by decide +kernel)
theorem e468 : F 245890134 = 25942593 := b468 (524286,25942593) (by decide)

def r469 : List (ℕ × ℕ) := [(524286,25994966)]
theorem b469 : Good 245890134 r469 := certifyBlock 245890134 524286 24301 25942593 r469 (by decide) e468 (by decide +kernel)
theorem e469 : F 246414420 = 25994966 := b469 (524286,25994966) (by decide)

def r470 : List (ℕ × ℕ) := [(524286,26047351)]
theorem b470 : Good 246414420 r470 := certifyBlock 246414420 524286 24301 25994966 r470 (by decide) e469 (by decide +kernel)
theorem e470 : F 246938706 = 26047351 := b470 (524286,26047351) (by decide)

def r471 : List (ℕ × ℕ) := [(524286,26099715)]
theorem b471 : Good 246938706 r471 := certifyBlock 246938706 524286 24301 26047351 r471 (by decide) e470 (by decide +kernel)
theorem e471 : F 247462992 = 26099715 := b471 (524286,26099715) (by decide)

def r472 : List (ℕ × ℕ) := [(163640,26116132),(524286,26152263)]
theorem b472 : Good 247462992 r472 := certifyBlock 247462992 524286 24301 26099715 r472 (by decide) e471 (by decide +kernel)
theorem e472 : F 247987278 = 26152263 := b472 (524286,26152263) (by decide)

def r473 : List (ℕ × ℕ) := [(524286,26204602)]
theorem b473 : Good 247987278 r473 := certifyBlock 247987278 524286 24301 26152263 r473 (by decide) e472 (by decide +kernel)
theorem e473 : F 248511564 = 26204602 := b473 (524286,26204602) (by decide)

def r474 : List (ℕ × ℕ) := [(524286,26256941)]
theorem b474 : Good 248511564 r474 := certifyBlock 248511564 524286 24301 26204602 r474 (by decide) e473 (by decide +kernel)
theorem e474 : F 249035850 = 26256941 := b474 (524286,26256941) (by decide)

def r475 : List (ℕ × ℕ) := [(524286,26309266)]
theorem b475 : Good 249035850 r475 := certifyBlock 249035850 524286 24301 26256941 r475 (by decide) e474 (by decide +kernel)
theorem e475 : F 249560136 = 26309266 := b475 (524286,26309266) (by decide)

def r476 : List (ℕ × ℕ) := [(524286,26361513)]
theorem b476 : Good 249560136 r476 := certifyBlock 249560136 524286 24301 26309266 r476 (by decide) e475 (by decide +kernel)
theorem e476 : F 250084422 = 26361513 := b476 (524286,26361513) (by decide)

def r477 : List (ℕ × ℕ) := [(170803,26378667),(524286,26413873)]
theorem b477 : Good 250084422 r477 := certifyBlock 250084422 524286 24301 26361513 r477 (by decide) e476 (by decide +kernel)
theorem e477 : F 250608708 = 26413873 := b477 (524286,26413873) (by decide)

def r478 : List (ℕ × ℕ) := [(524286,26466022)]
theorem b478 : Good 250608708 r478 := certifyBlock 250608708 524286 24301 26413873 r478 (by decide) e477 (by decide +kernel)
theorem e478 : F 251132994 = 26466022 := b478 (524286,26466022) (by decide)

def r479 : List (ℕ × ℕ) := [(524286,26518219)]
theorem b479 : Good 251132994 r479 := certifyBlock 251132994 524286 24301 26466022 r479 (by decide) e478 (by decide +kernel)
theorem e479 : F 251657280 = 26518219 := b479 (524286,26518219) (by decide)

def r480 : List (ℕ × ℕ) := [(524286,26570586)]
theorem b480 : Good 251657280 r480 := certifyBlock 251657280 524286 24301 26518219 r480 (by decide) e479 (by decide +kernel)
theorem e480 : F 252181566 = 26570586 := b480 (524286,26570586) (by decide)

def r481 : List (ℕ × ℕ) := [(524286,26622712)]
theorem b481 : Good 252181566 r481 := certifyBlock 252181566 524286 24301 26570586 r481 (by decide) e480 (by decide +kernel)
theorem e481 : F 252705852 = 26622712 := b481 (524286,26622712) (by decide)

def r482 : List (ℕ × ℕ) := [(43456,26627105),(524286,26675096)]
theorem b482 : Good 252705852 r482 := certifyBlock 252705852 524286 24301 26622712 r482 (by decide) e481 (by decide +kernel)
theorem e482 : F 253230138 = 26675096 := b482 (524286,26675096) (by decide)

def r483 : List (ℕ × ℕ) := [(524286,26727315)]
theorem b483 : Good 253230138 r483 := certifyBlock 253230138 524286 24301 26675096 r483 (by decide) e482 (by decide +kernel)
theorem e483 : F 253754424 = 26727315 := b483 (524286,26727315) (by decide)

def r484 : List (ℕ × ℕ) := [(524286,26779660)]
theorem b484 : Good 253754424 r484 := certifyBlock 253754424 524286 24301 26727315 r484 (by decide) e483 (by decide +kernel)
theorem e484 : F 254278710 = 26779660 := b484 (524286,26779660) (by decide)

def r485 : List (ℕ × ℕ) := [(524286,26832077)]
theorem b485 : Good 254278710 r485 := certifyBlock 254278710 524286 24301 26779660 r485 (by decide) e484 (by decide +kernel)
theorem e485 : F 254802996 = 26832077 := b485 (524286,26832077) (by decide)

def r486 : List (ℕ × ℕ) := [(306473,26862445),(524286,26884158)]
theorem b486 : Good 254802996 r486 := certifyBlock 254802996 524286 24301 26832077 r486 (by decide) e485 (by decide +kernel)
theorem e486 : F 255327282 = 26884158 := b486 (524286,26884158) (by decide)

def r487 : List (ℕ × ℕ) := [(524286,26936190)]
theorem b487 : Good 255327282 r487 := certifyBlock 255327282 524286 24301 26884158 r487 (by decide) e486 (by decide +kernel)
theorem e487 : F 255851568 = 26936190 := b487 (524286,26936190) (by decide)

def r488 : List (ℕ × ℕ) := [(524286,26988612)]
theorem b488 : Good 255851568 r488 := certifyBlock 255851568 524286 24301 26936190 r488 (by decide) e487 (by decide +kernel)
theorem e488 : F 256375854 = 26988612 := b488 (524286,26988612) (by decide)

def r489 : List (ℕ × ℕ) := [(524286,27040828)]
theorem b489 : Good 256375854 r489 := certifyBlock 256375854 524286 24301 26988612 r489 (by decide) e488 (by decide +kernel)
theorem e489 : F 256900140 = 27040828 := b489 (524286,27040828) (by decide)

def r490 : List (ℕ × ℕ) := [(445059,27085051),(524286,27092951)]
theorem b490 : Good 256900140 r490 := certifyBlock 256900140 524286 24301 27040828 r490 (by decide) e489 (by decide +kernel)
theorem e490 : F 257424426 = 27092951 := b490 (524286,27092951) (by decide)

def r491 : List (ℕ × ℕ) := [(524286,27145156)]
theorem b491 : Good 257424426 r491 := certifyBlock 257424426 524286 24301 27092951 r491 (by decide) e490 (by decide +kernel)
theorem e491 : F 257948712 = 27145156 := b491 (524286,27145156) (by decide)

def r492 : List (ℕ × ℕ) := [(524286,27197621)]
theorem b492 : Good 257948712 r492 := certifyBlock 257948712 524286 24301 27145156 r492 (by decide) e491 (by decide +kernel)
theorem e492 : F 258472998 = 27197621 := b492 (524286,27197621) (by decide)

def r493 : List (ℕ × ℕ) := [(524286,27250000)]
theorem b493 : Good 258472998 r493 := certifyBlock 258472998 524286 24301 27197621 r493 (by decide) e492 (by decide +kernel)
theorem e493 : F 258997284 = 27250000 := b493 (524286,27250000) (by decide)

def r494 : List (ℕ × ℕ) := [(462672,27296079),(524286,27302248)]
theorem b494 : Good 258997284 r494 := certifyBlock 258997284 524286 24301 27250000 r494 (by decide) e493 (by decide +kernel)
theorem e494 : F 259521570 = 27302248 := b494 (524286,27302248) (by decide)

def r495 : List (ℕ × ℕ) := [(524286,27354564)]
theorem b495 : Good 259521570 r495 := certifyBlock 259521570 524286 24301 27302248 r495 (by decide) e494 (by decide +kernel)
theorem e495 : F 260045856 = 27354564 := b495 (524286,27354564) (by decide)

def r496 : List (ℕ × ℕ) := [(524286,27406617)]
theorem b496 : Good 260045856 r496 := certifyBlock 260045856 524286 24301 27354564 r496 (by decide) e495 (by decide +kernel)
theorem e496 : F 260570142 = 27406617 := b496 (524286,27406617) (by decide)

def r497 : List (ℕ × ℕ) := [(524286,27458822)]
theorem b497 : Good 260570142 r497 := certifyBlock 260570142 524286 24301 27406617 r497 (by decide) e496 (by decide +kernel)
theorem e497 : F 261094428 = 27458822 := b497 (524286,27458822) (by decide)

def r498 : List (ℕ × ℕ) := [(370294,27495772),(524286,27511187)]
theorem b498 : Good 261094428 r498 := certifyBlock 261094428 524286 24301 27458822 r498 (by decide) e497 (by decide +kernel)
theorem e498 : F 261618714 = 27511187 := b498 (524286,27511187) (by decide)

def r499 : List (ℕ × ℕ) := [(524286,27563360)]
theorem b499 : Good 261618714 r499 := certifyBlock 261618714 524286 24301 27511187 r499 (by decide) e498 (by decide +kernel)
theorem e499 : F 262143000 = 27563360 := b499 (524286,27563360) (by decide)

def r500 : List (ℕ × ℕ) := [(524286,27615626)]
theorem b500 : Good 262143000 r500 := certifyBlock 262143000 524286 24301 27563360 r500 (by decide) e499 (by decide +kernel)
theorem e500 : F 262667286 = 27615626 := b500 (524286,27615626) (by decide)

def r501 : List (ℕ × ℕ) := [(524286,27667739)]
theorem b501 : Good 262667286 r501 := certifyBlock 262667286 524286 24301 27615626 r501 (by decide) e500 (by decide +kernel)
theorem e501 : F 263191572 = 27667739 := b501 (524286,27667739) (by decide)

def r502 : List (ℕ × ℕ) := [(170233,27684764),(524286,27720044)]
theorem b502 : Good 263191572 r502 := certifyBlock 263191572 524286 24301 27667739 r502 (by decide) e501 (by decide +kernel)
theorem e502 : F 263715858 = 27720044 := b502 (524286,27720044) (by decide)

def r503 : List (ℕ × ℕ) := [(524286,27772359)]
theorem b503 : Good 263715858 r503 := certifyBlock 263715858 524286 24301 27720044 r503 (by decide) e502 (by decide +kernel)
theorem e503 : F 264240144 = 27772359 := b503 (524286,27772359) (by decide)

def r504 : List (ℕ × ℕ) := [(524286,27824498)]
theorem b504 : Good 264240144 r504 := certifyBlock 264240144 524286 24301 27772359 r504 (by decide) e503 (by decide +kernel)
theorem e504 : F 264764430 = 27824498 := b504 (524286,27824498) (by decide)

def r505 : List (ℕ × ℕ) := [(392799,27863723),(524286,27876806)]
theorem b505 : Good 264764430 r505 := certifyBlock 264764430 524286 24301 27824498 r505 (by decide) e504 (by decide +kernel)
theorem e505 : F 265288716 = 27876806 := b505 (524286,27876806) (by decide)

def r506 : List (ℕ × ℕ) := [(524286,27928876)]
theorem b506 : Good 265288716 r506 := certifyBlock 265288716 524286 24301 27876806 r506 (by decide) e505 (by decide +kernel)
theorem e506 : F 265813002 = 27928876 := b506 (524286,27928876) (by decide)

def r507 : List (ℕ × ℕ) := [(524286,27981043)]
theorem b507 : Good 265813002 r507 := certifyBlock 265813002 524286 24301 27928876 r507 (by decide) e506 (by decide +kernel)
theorem e507 : F 266337288 = 27981043 := b507 (524286,27981043) (by decide)

def r508 : List (ℕ × ℕ) := [(520052,28032802),(524286,28033198)]
theorem b508 : Good 266337288 r508 := certifyBlock 266337288 524286 24301 27981043 r508 (by decide) e507 (by decide +kernel)
theorem e508 : F 266861574 = 28033198 := b508 (524286,28033198) (by decide)

def r509 : List (ℕ × ℕ) := [(524286,28085393)]
theorem b509 : Good 266861574 r509 := certifyBlock 266861574 524286 24301 28033198 r509 (by decide) e508 (by decide +kernel)
theorem e509 : F 267385860 = 28085393 := b509 (524286,28085393) (by decide)

def r510 : List (ℕ × ℕ) := [(524286,28137686)]
theorem b510 : Good 267385860 r510 := certifyBlock 267385860 524286 24301 28085393 r510 (by decide) e509 (by decide +kernel)
theorem e510 : F 267910146 = 28137686 := b510 (524286,28137686) (by decide)

def r511 : List (ℕ × ℕ) := [(524286,28189951)]
theorem b511 : Good 267910146 r511 := certifyBlock 267910146 524286 24301 28137686 r511 (by decide) e510 (by decide +kernel)
theorem e511 : F 268434432 = 28189951 := b511 (524286,28189951) (by decide)

def r512 : List (ℕ × ℕ) := [(29158,28192873),(524286,28242150)]
theorem b512 : Good 268434432 r512 := certifyBlock 268434432 524286 24301 28189951 r512 (by decide) e511 (by decide +kernel)
theorem e512 : F 268958718 = 28242150 := b512 (524286,28242150) (by decide)

def r513 : List (ℕ × ℕ) := [(524286,28294194)]
theorem b513 : Good 268958718 r513 := certifyBlock 268958718 524286 24301 28242150 r513 (by decide) e512 (by decide +kernel)
theorem e513 : F 269483004 = 28294194 := b513 (524286,28294194) (by decide)

def r514 : List (ℕ × ℕ) := [(501261,28344140),(524286,28346385)]
theorem b514 : Good 269483004 r514 := certifyBlock 269483004 524286 24301 28294194 r514 (by decide) e513 (by decide +kernel)
theorem e514 : F 270007290 = 28346385 := b514 (524286,28346385) (by decide)

def r515 : List (ℕ × ℕ) := [(524286,28398589)]
theorem b515 : Good 270007290 r515 := certifyBlock 270007290 524286 24301 28346385 r515 (by decide) e514 (by decide +kernel)
theorem e515 : F 270531576 = 28398589 := b515 (524286,28398589) (by decide)

def r516 : List (ℕ × ℕ) := [(524286,28450592)]
theorem b516 : Good 270531576 r516 := certifyBlock 270531576 524286 24301 28398589 r516 (by decide) e515 (by decide +kernel)
theorem e516 : F 271055862 = 28450592 := b516 (524286,28450592) (by decide)

def r517 : List (ℕ × ℕ) := [(365439,28486880),(524286,28502671)]
theorem b517 : Good 271055862 r517 := certifyBlock 271055862 524286 24301 28450592 r517 (by decide) e516 (by decide +kernel)
theorem e517 : F 271580148 = 28502671 := b517 (524286,28502671) (by decide)

def r518 : List (ℕ × ℕ) := [(524286,28554706)]
theorem b518 : Good 271580148 r518 := certifyBlock 271580148 524286 24301 28502671 r518 (by decide) e517 (by decide +kernel)
theorem e518 : F 272104434 = 28554706 := b518 (524286,28554706) (by decide)

def r519 : List (ℕ × ℕ) := [(524286,28606778)]
theorem b519 : Good 272104434 r519 := certifyBlock 272104434 524286 24301 28554706 r519 (by decide) e518 (by decide +kernel)
theorem e519 : F 272628720 = 28606778 := b519 (524286,28606778) (by decide)

def r520 : List (ℕ × ℕ) := [(148611,28621503),(524286,28658896)]
theorem b520 : Good 272628720 r520 := certifyBlock 272628720 524286 24301 28606778 r520 (by decide) e519 (by decide +kernel)
theorem e520 : F 273153006 = 28658896 := b520 (524286,28658896) (by decide)

def r521 : List (ℕ × ℕ) := [(524286,28711089)]
theorem b521 : Good 273153006 r521 := certifyBlock 273153006 524286 24301 28658896 r521 (by decide) e520 (by decide +kernel)
theorem e521 : F 273677292 = 28711089 := b521 (524286,28711089) (by decide)

def r522 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244)]
theorem b522 : Good 273677292 r522 := certifyBlock 273677292 524286 24301 28711089 r522 (by decide) e521 (by decide +kernel)
theorem e522 : F 274201578 = 28763244 := b522 (524286,28763244) (by decide)

def r523 : List (ℕ × ℕ) := [(524286,28815351)]
theorem b523 : Good 274201578 r523 := certifyBlock 274201578 524286 24301 28763244 r523 (by decide) e522 (by decide +kernel)
theorem e523 : F 274725864 = 28815351 := b523 (524286,28815351) (by decide)

def r524 : List (ℕ × ℕ) := [(524286,28867608)]
theorem b524 : Good 274725864 r524 := certifyBlock 274725864 524286 24301 28815351 r524 (by decide) e523 (by decide +kernel)
theorem e524 : F 275250150 = 28867608 := b524 (524286,28867608) (by decide)

def r525 : List (ℕ × ℕ) := [(15355,28869152),(524286,28919775)]
theorem b525 : Good 275250150 r525 := certifyBlock 275250150 524286 24301 28867608 r525 (by decide) e524 (by decide +kernel)
theorem e525 : F 275774436 = 28919775 := b525 (524286,28919775) (by decide)

def r526 : List (ℕ × ℕ) := [(524286,28971961)]
theorem b526 : Good 275774436 r526 := certifyBlock 275774436 524286 24301 28919775 r526 (by decide) e525 (by decide +kernel)
theorem e526 : F 276298722 = 28971961 := b526 (524286,28971961) (by decide)

def r527 : List (ℕ × ℕ) := [(110193,28982951),(524286,29024185)]
theorem b527 : Good 276298722 r527 := certifyBlock 276298722 524286 24301 28971961 r527 (by decide) e526 (by decide +kernel)
theorem e527 : F 276823008 = 29024185 := b527 (524286,29024185) (by decide)

def r528 : List (ℕ × ℕ) := [(524286,29076087)]
theorem b528 : Good 276823008 r528 := certifyBlock 276823008 524286 24301 29024185 r528 (by decide) e527 (by decide +kernel)
theorem e528 : F 277347294 = 29076087 := b528 (524286,29076087) (by decide)

def r529 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223)]
theorem b529 : Good 277347294 r529 := certifyBlock 277347294 524286 24301 29076087 r529 (by decide) e528 (by decide +kernel)
theorem e529 : F 277871580 = 29128223 := b529 (524286,29128223) (by decide)

def r530 : List (ℕ × ℕ) := [(524286,29180250)]
theorem b530 : Good 277871580 r530 := certifyBlock 277871580 524286 24301 29128223 r530 (by decide) e529 (by decide +kernel)
theorem e530 : F 278395866 = 29180250 := b530 (524286,29180250) (by decide)

def r531 : List (ℕ × ℕ) := [(113708,29191500),(524286,29232250)]
theorem b531 : Good 278395866 r531 := certifyBlock 278395866 524286 24301 29180250 r531 (by decide) e530 (by decide +kernel)
theorem e531 : F 278920152 = 29232250 := b531 (524286,29232250) (by decide)

def r532 : List (ℕ × ℕ) := [(524286,29284427)]
theorem b532 : Good 278920152 r532 := certifyBlock 278920152 524286 24301 29232250 r532 (by decide) e531 (by decide +kernel)
theorem e532 : F 279444438 = 29284427 := b532 (524286,29284427) (by decide)

def r533 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371)]
theorem b533 : Good 279444438 r533 := certifyBlock 279444438 524286 24301 29284427 r533 (by decide) e532 (by decide +kernel)
theorem e533 : F 279968724 = 29336371 := b533 (524286,29336371) (by decide)

def r534 : List (ℕ × ℕ) := [(410602,29377179),(524286,29388415)]
theorem b534 : Good 279968724 r534 := certifyBlock 279968724 524286 24301 29336371 r534 (by decide) e533 (by decide +kernel)
theorem e534 : F 280493010 = 29388415 := b534 (524286,29388415) (by decide)

def r535 : List (ℕ × ℕ) := [(524286,29440482)]
theorem b535 : Good 280493010 r535 := certifyBlock 280493010 524286 24301 29388415 r535 (by decide) e534 (by decide +kernel)
theorem e535 : F 281017296 = 29440482 := b535 (524286,29440482) (by decide)

def r536 : List (ℕ × ℕ) := [(217876,29462189),(524286,29492599)]
theorem b536 : Good 281017296 r536 := certifyBlock 281017296 524286 24301 29440482 r536 (by decide) e535 (by decide +kernel)
theorem e536 : F 281541582 = 29492599 := b536 (524286,29492599) (by decide)

def r537 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608)]
theorem b537 : Good 281541582 r537 := certifyBlock 281541582 524286 24301 29492599 r537 (by decide) e536 (by decide +kernel)
theorem e537 : F 282065868 = 29544608 := b537 (524286,29544608) (by decide)

def r538 : List (ℕ × ℕ) := [(524286,29596603)]
theorem b538 : Good 282065868 r538 := certifyBlock 282065868 524286 24301 29544608 r538 (by decide) e537 (by decide +kernel)
theorem e538 : F 282590154 = 29596603 := b538 (524286,29596603) (by decide)

def r539 : List (ℕ × ℕ) := [(213914,29617767),(524286,29648573)]
theorem b539 : Good 282590154 r539 := certifyBlock 282590154 524286 24301 29596603 r539 (by decide) e538 (by decide +kernel)
theorem e539 : F 283114440 = 29648573 := b539 (524286,29648573) (by decide)

def r540 : List (ℕ × ℕ) := [(406318,29688920),(524286,29700569)]
theorem b540 : Good 283114440 r540 := certifyBlock 283114440 524286 24301 29648573 r540 (by decide) e539 (by decide +kernel)
theorem e540 : F 283638726 = 29700569 := b540 (524286,29700569) (by decide)

def r541 : List (ℕ × ℕ) := [(524286,29752695)]
theorem b541 : Good 283638726 r541 := certifyBlock 283638726 524286 24301 29700569 r541 (by decide) e540 (by decide +kernel)
theorem e541 : F 284163012 = 29752695 := b541 (524286,29752695) (by decide)

def r542 : List (ℕ × ℕ) := [(33699,29755993),(524286,29804652)]
theorem b542 : Good 284163012 r542 := certifyBlock 284163012 524286 24301 29752695 r542 (by decide) e541 (by decide +kernel)
theorem e542 : F 284687298 = 29804652 := b542 (524286,29804652) (by decide)

def r543 : List (ℕ × ℕ) := [(146607,29819218),(524286,29856593)]
theorem b543 : Good 284687298 r543 := certifyBlock 284687298 524286 24301 29804652 r543 (by decide) e542 (by decide +kernel)
theorem e543 : F 285211584 = 29856593 := b543 (524286,29856593) (by decide)

def r544 : List (ℕ × ℕ) := [(222958,29878629),(524286,29908507)]
theorem b544 : Good 285211584 r544 := certifyBlock 285211584 524286 24301 29856593 r544 (by decide) e543 (by decide +kernel)
theorem e544 : F 285735870 = 29908507 := b544 (524286,29908507) (by decide)

def r545 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594)]
theorem b545 : Good 285735870 r545 := certifyBlock 285735870 524286 24301 29908507 r545 (by decide) e544 (by decide +kernel)
theorem e545 : F 286260156 = 29960594 := b545 (524286,29960594) (by decide)

def r546 : List (ℕ × ℕ) := [(270544,29987462),(524286,30012683)]
theorem b546 : Good 286260156 r546 := certifyBlock 286260156 524286 24301 29960594 r546 (by decide) e545 (by decide +kernel)
theorem e546 : F 286784442 = 30012683 := b546 (524286,30012683) (by decide)

def r547 : List (ℕ × ℕ) := [(248418,30037296),(524286,30064507)]
theorem b547 : Good 286784442 r547 := certifyBlock 286784442 524286 24301 30012683 r547 (by decide) e546 (by decide +kernel)
theorem e547 : F 287308728 = 30064507 := b547 (524286,30064507) (by decide)

def r548 : List (ℕ × ℕ) := [(197555,30084238),(524286,30116570)]
theorem b548 : Good 287308728 r548 := certifyBlock 287308728 524286 24301 30064507 r548 (by decide) e547 (by decide +kernel)
theorem e548 : F 287833014 = 30116570 := b548 (524286,30116570) (by decide)

def r549 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588)]
theorem b549 : Good 287833014 r549 := certifyBlock 287833014 524286 24301 30116570 r549 (by decide) e548 (by decide +kernel)
theorem e549 : F 288357300 = 30168588 := b549 (524286,30168588) (by decide)

def r550 : List (ℕ × ℕ) := [(14310,30170060),(410241,30209289),(524286,30220607)]
theorem b550 : Good 288357300 r550 := certifyBlock 288357300 524286 24301 30168588 r550 (by decide) e549 (by decide +kernel)
theorem e550 : F 288881586 = 30220607 := b550 (524286,30220607) (by decide)

def r551 : List (ℕ × ℕ) := [(258631,30246151),(524286,30272457)]
theorem b551 : Good 288881586 r551 := certifyBlock 288881586 524286 24301 30220607 r551 (by decide) e550 (by decide +kernel)
theorem e551 : F 289405872 = 30272457 := b551 (524286,30272457) (by decide)

def r552 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533)]
theorem b552 : Good 289405872 r552 := certifyBlock 289405872 524286 24301 30272457 r552 (by decide) e551 (by decide +kernel)
theorem e552 : F 289930158 = 30324533 := b552 (524286,30324533) (by decide)

def r553 : List (ℕ × ℕ) := [(201498,30344458),(494164,30373577),(524286,30376530)]
theorem b553 : Good 289930158 r553 := certifyBlock 289930158 524286 24301 30324533 r553 (by decide) e552 (by decide +kernel)
theorem e553 : F 290454444 = 30376530 := b553 (524286,30376530) (by decide)

def r554 : List (ℕ × ℕ) := [(246509,30400808),(505203,30426533),(524286,30428397)]
theorem b554 : Good 290454444 r554 := certifyBlock 290454444 524286 24301 30376530 r554 (by decide) e553 (by decide +kernel)
theorem e554 : F 290978730 = 30428397 := b554 (524286,30428397) (by decide)

def r555 : List (ℕ × ℕ) := [(225305,30450764),(455499,30473651),(524286,30480538)]
theorem b555 : Good 290978730 r555 := certifyBlock 290978730 524286 24301 30428397 r555 (by decide) e554 (by decide +kernel)
theorem e555 : F 291503016 = 30480538 := b555 (524286,30480538) (by decide)

def r556 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532)]
theorem b556 : Good 291503016 r556 := certifyBlock 291503016 524286 24301 30480538 r556 (by decide) e555 (by decide +kernel)
theorem e556 : F 292027302 = 30532532 := b556 (524286,30532532) (by decide)

def r557 : List (ℕ × ℕ) := [(23297,30534789),(205165,30552692),(375243,30569641),(524286,30584309)]
theorem b557 : Good 292027302 r557 := certifyBlock 292027302 524286 24301 30532532 r557 (by decide) e556 (by decide +kernel)
theorem e557 : F 292551588 = 30584309 := b557 (524286,30584309) (by decide)

def r558 : List (ℕ × ℕ) := [(11973,30585472),(162367,30600338),(303594,30614459),(437744,30627635),(524286,30636080)]
theorem b558 : Good 292551588 r558 := certifyBlock 292551588 524286 24301 30584309 r558 (by decide) e557 (by decide +kernel)
theorem e558 : F 293075874 = 30636080 := b558 (524286,30636080) (by decide)

def r559 : List (ℕ × ℕ) := [(38630,30639952),(155641,30651541),(265737,30662563),(370446,30672916),(468799,30682621),(524286,30688095)]
theorem b559 : Good 293075874 r559 := certifyBlock 293075874 524286 24301 30636080 r559 (by decide) e558 (by decide +kernel)
theorem e559 : F 293600160 = 30688095 := b559 (524286,30688095) (by decide)

def r560 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869)]
theorem b560 : Good 293600160 r560 := certifyBlock 293600160 524286 24301 30688095 r560 (by decide) e559 (by decide +kernel)
theorem e560 : F 294124446 = 30739869 := b560 (524286,30739869) (by decide)

def r561 : List (ℕ × ℕ) := [(19924,30741905),(75623,30747435),(128158,30752648),(177681,30757459),(223386,30761943),(265984,30766158),(306026,30770146),(343912,30773949),(380041,30777576),(414497,30780985),(446883,30784213),(477549,30787306),(506932,30790232),(524286,30791925)]
theorem b561 : Good 294124446 r561 := certifyBlock 294124446 524286 24301 30739869 r561 (by decide) e560 (by decide +kernel)
theorem e561 : F 294648732 = 30791925 := b561 (524286,30791925) (by decide)

def r562 : List (ℕ × ℕ) := [(10443,30792989),(36635,30795543),(60898,30797979),(84040,30800282),(105918,30802430),(126324,30804443),(145448,30806373),(163783,30808150),(180664,30809827),(196596,30811413),(211663,30812913),(225913,30814314),(239222,30815656),(251971,30816904),(263827,30818117),(275351,30819267),(286276,30820373),(296783,30821418),(306710,30822405),(316087,30823330),(324874,30824219),(333320,30825029),(341015,30825819),(348520,30826565),(355607,30827305),(362637,30827977),(369021,30828604),(374977,30829180),(380449,30829727),(385646,30830248),(390595,30830743),(395298,30831214),(399772,30831663),(404038,30832052),(407733,30832414),(411172,30832777),(414621,30833101),(417699,30833411),(420644,30833703),(423418,30833979),(426040,30834225),(428377,30834460),(430609,30834682),(432718,30834903),(434818,30835115),(436832,30835311),(438694,30835503),(440518,30835675),(442152,30835832),(443643,30835981),(445059,30836122),(446398,30836263),(447738,30836393),(448973,30836511),(450094,30836613),(451063,30836705),(451937,30836797),(452811,30836891),(453704,30836982),(454568,30837074),(455442,30837164),(456297,30837253),(457143,30837339),(457960,30837416),(458691,30837490),(459394,30837569),(460145,30837645),(460867,30837718),(461560,30837789),(462235,30837847),(462786,30837908),(463365,30837959),(463850,30838002),(464258,30838046),(464676,30838092),(465113,30838130),(465474,30838168),(465835,30838202),(466158,30838231),(466434,30838254),(466652,30838277),(466871,30838300),(467089,30838319),(467270,30838342),(467488,30838361),(467669,30838375),(467802,30838390),(467944,30838408),(468115,30838422),(468248,30838439),(468410,30838453),(468543,30838470),(468704,30838485),(468847,30838503),(469018,30838522),(469198,30838535),(469322,30838544),(469407,30838552),(469483,30838559),(469550,30838567),(469626,30838580),(469749,30838589),(469835,30838598),(469920,30838602),(469958,30838605),(469987,30838608),(470015,30838610),(470034,30838611)]
theorem b562 : Good 294648732 r562 := certifyBlock 294648732 470034 24301 30791925 r562 (by decide) e561 (by decide +kernel)
theorem e562 : F 295118766 = 30838611 := b562 (470034,30838611) (by decide)

theorem q16_1 : Nat.primeCounting' 286167 = 24931 :=
  read (n := 286167) (b0 (143083,22232) (by decide)) (by decide)

theorem q16_2 : Nat.primeCounting' 685063 = 55438 :=
  read (n := 685063) (b0 (342531,52739) (by decide)) (by decide)

theorem q16_3 : Nat.primeCounting' 1173175 = 90991 :=
  read (n := 1173175) (b1 (62301,88292) (by decide)) (by decide)

theorem q16_4 : Nat.primeCounting' 1742023 = 131039 :=
  read (n := 1742023) (b1 (346725,128340) (by decide)) (by decide)

theorem q16_5 : Nat.primeCounting' 2382791 = 175121 :=
  read (n := 2382791) (b2 (142823,172422) (by decide)) (by decide)

theorem q16_6 : Nat.primeCounting' 3088103 = 222704 :=
  read (n := 3088103) (b2 (495479,220005) (by decide)) (by decide)

theorem q16_7 : Nat.primeCounting' 3849431 = 273286 :=
  read (n := 3849431) (b3 (351857,270587) (by decide)) (by decide)

theorem q16_8 : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b4 (232227,323547) (by decide)) (by decide)

theorem q16_9 : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b5 (131621,378497) (by decide)) (by decide)

theorem q16_10 : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b6 (46935,434779) (by decide)) (by decide)

theorem q16_11 : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b6 (497191,492060) (by decide)) (by decide)

theorem q16_12 : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b7 (431153,549761) (by decide)) (by decide)

theorem q16_13 : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b8 (368475,607542) (by decide)) (by decide)

theorem q16_14 : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b9 (306437,665012) (by decide)) (by decide)

theorem q16_15 : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b10 (241911,721957) (by decide)) (by decide)

theorem q16_16 : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b11 (173185,778032) (by decide)) (by decide)

theorem q16_17 : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b12 (97499,833041) (by decide)) (by decide)

theorem q16_18 : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b13 (13285,886567) (by decide)) (by decide)

theorem q16_19 : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b13 (441493,938634) (by decide)) (by decide)

theorem q16_20 : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b14 (333743,989022) (by decide)) (by decide)

theorem q16_21 : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b15 (212561,1037655) (by decide)) (by decide)

theorem q16_22 : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b16 (77339,1084455) (by decide)) (by decide)

theorem q16_23 : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b16 (451739,1129492) (by decide)) (by decide)

theorem q16_24 : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b17 (287749,1172591) (by decide)) (by decide)

theorem q16_25 : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b18 (108255,1213752) (by decide)) (by decide)

theorem q16_26 : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b18 (437543,1252941) (by decide)) (by decide)

theorem q16_27 : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b19 (226769,1290264) (by decide)) (by decide)

theorem q16_28 : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b20 (1067,1325659) (by decide)) (by decide)

theorem q16_29 : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b20 (284227,1359240) (by decide)) (by decide)

theorem q16_30 : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b21 (28589,1391148) (by decide)) (by decide)

theorem q16_31 : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b21 (283853,1421189) (by decide)) (by decide)

theorem q16_32 : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b21 (524181,1449598) (by decide)) (by decide)

theorem q16_33 : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b22 (227167,1476358) (by decide)) (by decide)

theorem q16_34 : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b22 (441247,1501549) (by decide)) (by decide)

theorem q16_35 : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b23 (118489,1525314) (by decide)) (by decide)

theorem q16_36 : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b23 (308609,1547708) (by decide)) (by decide)

theorem q16_37 : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b23 (487761,1568682) (by decide)) (by decide)

theorem q16_38 : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b24 (131267,1588241) (by decide)) (by decide)

theorem q16_39 : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b24 (287739,1606610) (by decide)) (by decide)

theorem q16_40 : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b24 (434691,1623869) (by decide)) (by decide)

theorem q16_41 : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b25 (48477,1640000) (by decide)) (by decide)

theorem q16_42 : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b25 (177525,1655191) (by decide)) (by decide)

theorem q16_43 : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b25 (299053,1669347) (by decide)) (by decide)

theorem q16_44 : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b25 (412301,1682622) (by decide)) (by decide)

theorem q16_45 : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b25 (518501,1695048) (by decide)) (by decide)

theorem q16_46 : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b26 (93623,1706648) (by decide)) (by decide)

theorem q16_47 : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b26 (186423,1717509) (by decide)) (by decide)

theorem q16_48 : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b26 (273311,1727637) (by decide)) (by decide)

theorem q16_49 : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b26 (354335,1737100) (by decide)) (by decide)

theorem q16_50 : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b26 (430039,1745897) (by decide)) (by decide)

theorem q16_51 : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b26 (500415,1754116) (by decide)) (by decide)

theorem q16_52 : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b27 (41881,1761794) (by decide)) (by decide)

theorem q16_53 : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b27 (103305,1768975) (by decide)) (by decide)

theorem q16_54 : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b27 (160753,1775674) (by decide)) (by decide)

theorem q16_55 : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b27 (214345,1781902) (by decide)) (by decide)

theorem q16_56 : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b27 (264169,1787641) (by decide)) (by decide)

theorem q16_57 : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b27 (310081,1793021) (by decide)) (by decide)

theorem q16_58 : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b27 (353121,1798005) (by decide)) (by decide)

theorem q16_59 : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b27 (392993,1802624) (by decide)) (by decide)

theorem q16_60 : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b27 (429945,1806890) (by decide)) (by decide)

theorem q16_61 : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b27 (464073,1810823) (by decide)) (by decide)

theorem q16_62 : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b27 (495537,1814541) (by decide)) (by decide)

theorem q16_63 : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b28 (995,1818058) (by decide)) (by decide)

theorem q16_64 : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b28 (29131,1821287) (by decide)) (by decide)

theorem q16_65 : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b28 (54963,1824240) (by decide)) (by decide)

theorem q16_66 : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b28 (78587,1826994) (by decide)) (by decide)

theorem q16_67 : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b28 (100619,1829558) (by decide)) (by decide)

theorem q16_68 : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b28 (121131,1831957) (by decide)) (by decide)

theorem q16_69 : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b28 (140323,1834178) (by decide)) (by decide)

theorem q16_70 : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b28 (158091,1836260) (by decide)) (by decide)

theorem q16_71 : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b28 (174747,1838208) (by decide)) (by decide)

theorem q16_72 : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b28 (190331,1840060) (by decide)) (by decide)

theorem q16_73 : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b28 (205147,1841709) (by decide)) (by decide)

theorem q16_74 : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b28 (218339,1843230) (by decide)) (by decide)

theorem q16_75 : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b28 (230507,1844631) (by decide)) (by decide)

theorem q16_76 : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b28 (241715,1845937) (by decide)) (by decide)

theorem q16_77 : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b28 (252163,1847196) (by decide)) (by decide)

theorem q16_78 : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b28 (262235,1848384) (by decide)) (by decide)

theorem q16_79 : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b28 (271739,1849502) (by decide)) (by decide)

theorem q16_80 : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b28 (280683,1850535) (by decide)) (by decide)

theorem q16_81 : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b28 (288947,1851509) (by decide)) (by decide)

theorem q16_82 : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b28 (296739,1852452) (by decide)) (by decide)

theorem q16_83 : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b28 (304283,1853313) (by decide)) (by decide)

theorem q16_84 : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b28 (311171,1854111) (by decide)) (by decide)

theorem q16_85 : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b28 (317555,1854874) (by decide)) (by decide)

theorem q16_86 : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b28 (323659,1855594) (by decide)) (by decide)

theorem q16_87 : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b28 (329419,1856283) (by decide)) (by decide)

theorem q16_88 : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b28 (334931,1856921) (by decide)) (by decide)

theorem q16_89 : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b28 (340035,1857512) (by decide)) (by decide)

theorem q16_90 : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b28 (344763,1858065) (by decide)) (by decide)

theorem q16_91 : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b28 (349187,1858572) (by decide)) (by decide)

theorem q16_92 : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b28 (353243,1859051) (by decide)) (by decide)

theorem q16_93 : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b28 (357075,1859495) (by decide)) (by decide)

theorem q16_94 : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b28 (360627,1859923) (by decide)) (by decide)

theorem q16_95 : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b28 (364051,1860346) (by decide)) (by decide)

theorem q16_96 : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b28 (367435,1860734) (by decide)) (by decide)

theorem q16_97 : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b28 (370539,1861084) (by decide)) (by decide)

theorem q16_98 : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b28 (373339,1861397) (by decide)) (by decide)

theorem q16_99 : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b28 (375843,1861685) (by decide)) (by decide)

theorem q16_100 : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b28 (378147,1861938) (by decide)) (by decide)

theorem q16_101 : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b28 (380171,1862192) (by decide)) (by decide)

theorem q16_102 : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b28 (382203,1862413) (by decide)) (by decide)

theorem q16_103 : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b28 (383971,1862629) (by decide)) (by decide)

theorem q16_104 : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b28 (385699,1862841) (by decide)) (by decide)

theorem q16_105 : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b28 (387395,1863044) (by decide)) (by decide)

theorem q16_106 : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b28 (389019,1863233) (by decide)) (by decide)

theorem q16_107 : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b28 (390531,1863400) (by decide)) (by decide)

theorem q16_108 : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b28 (391867,1863575) (by decide)) (by decide)

theorem q16_109 : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b28 (393267,1863745) (by decide)) (by decide)

theorem q16_110 : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b28 (394627,1863910) (by decide)) (by decide)

theorem q16_111 : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b28 (395947,1864054) (by decide)) (by decide)

theorem q16_112 : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b28 (397099,1864183) (by decide)) (by decide)

theorem q16_113 : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b28 (398131,1864299) (by decide)) (by decide)

theorem q16_114 : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b28 (399059,1864418) (by decide)) (by decide)

theorem q16_115 : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b28 (400011,1864521) (by decide)) (by decide)

theorem q16_116 : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b28 (400835,1864607) (by decide)) (by decide)

theorem q16_117 : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b28 (401523,1864683) (by decide)) (by decide)

theorem q16_118 : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b28 (402131,1864750) (by decide)) (by decide)

theorem q16_119 : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b28 (402667,1864806) (by decide)) (by decide)

theorem q16_120 : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b28 (403115,1864854) (by decide)) (by decide)

theorem q16_121 : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b28 (403499,1864901) (by decide)) (by decide)

theorem q16_122 : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b28 (403875,1864946) (by decide)) (by decide)

theorem q16_123 : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b28 (404235,1864985) (by decide)) (by decide)

theorem q16_124 : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b28 (404547,1865012) (by decide)) (by decide)

theorem q16_125 : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b28 (404763,1865044) (by decide)) (by decide)

theorem q16_126 : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b28 (405019,1865077) (by decide)) (by decide)

theorem q16_127 : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b28 (405283,1865108) (by decide)) (by decide)

theorem q16_128 : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b28 (405531,1865135) (by decide)) (by decide)

theorem q16_129 : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b28 (405747,1865162) (by decide)) (by decide)

theorem q16_130 : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b28 (405963,1865187) (by decide)) (by decide)

theorem q16_131 : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b28 (406163,1865215) (by decide)) (by decide)

theorem q16_132 : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b28 (406387,1865245) (by decide)) (by decide)

theorem q16_133 : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b28 (406627,1865262) (by decide)) (by decide)

theorem q16_134 : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b28 (406763,1865277) (by decide)) (by decide)

theorem q16_135 : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b28 (406883,1865295) (by decide)) (by decide)

theorem q16_136 : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b28 (407027,1865315) (by decide)) (by decide)

theorem q16_137 : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b28 (407187,1865334) (by decide)) (by decide)

theorem q16_138 : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b28 (407339,1865353) (by decide)) (by decide)

theorem q16_139 : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b28 (407491,1865367) (by decide)) (by decide)

theorem q16_140 : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b28 (407603,1865380) (by decide)) (by decide)

theorem q16_141 : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b28 (407707,1865392) (by decide)) (by decide)

theorem q16_142 : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b28 (407803,1865400) (by decide)) (by decide)

theorem q16_143 : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b28 (407867,1865408) (by decide)) (by decide)

theorem q16_144 : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b28 (407931,1865416) (by decide)) (by decide)

theorem q16_145 : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b28 (407995,1865425) (by decide)) (by decide)

theorem q16_146 : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b28 (408067,1865436) (by decide)) (by decide)

theorem q16_147 : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b28 (408155,1865443) (by decide)) (by decide)

theorem q16_148 : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b28 (408211,1865453) (by decide)) (by decide)

theorem q16_149 : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b28 (408291,1865465) (by decide)) (by decide)

theorem q16_150 : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b28 (408387,1865477) (by decide)) (by decide)

theorem q16_151 : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b28 (408483,1865484) (by decide)) (by decide)

theorem q16_152 : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b28 (408539,1865491) (by decide)) (by decide)

theorem q16_153 : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b28 (408595,1865496) (by decide)) (by decide)

theorem q16_154 : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b28 (408635,1865502) (by decide)) (by decide)

theorem q16_155 : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b28 (408683,1865506) (by decide)) (by decide)

theorem q16_156 : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b28 (408715,1865510) (by decide)) (by decide)

theorem q16_157 : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b28 (408747,1865518) (by decide)) (by decide)

theorem q16_158 : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b28 (408811,1865528) (by decide)) (by decide)

theorem q16_159 : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b28 (408891,1865537) (by decide)) (by decide)

theorem q16_160 : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b28 (408963,1865545) (by decide)) (by decide)

theorem q16_161 : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b28 (409027,1865553) (by decide)) (by decide)

theorem q16_162 : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b28 (409091,1865556) (by decide)) (by decide)

theorem q16_163 : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b28 (409115,1865558) (by decide)) (by decide)

theorem q16_164 : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b28 (409131,1865560) (by decide)) (by decide)

theorem q16_165 : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b28 (409147,1865562) (by decide)) (by decide)

theorem q16_166 : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b28 (409163,1865564) (by decide)) (by decide)

theorem q16_167 : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b28 (409179,1865566) (by decide)) (by decide)

theorem q16_168 : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b28 (409195,1865568) (by decide)) (by decide)

theorem q16_169 : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b28 (409211,1865571) (by decide)) (by decide)

theorem q16_170 : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b28 (409235,1865576) (by decide)) (by decide)

theorem q16_171 : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b28 (409275,1865581) (by decide)) (by decide)

theorem q16_172 : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b28 (409315,1865586) (by decide)) (by decide)

theorem q16_173 : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b28 (409355,1865592) (by decide)) (by decide)

theorem q16_174 : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b28 (409403,1865599) (by decide)) (by decide)

theorem q16_175 : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b28 (409459,1865605) (by decide)) (by decide)

theorem q16_176 : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b28 (409507,1865609) (by decide)) (by decide)

theorem q16_177 : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b28 (409539,1865611) (by decide)) (by decide)

theorem q16_178 : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b28 (409555,1865613) (by decide)) (by decide)

theorem q16_179 : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b28 (409571,1865616) (by decide)) (by decide)

theorem q16_180 : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b28 (409595,1865619) (by decide)) (by decide)

theorem q16_181 : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b28 (409619,1865620) (by decide)) (by decide)

theorem q16_182 : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b28 (409627,1865621) (by decide)) (by decide)

theorem q16_183 : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b28 (409635,1865622) (by decide)) (by decide)

theorem q17_1 : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 (279880,119034) (by decide)) (by decide)

theorem q17_2 : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b3 (266038,259214) (by decide)) (by decide)

theorem q17_3 : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b5 (408996,414051) (by decide)) (by decide)

theorem q17_4 : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b8 (152253,580583) (by decide)) (by decide)

theorem q17_5 : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b10 (519203,756056) (by decide)) (by decide)

theorem q17_6 : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b13 (437865,938197) (by decide)) (by decide)

theorem q17_7 : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b16 (413206,1124903) (by decide)) (by decide)

theorem q17_8 : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b19 (427349,1314108) (by decide)) (by decide)

theorem q17_9 : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b22 (462733,1504069) (by decide)) (by decide)

theorem q17_10 : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b25 (504544,1693425) (by decide)) (by decide)

theorem q17_11 : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b29 (16926,1880891) (by decide)) (by decide)

theorem q17_12 : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (b32 (37529,2065290) (by decide)) (by decide)

theorem q17_13 : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (b35 (32062,2245457) (by decide)) (by decide)

theorem q17_14 : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (b37 (514910,2421123) (by decide)) (by decide)

theorem q17_15 : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b40 (435213,2591310) (by decide)) (by decide)

theorem q17_16 : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b43 (308944,2755710) (by decide)) (by decide)

theorem q17_17 : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b46 (133486,2913717) (by decide)) (by decide)

theorem q17_18 : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (b48 (427974,3065309) (by decide)) (by decide)

theorem q17_19 : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b51 (143648,3210262) (by decide)) (by decide)

theorem q17_20 : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b53 (327176,3348545) (by decide)) (by decide)

theorem q17_21 : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b55 (454010,3480088) (by decide)) (by decide)

theorem q17_22 : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b57 (523553,3604998) (by decide)) (by decide)

theorem q17_23 : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b60 (12430,3723234) (by decide)) (by decide)

theorem q17_24 : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b61 (493150,3835033) (by decide)) (by decide)

theorem q17_25 : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b63 (394870,3940713) (by decide)) (by decide)

theorem q17_26 : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b65 (244578,4040390) (by decide)) (by decide)

theorem q17_27 : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b67 (43260,4134242) (by decide)) (by decide)

theorem q17_28 : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b68 (316716,4222496) (by decide)) (by decide)

theorem q17_29 : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b70 (18303,4305404) (by decide)) (by decide)

theorem q17_30 : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b71 (198735,4383125) (by decide)) (by decide)

theorem q17_31 : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b72 (335078,4456111) (by decide)) (by decide)

theorem q17_32 : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b73 (431173,4524314) (by decide)) (by decide)

theorem q17_33 : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b74 (486612,4587988) (by decide)) (by decide)

theorem q17_34 : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b75 (503555,4647520) (by decide)) (by decide)

theorem q17_35 : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b76 (485291,4703080) (by decide)) (by decide)

theorem q17_36 : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b77 (433265,4755110) (by decide)) (by decide)

theorem q17_37 : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b78 (351234,4803602) (by decide)) (by decide)

theorem q17_38 : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b79 (239130,4848793) (by decide)) (by decide)

theorem q17_39 : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b80 (98968,4890949) (by decide)) (by decide)

theorem q17_40 : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b80 (457294,4930147) (by decide)) (by decide)

theorem q17_41 : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b81 (266191,4966595) (by decide)) (by decide)

theorem q17_42 : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b82 (51713,5000558) (by decide)) (by decide)

theorem q17_43 : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b82 (340398,5032102) (by decide)) (by decide)

theorem q17_44 : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b83 (84236,5061419) (by decide)) (by decide)

theorem q17_45 : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b83 (333431,5088618) (by decide)) (by decide)

theorem q17_46 : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b84 (40336,5113938) (by decide)) (by decide)

theorem q17_47 : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b84 (255556,5137403) (by decide)) (by decide)

theorem q17_48 : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b84 (455009,5159323) (by decide)) (by decide)

theorem q17_49 : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b85 (117043,5179684) (by decide)) (by decide)

theorem q17_50 : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b85 (290111,5198433) (by decide)) (by decide)

theorem q17_51 : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b85 (449478,5215792) (by decide)) (by decide)

theorem q17_52 : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b86 (72743,5231992) (by decide)) (by decide)

theorem q17_53 : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b86 (210443,5247020) (by decide)) (by decide)

theorem q17_54 : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b86 (338181,5260950) (by decide)) (by decide)

theorem q17_55 : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b86 (456586,5273893) (by decide)) (by decide)

theorem q17_56 : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b87 (42316,5286005) (by decide)) (by decide)

theorem q17_57 : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b87 (145268,5297154) (by decide)) (by decide)

theorem q17_58 : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b87 (240034,5307546) (by decide)) (by decide)

theorem q17_59 : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b87 (328366,5317100) (by decide)) (by decide)

theorem q17_60 : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b87 (409575,5325971) (by decide)) (by decide)

theorem q17_61 : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b87 (484979,5334206) (by decide)) (by decide)

theorem q17_62 : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b88 (30690,5341800) (by decide)) (by decide)

theorem q17_63 : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b88 (95239,5348845) (by decide)) (by decide)

theorem q17_64 : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b88 (155122,5355368) (by decide)) (by decide)

theorem q17_65 : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b88 (210567,5361437) (by decide)) (by decide)

theorem q17_66 : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b88 (262154,5367061) (by decide)) (by decide)

theorem q17_67 : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b88 (309958,5372301) (by decide)) (by decide)

theorem q17_68 : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b88 (354498,5377109) (by decide)) (by decide)

theorem q17_69 : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b88 (395366,5381494) (by decide)) (by decide)

theorem q17_70 : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b88 (432638,5385526) (by decide)) (by decide)

theorem q17_71 : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b88 (466910,5389323) (by decide)) (by decide)

theorem q17_72 : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b88 (499185,5392820) (by decide)) (by decide)

theorem q17_73 : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b89 (4623,5396054) (by decide)) (by decide)

theorem q17_74 : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b89 (32112,5399087) (by decide)) (by decide)

theorem q17_75 : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b89 (57893,5401860) (by decide)) (by decide)

theorem q17_76 : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b89 (81463,5404474) (by decide)) (by decide)

theorem q17_77 : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b89 (103682,5406883) (by decide)) (by decide)

theorem q17_78 : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b89 (124159,5409098) (by decide)) (by decide)

theorem q17_79 : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b89 (142986,5411117) (by decide)) (by decide)

theorem q17_80 : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b89 (160148,5413001) (by decide)) (by decide)

theorem q17_81 : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b89 (176162,5414740) (by decide)) (by decide)

theorem q17_82 : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b89 (190943,5416312) (by decide)) (by decide)

theorem q17_83 : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b89 (204305,5417771) (by decide)) (by decide)

theorem q17_84 : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b89 (216707,5419133) (by decide)) (by decide)

theorem q17_85 : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b89 (228284,5420373) (by decide)) (by decide)

theorem q17_86 : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b89 (238824,5421493) (by decide)) (by decide)

theorem q17_87 : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b89 (248344,5422577) (by decide)) (by decide)

theorem q17_88 : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b89 (257558,5423570) (by decide)) (by decide)

theorem q17_89 : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b89 (265998,5424487) (by decide)) (by decide)

theorem q17_90 : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b89 (273793,5425333) (by decide)) (by decide)

theorem q17_91 : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b89 (280984,5426131) (by decide)) (by decide)

theorem q17_92 : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b89 (287767,5426889) (by decide)) (by decide)

theorem q17_93 : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b89 (294210,5427596) (by decide)) (by decide)

theorem q17_94 : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b89 (300219,5428267) (by decide)) (by decide)

theorem q17_95 : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b89 (305923,5428894) (by decide)) (by decide)

theorem q17_96 : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b89 (311252,5429459) (by decide)) (by decide)

theorem q17_97 : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b89 (316055,5429963) (by decide)) (by decide)

theorem q17_98 : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b89 (320339,5430453) (by decide)) (by decide)

theorem q17_99 : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b89 (324504,5430896) (by decide)) (by decide)

theorem q17_100 : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b89 (328269,5431301) (by decide)) (by decide)

theorem q17_101 : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b89 (331712,5431668) (by decide)) (by decide)

theorem q17_102 : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b89 (334831,5432013) (by decide)) (by decide)

theorem q17_103 : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b89 (337764,5432322) (by decide)) (by decide)

theorem q17_104 : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b89 (340390,5432622) (by decide)) (by decide)

theorem q17_105 : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b89 (342940,5432898) (by decide)) (by decide)

theorem q17_106 : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b89 (345286,5433138) (by decide)) (by decide)

theorem q17_107 : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b89 (347326,5433369) (by decide)) (by decide)

theorem q17_108 : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b89 (349290,5433588) (by decide)) (by decide)

theorem q17_109 : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b89 (351151,5433819) (by decide)) (by decide)

theorem q17_110 : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b89 (353115,5434045) (by decide)) (by decide)

theorem q17_111 : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b89 (355036,5434256) (by decide)) (by decide)

theorem q17_112 : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b89 (356829,5434460) (by decide)) (by decide)

theorem q17_113 : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b89 (358563,5434647) (by decide)) (by decide)

theorem q17_114 : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b89 (360153,5434813) (by decide)) (by decide)

theorem q17_115 : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b89 (361564,5434965) (by decide)) (by decide)

theorem q17_116 : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b89 (362856,5435111) (by decide)) (by decide)

theorem q17_117 : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b89 (364097,5435232) (by decide)) (by decide)

theorem q17_118 : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b89 (365125,5435352) (by decide)) (by decide)

theorem q17_119 : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b89 (366145,5435466) (by decide)) (by decide)

theorem q17_120 : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b89 (367114,5435576) (by decide)) (by decide)

theorem q17_121 : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b89 (368049,5435680) (by decide)) (by decide)

theorem q17_122 : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b89 (368933,5435789) (by decide)) (by decide)

theorem q17_123 : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b89 (369860,5435898) (by decide)) (by decide)

theorem q17_124 : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b89 (370786,5435997) (by decide)) (by decide)

theorem q17_125 : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b89 (371628,5436083) (by decide)) (by decide)

theorem q17_126 : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b89 (372359,5436164) (by decide)) (by decide)

theorem q17_127 : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b89 (373047,5436245) (by decide)) (by decide)

theorem q17_128 : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b89 (373736,5436326) (by decide)) (by decide)

theorem q17_129 : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b89 (374424,5436398) (by decide)) (by decide)

theorem q17_130 : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b89 (375036,5436456) (by decide)) (by decide)

theorem q17_131 : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b89 (375529,5436518) (by decide)) (by decide)

theorem q17_132 : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b89 (376056,5436577) (by decide)) (by decide)

theorem q17_133 : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b89 (376558,5436622) (by decide)) (by decide)

theorem q17_134 : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b89 (376940,5436664) (by decide)) (by decide)

theorem q17_135 : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b89 (377297,5436713) (by decide)) (by decide)

theorem q17_136 : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b89 (377714,5436762) (by decide)) (by decide)

theorem q17_137 : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b89 (378130,5436803) (by decide)) (by decide)

theorem q17_138 : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b89 (378479,5436837) (by decide)) (by decide)

theorem q17_139 : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b89 (378768,5436869) (by decide)) (by decide)

theorem q17_140 : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b89 (379040,5436906) (by decide)) (by decide)

theorem q17_141 : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b89 (379354,5436943) (by decide)) (by decide)

theorem q17_142 : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b89 (379669,5436972) (by decide)) (by decide)

theorem q17_143 : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b89 (379915,5436997) (by decide)) (by decide)

theorem q17_144 : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b89 (380128,5437020) (by decide)) (by decide)

theorem q17_145 : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b89 (380323,5437034) (by decide)) (by decide)

theorem q17_146 : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b89 (380442,5437047) (by decide)) (by decide)

theorem q17_147 : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b89 (380553,5437058) (by decide)) (by decide)

theorem q17_148 : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b89 (380646,5437067) (by decide)) (by decide)

theorem q17_149 : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b89 (380723,5437078) (by decide)) (by decide)

theorem q17_150 : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b89 (380816,5437085) (by decide)) (by decide)

theorem q17_151 : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b89 (380876,5437089) (by decide)) (by decide)

theorem q17_152 : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b89 (380910,5437092) (by decide)) (by decide)

theorem q17_153 : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b89 (380935,5437094) (by decide)) (by decide)

theorem q17_154 : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b89 (380952,5437096) (by decide)) (by decide)

theorem q17_155 : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b89 (380969,5437097) (by decide)) (by decide)

theorem q17_156 : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b89 (380978,5437099) (by decide)) (by decide)

theorem q17_157 : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b89 (380995,5437102) (by decide)) (by decide)

theorem q17_158 : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b89 (381020,5437106) (by decide)) (by decide)

theorem q17_159 : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b89 (381054,5437108) (by decide)) (by decide)

theorem q17_160 : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b89 (381071,5437110) (by decide)) (by decide)

theorem q17_161 : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b89 (381088,5437115) (by decide)) (by decide)

theorem q17_162 : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b89 (381131,5437119) (by decide)) (by decide)

theorem q17_163 : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b89 (381165,5437122) (by decide)) (by decide)

theorem q17_164 : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b89 (381190,5437123) (by decide)) (by decide)

theorem q17_165 : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b89 (381199,5437125) (by decide)) (by decide)

theorem q17_166 : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b89 (381216,5437128) (by decide)) (by decide)

theorem q17_167 : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b89 (381241,5437129) (by decide)) (by decide)

theorem q17_168 : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b89 (381250,5437130) (by decide)) (by decide)

theorem q17_169 : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b89 (381258,5437131) (by decide)) (by decide)

theorem q18_1 : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 (416676,209459) (by decide)) (by decide)

theorem q18_2 : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b6 (228954,457971) (by decide)) (by decide)

theorem q18_3 : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b10 (368418,737558) (by decide)) (by decide)

theorem q18_4 : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b15 (263271,1043763) (by decide)) (by decide)

theorem q18_5 : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b20 (397686,1372714) (by decide)) (by decide)

theorem q18_6 : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b26 (212529,1720515) (by decide)) (by decide)

theorem q18_7 : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b32 (197022,2083732) (by decide)) (by decide)

theorem q18_8 : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b38 (320259,2458763) (by decide)) (by decide)

theorem q18_9 : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b45 (25536,2842361) (by decide)) (by decide)

theorem q18_10 : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b51 (332202,3231448) (by decide)) (by decide)

theorem q18_11 : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b58 (163983,3623389) (by decide)) (by decide)

theorem q18_12 : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b65 (21450,4015700) (by decide)) (by decide)

theorem q18_13 : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b71 (406533,4406072) (by decide)) (by decide)

theorem q18_14 : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b78 (249879,4792474) (by decide)) (by decide)

theorem q18_15 : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b85 (57495,5173194) (by decide)) (by decide)

theorem q18_16 : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b91 (338259,5546699) (by decide)) (by decide)

theorem q18_17 : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (b98 (29802,5911813) (by decide)) (by decide)

theorem q18_18 : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (b104 (170112,6267631) (by decide)) (by decide)

theorem q18_19 : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (b110 (226758,6612841) (by decide)) (by decide)

theorem q18_20 : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (b116 (187932,6946893) (by decide)) (by decide)

theorem q18_21 : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (b122 (48684,7269584) (by decide)) (by decide)

theorem q18_22 : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b127 (331473,7580265) (by decide)) (by decide)

theorem q18_23 : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (b132 (506172,7878721) (by decide)) (by decide)

theorem q18_24 : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (b138 (46560,8165104) (by decide)) (by decide)

theorem q18_25 : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (b143 (2577,8439145) (by decide)) (by decide)

theorem q18_26 : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (b147 (371802,8700695) (by decide)) (by decide)

theorem q18_27 : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (b152 (104322,8950090) (by decide)) (by decide)

theorem q18_28 : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b156 (251733,9187710) (by decide)) (by decide)

theorem q18_29 : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (b160 (293169,9413625) (by decide)) (by decide)

theorem q18_30 : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (b164 (229260,9628379) (by decide)) (by decide)

theorem q18_31 : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (b168 (64902,9832119) (by decide)) (by decide)

theorem q18_32 : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (b171 (325704,10025401) (by decide)) (by decide)

theorem q18_33 : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (b174 (492384,10207845) (by decide)) (by decide)

theorem q18_34 : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (b178 (37236,10380687) (by decide)) (by decide)

theorem q18_35 : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (b181 (19956,10543867) (by decide)) (by decide)

theorem q18_36 : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b183 (440004,10697708) (by decide)) (by decide)

theorem q18_37 : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (b186 (251715,10842942) (by decide)) (by decide)

theorem q18_38 : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (b188 (510249,10979465) (by decide)) (by decide)

theorem q18_39 : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b191 (166098,11108192) (by decide)) (by decide)

theorem q18_40 : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b193 (276069,11229265) (by decide)) (by decide)

theorem q18_41 : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b195 (317154,11343268) (by decide)) (by decide)

theorem q18_42 : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b197 (294609,11450429) (by decide)) (by decide)

theorem q18_43 : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b199 (210486,11551059) (by decide)) (by decide)

theorem q18_44 : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b201 (67584,11645656) (by decide)) (by decide)

theorem q18_45 : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b202 (394671,11734473) (by decide)) (by decide)

theorem q18_46 : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b204 (145452,11817720) (by decide)) (by decide)

theorem q18_47 : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b205 (370389,11895976) (by decide)) (by decide)

theorem q18_48 : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b207 (26121,11969229) (by decide)) (by decide)

theorem q18_49 : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b208 (161112,12037912) (by decide)) (by decide)

theorem q18_50 : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b209 (254973,12102240) (by decide)) (by decide)

theorem q18_51 : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b210 (309639,12162341) (by decide)) (by decide)

theorem q18_52 : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b211 (326262,12218713) (by decide)) (by decide)

theorem q18_53 : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b212 (309324,12271577) (by decide)) (by decide)

theorem q18_54 : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b213 (260814,12321251) (by decide)) (by decide)

theorem q18_55 : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b214 (183594,12367753) (by decide)) (by decide)

theorem q18_56 : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b215 (77826,12411160) (by decide)) (by decide)

theorem q18_57 : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b215 (468489,12451815) (by decide)) (by decide)

theorem q18_58 : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b216 (310098,12489902) (by decide)) (by decide)

theorem q18_59 : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b217 (128595,12525394) (by decide)) (by decide)

theorem q18_60 : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b217 (448023,12558576) (by decide)) (by decide)

theorem q18_61 : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b218 (222375,12589712) (by decide)) (by decide)

theorem q18_62 : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b218 (502599,12618707) (by decide)) (by decide)

theorem q18_63 : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b219 (239268,12645916) (by decide)) (by decide)

theorem q18_64 : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b219 (484149,12671346) (by decide)) (by decide)

theorem q18_65 : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b220 (188733,12695173) (by decide)) (by decide)

theorem q18_66 : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b220 (403176,12717528) (by decide)) (by decide)

theorem q18_67 : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b221 (80085,12738372) (by decide)) (by decide)

theorem q18_68 : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b221 (267681,12757818) (by decide)) (by decide)

theorem q18_69 : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b221 (442695,12775908) (by decide)) (by decide)

theorem q18_70 : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b222 (81219,12792900) (by decide)) (by decide)

theorem q18_71 : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b222 (234147,12808652) (by decide)) (by decide)

theorem q18_72 : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b222 (375915,12823288) (by decide)) (by decide)

theorem q18_73 : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b222 (507639,12836950) (by decide)) (by decide)

theorem q18_74 : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b223 (106311,12849594) (by decide)) (by decide)

theorem q18_75 : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b223 (220107,12861441) (by decide)) (by decide)

theorem q18_76 : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b223 (326730,12872459) (by decide)) (by decide)

theorem q18_77 : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b223 (425892,12882748) (by decide)) (by decide)

theorem q18_78 : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b223 (518493,12892531) (by decide)) (by decide)

theorem q18_79 : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b224 (82254,12901647) (by decide)) (by decide)

theorem q18_80 : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b224 (164298,12910144) (by decide)) (by decide)

theorem q18_81 : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b224 (240771,12918171) (by decide)) (by decide)

theorem q18_82 : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b224 (313014,12925629) (by decide)) (by decide)

theorem q18_83 : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b224 (380136,12932640) (by decide)) (by decide)

theorem q18_84 : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b224 (443235,12939105) (by decide)) (by decide)

theorem q18_85 : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b224 (501420,12945127) (by decide)) (by decide)

theorem q18_86 : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b225 (31332,12950743) (by decide)) (by decide)

theorem q18_87 : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b225 (81876,12956017) (by decide)) (by decide)

theorem q18_88 : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b225 (129342,12960997) (by decide)) (by decide)

theorem q18_89 : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b225 (174162,12965640) (by decide)) (by decide)

theorem q18_90 : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b225 (215949,12969986) (by decide)) (by decide)

theorem q18_91 : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b225 (255063,12974005) (by decide)) (by decide)

theorem q18_92 : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b225 (291234,12977712) (by decide)) (by decide)

theorem q18_93 : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b225 (324597,12981233) (by decide)) (by decide)

theorem q18_94 : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b225 (356286,12984525) (by decide)) (by decide)

theorem q18_95 : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b225 (385914,12987561) (by decide)) (by decide)

theorem q18_96 : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b225 (413238,12990385) (by decide)) (by decide)

theorem q18_97 : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b225 (438654,12993045) (by decide)) (by decide)

theorem q18_98 : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b225 (462594,12995564) (by decide)) (by decide)

theorem q18_99 : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b225 (485265,12997910) (by decide)) (by decide)

theorem q18_100 : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b225 (506379,13000114) (by decide)) (by decide)

theorem q18_101 : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b226 (1929,13002228) (by decide)) (by decide)

theorem q18_102 : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b226 (20955,13004187) (by decide)) (by decide)

theorem q18_103 : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b226 (38586,13006038) (by decide)) (by decide)

theorem q18_104 : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b226 (55245,13007743) (by decide)) (by decide)

theorem q18_105 : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b226 (70590,13009324) (by decide)) (by decide)

theorem q18_106 : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b226 (84819,13010826) (by decide)) (by decide)

theorem q18_107 : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b226 (98337,13012229) (by decide)) (by decide)

theorem q18_108 : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b226 (110964,13013550) (by decide)) (by decide)

theorem q18_109 : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b226 (122853,13014794) (by decide)) (by decide)

theorem q18_110 : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b226 (134049,13015973) (by decide)) (by decide)

theorem q18_111 : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b226 (144660,13017052) (by decide)) (by decide)

theorem q18_112 : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b226 (154371,13018055) (by decide)) (by decide)

theorem q18_113 : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b226 (163398,13018986) (by decide)) (by decide)

theorem q18_114 : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b226 (171777,13019852) (by decide)) (by decide)

theorem q18_115 : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b226 (179571,13020660) (by decide)) (by decide)

theorem q18_116 : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b226 (186843,13021426) (by decide)) (by decide)

theorem q18_117 : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b226 (193737,13022157) (by decide)) (by decide)

theorem q18_118 : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b226 (200316,13022798) (by decide)) (by decide)

theorem q18_119 : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b226 (206085,13023405) (by decide)) (by decide)

theorem q18_120 : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b226 (211548,13023981) (by decide)) (by decide)

theorem q18_121 : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b226 (216732,13024540) (by decide)) (by decide)

theorem q18_122 : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b226 (221763,13025054) (by decide)) (by decide)

theorem q18_123 : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b226 (226389,13025530) (by decide)) (by decide)

theorem q18_124 : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b226 (230673,13025983) (by decide)) (by decide)

theorem q18_125 : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b226 (234750,13026387) (by decide)) (by decide)

theorem q18_126 : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b226 (238386,13026755) (by decide)) (by decide)

theorem q18_127 : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b226 (241698,13027102) (by decide)) (by decide)

theorem q18_128 : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b226 (244821,13027418) (by decide)) (by decide)

theorem q18_129 : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b226 (247665,13027717) (by decide)) (by decide)

theorem q18_130 : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b226 (250356,13027996) (by decide)) (by decide)

theorem q18_131 : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b226 (252867,13028239) (by decide)) (by decide)

theorem q18_132 : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b226 (255054,13028475) (by decide)) (by decide)

theorem q18_133 : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b226 (257178,13028711) (by decide)) (by decide)

theorem q18_134 : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b226 (259302,13028928) (by decide)) (by decide)

theorem q18_135 : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b226 (261255,13029120) (by decide)) (by decide)

theorem q18_136 : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b226 (262983,13029301) (by decide)) (by decide)

theorem q18_137 : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b226 (264612,13029470) (by decide)) (by decide)

theorem q18_138 : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b226 (266133,13029635) (by decide)) (by decide)

theorem q18_139 : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b226 (267618,13029785) (by decide)) (by decide)

theorem q18_140 : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b226 (268968,13029936) (by decide)) (by decide)

theorem q18_141 : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b226 (270327,13030083) (by decide)) (by decide)

theorem q18_142 : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b226 (271650,13030227) (by decide)) (by decide)

theorem q18_143 : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b226 (272946,13030361) (by decide)) (by decide)

theorem q18_144 : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b226 (274152,13030480) (by decide)) (by decide)

theorem q18_145 : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b226 (275223,13030590) (by decide)) (by decide)

theorem q18_146 : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b226 (276213,13030694) (by decide)) (by decide)

theorem q18_147 : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b226 (277149,13030799) (by decide)) (by decide)

theorem q18_148 : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b226 (278094,13030897) (by decide)) (by decide)

theorem q18_149 : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b226 (278976,13030995) (by decide)) (by decide)

theorem q18_150 : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b226 (279858,13031086) (by decide)) (by decide)

theorem q18_151 : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b226 (280677,13031172) (by decide)) (by decide)

theorem q18_152 : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b226 (281451,13031263) (by decide)) (by decide)

theorem q18_153 : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b226 (282270,13031351) (by decide)) (by decide)

theorem q18_154 : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b226 (283062,13031437) (by decide)) (by decide)

theorem q18_155 : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b226 (283836,13031518) (by decide)) (by decide)

theorem q18_156 : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b226 (284565,13031585) (by decide)) (by decide)

theorem q18_157 : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b226 (285168,13031655) (by decide)) (by decide)

theorem q18_158 : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b226 (285798,13031721) (by decide)) (by decide)

theorem q18_159 : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b226 (286392,13031783) (by decide)) (by decide)

theorem q18_160 : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b226 (286950,13031844) (by decide)) (by decide)

theorem q18_161 : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b226 (287499,13031900) (by decide)) (by decide)

theorem q18_162 : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b226 (288003,13031958) (by decide)) (by decide)

theorem q18_163 : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b226 (288525,13032012) (by decide)) (by decide)

theorem q18_164 : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b226 (289011,13032058) (by decide)) (by decide)

theorem q18_165 : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b226 (289425,13032100) (by decide)) (by decide)

theorem q18_166 : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b226 (289803,13032127) (by decide)) (by decide)

theorem q18_167 : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b226 (290046,13032152) (by decide)) (by decide)

theorem q18_168 : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b226 (290271,13032182) (by decide)) (by decide)

theorem q18_169 : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b226 (290541,13032204) (by decide)) (by decide)

theorem q18_170 : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b226 (290739,13032220) (by decide)) (by decide)

theorem q18_171 : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b226 (290883,13032234) (by decide)) (by decide)

theorem q18_172 : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b226 (291009,13032248) (by decide)) (by decide)

theorem q18_173 : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b226 (291135,13032260) (by decide)) (by decide)

theorem q18_174 : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b226 (291243,13032270) (by decide)) (by decide)

theorem q18_175 : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b226 (291333,13032276) (by decide)) (by decide)

theorem q18_176 : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b226 (291387,13032280) (by decide)) (by decide)

theorem q18_177 : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b226 (291423,13032283) (by decide)) (by decide)

theorem q18_178 : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b226 (291450,13032288) (by decide)) (by decide)

theorem q18_179 : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b226 (291495,13032291) (by decide)) (by decide)

theorem q18_180 : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b226 (291522,13032294) (by decide)) (by decide)

theorem q18_181 : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b226 (291549,13032298) (by decide)) (by decide)

theorem q18_182 : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b226 (291585,13032301) (by decide)) (by decide)

theorem q18_183 : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b226 (291612,13032303) (by decide)) (by decide)

theorem q18_184 : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b226 (291630,13032305) (by decide)) (by decide)

theorem q18_185 : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b226 (291648,13032307) (by decide)) (by decide)

theorem q18_186 : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b226 (291666,13032310) (by decide)) (by decide)

theorem q18_187 : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b226 (291693,13032314) (by decide)) (by decide)

theorem q18_188 : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b226 (291729,13032316) (by decide)) (by decide)

theorem q18_189 : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b226 (291747,13032318) (by decide)) (by decide)

theorem q18_190 : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b226 (291765,13032321) (by decide)) (by decide)

theorem q18_191 : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b226 (291792,13032324) (by decide)) (by decide)

theorem q18_192 : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b226 (291819,13032330) (by decide)) (by decide)

theorem q18_193 : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b226 (291873,13032333) (by decide)) (by decide)

theorem q18_194 : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b226 (291900,13032337) (by decide)) (by decide)

theorem q18_195 : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b226 (291936,13032342) (by decide)) (by decide)

theorem q18_196 : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b226 (291981,13032351) (by decide)) (by decide)

theorem q18_197 : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b226 (292062,13032361) (by decide)) (by decide)

theorem q18_198 : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b226 (292152,13032372) (by decide)) (by decide)

theorem q18_199 : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b226 (292251,13032383) (by decide)) (by decide)

theorem q18_200 : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b226 (292350,13032390) (by decide)) (by decide)

theorem q18_201 : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b226 (292413,13032397) (by decide)) (by decide)

theorem q18_202 : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b226 (292476,13032405) (by decide)) (by decide)

theorem q18_203 : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b226 (292548,13032415) (by decide)) (by decide)

theorem q18_204 : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b226 (292638,13032426) (by decide)) (by decide)

theorem q18_205 : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b226 (292737,13032439) (by decide)) (by decide)

theorem q18_206 : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b226 (292854,13032453) (by decide)) (by decide)

theorem q18_207 : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b226 (292980,13032464) (by decide)) (by decide)

theorem q18_208 : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b226 (293079,13032482) (by decide)) (by decide)

theorem q18_209 : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b226 (293241,13032504) (by decide)) (by decide)

theorem q18_210 : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b226 (293439,13032521) (by decide)) (by decide)

theorem q18_211 : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b226 (293592,13032536) (by decide)) (by decide)

theorem q18_212 : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b226 (293727,13032554) (by decide)) (by decide)

theorem q18_213 : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b226 (293889,13032572) (by decide)) (by decide)

theorem q18_214 : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b226 (294051,13032588) (by decide)) (by decide)

theorem q18_215 : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b226 (294195,13032609) (by decide)) (by decide)

theorem q18_216 : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b226 (294384,13032633) (by decide)) (by decide)

theorem q18_217 : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b226 (294600,13032664) (by decide)) (by decide)

theorem q18_218 : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b226 (294879,13032690) (by decide)) (by decide)

theorem q18_219 : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b226 (295113,13032714) (by decide)) (by decide)

theorem q18_220 : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b226 (295329,13032731) (by decide)) (by decide)

theorem q18_221 : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b226 (295482,13032746) (by decide)) (by decide)

theorem q18_222 : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b226 (295617,13032758) (by decide)) (by decide)

theorem q18_223 : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b226 (295725,13032774) (by decide)) (by decide)

theorem q18_224 : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b226 (295869,13032784) (by decide)) (by decide)

theorem q18_225 : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b226 (295959,13032799) (by decide)) (by decide)

theorem q18_226 : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b226 (296094,13032818) (by decide)) (by decide)

theorem q18_227 : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b226 (296265,13032833) (by decide)) (by decide)

theorem q18_228 : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b226 (296400,13032847) (by decide)) (by decide)

theorem q18_229 : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b226 (296526,13032867) (by decide)) (by decide)

theorem q18_230 : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b226 (296706,13032884) (by decide)) (by decide)

theorem q18_231 : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b226 (296859,13032897) (by decide)) (by decide)

theorem q18_232 : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b226 (296976,13032908) (by decide)) (by decide)

theorem q18_233 : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b226 (297075,13032915) (by decide)) (by decide)

theorem q18_234 : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b226 (297138,13032917) (by decide)) (by decide)

theorem q19_1 : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b4 (29187,297063) (by decide)) (by decide)

theorem q19_2 : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b9 (255496,658710) (by decide)) (by decide)

theorem q19_3 : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b16 (21140,1077750) (by decide)) (by decide)

theorem q19_4 : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b23 (332018,1550468) (by decide)) (by decide)

theorem q19_5 : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b32 (104265,2073026) (by decide)) (by decide)

theorem q19_6 : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b41 (349992,2641125) (by decide)) (by decide)

theorem q19_7 : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b51 (504073,3250630) (by decide)) (by decide)

theorem q19_8 : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b63 (2938,3897142) (by decide)) (by decide)

theorem q19_9 : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b74 (377656,4576011) (by decide)) (by decide)

theorem q19_10 : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b87 (11194,5282543) (by decide)) (by decide)

theorem q19_11 : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b99 (431816,6012268) (by decide)) (by decide)

theorem q19_12 : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (b113 (24199,6760431) (by decide)) (by decide)

theorem q19_13 : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (b126 (316030,7522641) (by decide)) (by decide)

theorem q19_14 : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b140 (217021,8294860) (by decide)) (by decide)

theorem q19_15 : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b154 (213097,9072581) (by decide)) (by decide)

theorem q19_16 : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b168 (261443,9852785) (by decide)) (by decide)

theorem q19_17 : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b182 (333377,10631614) (by decide)) (by decide)

theorem q19_18 : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b196 (392248,11405867) (by decide)) (by decide)

theorem q19_19 : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b210 (407648,12172628) (by decide)) (by decide)

theorem q19_20 : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b224 (351873,12929712) (by decide)) (by decide)

theorem q19_21 : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (b238 (204167,13675015) (by decide)) (by decide)

theorem q19_22 : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (b251 (468828,14406131) (by decide)) (by decide)

theorem q19_23 : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (b265 (74426,15121619) (by decide)) (by decide)

theorem q19_24 : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (b278 (55844,15819633) (by decide)) (by decide)

theorem q19_25 : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (b290 (395545,16499383) (by decide)) (by decide)

theorem q19_26 : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (b303 (37452,17159934) (by decide)) (by decide)

theorem q19_27 : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (b315 (21254,17800064) (by decide)) (by decide)

theorem q19_28 : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (b326 (335343,18419642) (by decide)) (by decide)

theorem q19_29 : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (b337 (454188,19018123) (by decide)) (by decide)

theorem q19_30 : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (b348 (372612,19595149) (by decide)) (by decide)

theorem q19_31 : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (b359 (87213,20150826) (by decide)) (by decide)

theorem q19_32 : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (b369 (123284,20685390) (by decide)) (by decide)

theorem q19_33 : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (b378 (483068,21198448) (by decide)) (by decide)

theorem q19_34 : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (b388 (114259,21690651) (by decide)) (by decide)

theorem q19_35 : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (b397 (71614,22162010) (by decide)) (by decide)

theorem q19_36 : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (b405 (355236,22613050) (by decide)) (by decide)

theorem q19_37 : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (b413 (445828,23043839) (by decide)) (by decide)

theorem q19_38 : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (b421 (344036,23455428) (by decide)) (by decide)

theorem q19_39 : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (b429 (59843,23848170) (by decide)) (by decide)

theorem q19_40 : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (b436 (120890,24222530) (by decide)) (by decide)

theorem q19_41 : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (b443 (7308,24579085) (by decide)) (by decide)

theorem q19_42 : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (b449 (248865,24918558) (by decide)) (by decide)

theorem q19_43 : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (b455 (328142,25241231) (by decide)) (by decide)

theorem q19_44 : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (b461 (247820,25548053) (by decide)) (by decide)

theorem q19_45 : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (b467 (16913,25839438) (by decide)) (by decide)

theorem q19_46 : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (b472 (163640,26116132) (by decide)) (by decide)

theorem q19_47 : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (b477 (170803,26378667) (by decide)) (by decide)

theorem q19_48 : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (b482 (43456,26627105) (by decide)) (by decide)

theorem q19_49 : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (b486 (306473,26862445) (by decide)) (by decide)

theorem q19_50 : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (b490 (445059,27085051) (by decide)) (by decide)

theorem q19_51 : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (b494 (462672,27296079) (by decide)) (by decide)

theorem q19_52 : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (b498 (370294,27495772) (by decide)) (by decide)

theorem q19_53 : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (b502 (170233,27684764) (by decide)) (by decide)

theorem q19_54 : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (b505 (392799,27863723) (by decide)) (by decide)

theorem q19_55 : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (b508 (520052,28032802) (by decide)) (by decide)

theorem q19_56 : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (b512 (29158,28192873) (by decide)) (by decide)

theorem q19_57 : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (b514 (501261,28344140) (by decide)) (by decide)

theorem q19_58 : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (b517 (365439,28486880) (by decide)) (by decide)

theorem q19_59 : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (b520 (148611,28621503) (by decide)) (by decide)

theorem q19_60 : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b522 (378958,28748793) (by decide)) (by decide)

theorem q19_61 : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b525 (15355,28869152) (by decide)) (by decide)

theorem q19_62 : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b527 (110193,28982951) (by decide)) (by decide)

theorem q19_63 : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b529 (142712,29090274) (by decide)) (by decide)

theorem q19_64 : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b531 (113708,29191500) (by decide)) (by decide)

theorem q19_65 : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b533 (26783,29287090) (by decide)) (by decide)

theorem q19_66 : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b534 (410602,29377179) (by decide)) (by decide)

theorem q19_67 : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b536 (217876,29462189) (by decide)) (by decide)

theorem q19_68 : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b537 (501185,29542326) (by decide)) (by decide)

theorem q19_69 : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b539 (213914,29617767) (by decide)) (by decide)

theorem q19_70 : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b540 (406318,29688920) (by decide)) (by decide)

theorem q19_71 : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b542 (33699,29755993) (by decide)) (by decide)

theorem q19_72 : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b543 (146607,29819218) (by decide)) (by decide)

theorem q19_73 : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b544 (222958,29878629) (by decide)) (by decide)

theorem q19_74 : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b545 (263077,29934603) (by decide)) (by decide)

theorem q19_75 : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b546 (270544,29987462) (by decide)) (by decide)

theorem q19_76 : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b547 (248418,30037296) (by decide)) (by decide)

theorem q19_77 : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b548 (197555,30084238) (by decide)) (by decide)

theorem q19_78 : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b549 (119218,30128383) (by decide)) (by decide)

theorem q19_79 : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b550 (14310,30170060) (by decide)) (by decide)

theorem q19_80 : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b550 (410241,30209289) (by decide)) (by decide)

theorem q19_81 : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b551 (258631,30246151) (by decide)) (by decide)

theorem q19_82 : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b552 (84534,30280850) (by decide)) (by decide)

theorem q19_83 : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b552 (414174,30313651) (by decide)) (by decide)

theorem q19_84 : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b553 (201498,30344458) (by decide)) (by decide)

theorem q19_85 : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b553 (494164,30373577) (by decide)) (by decide)

theorem q19_86 : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b554 (246509,30400808) (by decide)) (by decide)

theorem q19_87 : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b554 (505203,30426533) (by decide)) (by decide)

theorem q19_88 : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b555 (225305,30450764) (by decide)) (by decide)

theorem q19_89 : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b555 (455499,30473651) (by decide)) (by decide)

theorem q19_90 : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b556 (148640,30495204) (by decide)) (by decide)

theorem q19_91 : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b556 (353393,30515645) (by decide)) (by decide)

theorem q19_92 : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b557 (23297,30534789) (by decide)) (by decide)

theorem q19_93 : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b557 (205165,30552692) (by decide)) (by decide)

theorem q19_94 : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b557 (375243,30569641) (by decide)) (by decide)

theorem q19_95 : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b558 (11973,30585472) (by decide)) (by decide)

theorem q19_96 : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b558 (162367,30600338) (by decide)) (by decide)

theorem q19_97 : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b558 (303594,30614459) (by decide)) (by decide)

theorem q19_98 : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b558 (437744,30627635) (by decide)) (by decide)

theorem q19_99 : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b559 (38630,30639952) (by decide)) (by decide)

theorem q19_100 : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b559 (155641,30651541) (by decide)) (by decide)

theorem q19_101 : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b559 (265737,30662563) (by decide)) (by decide)

theorem q19_102 : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b559 (370446,30672916) (by decide)) (by decide)

theorem q19_103 : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b559 (468799,30682621) (by decide)) (by decide)

theorem q19_104 : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b560 (36711,30691698) (by decide)) (by decide)

theorem q19_105 : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b560 (122942,30700292) (by decide)) (by decide)

theorem q19_106 : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b560 (204585,30708417) (by decide)) (by decide)

theorem q19_107 : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b560 (281773,30716000) (by decide)) (by decide)

theorem q19_108 : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b560 (353811,30723159) (by decide)) (by decide)

theorem q19_109 : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b560 (421822,30729790) (by decide)) (by decide)

theorem q19_110 : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b560 (484816,30736042) (by decide)) (by decide)

theorem q19_111 : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b561 (19924,30741905) (by decide)) (by decide)

theorem q19_112 : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b561 (75623,30747435) (by decide)) (by decide)

theorem q19_113 : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b561 (128158,30752648) (by decide)) (by decide)

theorem q19_114 : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b561 (177681,30757459) (by decide)) (by decide)

theorem q19_115 : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b561 (223386,30761943) (by decide)) (by decide)

theorem q19_116 : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b561 (265984,30766158) (by decide)) (by decide)

theorem q19_117 : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b561 (306026,30770146) (by decide)) (by decide)

theorem q19_118 : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b561 (343912,30773949) (by decide)) (by decide)

theorem q19_119 : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b561 (380041,30777576) (by decide)) (by decide)

theorem q19_120 : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b561 (414497,30780985) (by decide)) (by decide)

theorem q19_121 : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b561 (446883,30784213) (by decide)) (by decide)

theorem q19_122 : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b561 (477549,30787306) (by decide)) (by decide)

theorem q19_123 : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b561 (506932,30790232) (by decide)) (by decide)

theorem q19_124 : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b562 (10443,30792989) (by decide)) (by decide)

theorem q19_125 : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b562 (36635,30795543) (by decide)) (by decide)

theorem q19_126 : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b562 (60898,30797979) (by decide)) (by decide)

theorem q19_127 : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b562 (84040,30800282) (by decide)) (by decide)

theorem q19_128 : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b562 (105918,30802430) (by decide)) (by decide)

theorem q19_129 : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b562 (126324,30804443) (by decide)) (by decide)

theorem q19_130 : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b562 (145448,30806373) (by decide)) (by decide)

theorem q19_131 : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b562 (163783,30808150) (by decide)) (by decide)

theorem q19_132 : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b562 (180664,30809827) (by decide)) (by decide)

theorem q19_133 : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b562 (196596,30811413) (by decide)) (by decide)

theorem q19_134 : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b562 (211663,30812913) (by decide)) (by decide)

theorem q19_135 : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b562 (225913,30814314) (by decide)) (by decide)

theorem q19_136 : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b562 (239222,30815656) (by decide)) (by decide)

theorem q19_137 : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b562 (251971,30816904) (by decide)) (by decide)

theorem q19_138 : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b562 (263827,30818117) (by decide)) (by decide)

theorem q19_139 : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b562 (275351,30819267) (by decide)) (by decide)

theorem q19_140 : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b562 (286276,30820373) (by decide)) (by decide)

theorem q19_141 : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b562 (296783,30821418) (by decide)) (by decide)

theorem q19_142 : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b562 (306710,30822405) (by decide)) (by decide)

theorem q19_143 : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b562 (316087,30823330) (by decide)) (by decide)

theorem q19_144 : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b562 (324874,30824219) (by decide)) (by decide)

theorem q19_145 : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b562 (333320,30825029) (by decide)) (by decide)

theorem q19_146 : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b562 (341015,30825819) (by decide)) (by decide)

theorem q19_147 : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b562 (348520,30826565) (by decide)) (by decide)

theorem q19_148 : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b562 (355607,30827305) (by decide)) (by decide)

theorem q19_149 : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b562 (362637,30827977) (by decide)) (by decide)

theorem q19_150 : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b562 (369021,30828604) (by decide)) (by decide)

theorem q19_151 : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b562 (374977,30829180) (by decide)) (by decide)

theorem q19_152 : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b562 (380449,30829727) (by decide)) (by decide)

theorem q19_153 : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b562 (385646,30830248) (by decide)) (by decide)

theorem q19_154 : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b562 (390595,30830743) (by decide)) (by decide)

theorem q19_155 : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b562 (395298,30831214) (by decide)) (by decide)

theorem q19_156 : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b562 (399772,30831663) (by decide)) (by decide)

theorem q19_157 : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b562 (404038,30832052) (by decide)) (by decide)

theorem q19_158 : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b562 (407733,30832414) (by decide)) (by decide)

theorem q19_159 : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b562 (411172,30832777) (by decide)) (by decide)

theorem q19_160 : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b562 (414621,30833101) (by decide)) (by decide)

theorem q19_161 : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b562 (417699,30833411) (by decide)) (by decide)

theorem q19_162 : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b562 (420644,30833703) (by decide)) (by decide)

theorem q19_163 : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b562 (423418,30833979) (by decide)) (by decide)

theorem q19_164 : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b562 (426040,30834225) (by decide)) (by decide)

theorem q19_165 : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b562 (428377,30834460) (by decide)) (by decide)

theorem q19_166 : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b562 (430609,30834682) (by decide)) (by decide)

theorem q19_167 : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b562 (432718,30834903) (by decide)) (by decide)

theorem q19_168 : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b562 (434818,30835115) (by decide)) (by decide)

theorem q19_169 : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b562 (436832,30835311) (by decide)) (by decide)

theorem q19_170 : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b562 (438694,30835503) (by decide)) (by decide)

theorem q19_171 : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b562 (440518,30835675) (by decide)) (by decide)

theorem q19_172 : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b562 (442152,30835832) (by decide)) (by decide)

theorem q19_173 : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b562 (443643,30835981) (by decide)) (by decide)

theorem q19_174 : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b562 (445059,30836122) (by decide)) (by decide)

theorem q19_175 : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b562 (446398,30836263) (by decide)) (by decide)

theorem q19_176 : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b562 (447738,30836393) (by decide)) (by decide)

theorem q19_177 : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b562 (448973,30836511) (by decide)) (by decide)

theorem q19_178 : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b562 (450094,30836613) (by decide)) (by decide)

theorem q19_179 : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b562 (451063,30836705) (by decide)) (by decide)

theorem q19_180 : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b562 (451937,30836797) (by decide)) (by decide)

theorem q19_181 : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b562 (452811,30836891) (by decide)) (by decide)

theorem q19_182 : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b562 (453704,30836982) (by decide)) (by decide)

theorem q19_183 : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b562 (454568,30837074) (by decide)) (by decide)

theorem q19_184 : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b562 (455442,30837164) (by decide)) (by decide)

theorem q19_185 : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b562 (456297,30837253) (by decide)) (by decide)

theorem q19_186 : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b562 (457143,30837339) (by decide)) (by decide)

theorem q19_187 : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b562 (457960,30837416) (by decide)) (by decide)

theorem q19_188 : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b562 (458691,30837490) (by decide)) (by decide)

theorem q19_189 : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b562 (459394,30837569) (by decide)) (by decide)

theorem q19_190 : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b562 (460145,30837645) (by decide)) (by decide)

theorem q19_191 : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b562 (460867,30837718) (by decide)) (by decide)

theorem q19_192 : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b562 (461560,30837789) (by decide)) (by decide)

theorem q19_193 : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b562 (462235,30837847) (by decide)) (by decide)

theorem q19_194 : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b562 (462786,30837908) (by decide)) (by decide)

theorem q19_195 : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b562 (463365,30837959) (by decide)) (by decide)

theorem q19_196 : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b562 (463850,30838002) (by decide)) (by decide)

theorem q19_197 : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b562 (464258,30838046) (by decide)) (by decide)

theorem q19_198 : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b562 (464676,30838092) (by decide)) (by decide)

theorem q19_199 : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b562 (465113,30838130) (by decide)) (by decide)

theorem q19_200 : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b562 (465474,30838168) (by decide)) (by decide)

theorem q19_201 : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b562 (465835,30838202) (by decide)) (by decide)

theorem q19_202 : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b562 (466158,30838231) (by decide)) (by decide)

theorem q19_203 : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b562 (466434,30838254) (by decide)) (by decide)

theorem q19_204 : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b562 (466652,30838277) (by decide)) (by decide)

theorem q19_205 : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b562 (466871,30838300) (by decide)) (by decide)

theorem q19_206 : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b562 (467089,30838319) (by decide)) (by decide)

theorem q19_207 : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b562 (467270,30838342) (by decide)) (by decide)

theorem q19_208 : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b562 (467488,30838361) (by decide)) (by decide)

theorem q19_209 : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b562 (467669,30838375) (by decide)) (by decide)

theorem q19_210 : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b562 (467802,30838390) (by decide)) (by decide)

theorem q19_211 : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b562 (467944,30838408) (by decide)) (by decide)

theorem q19_212 : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b562 (468115,30838422) (by decide)) (by decide)

theorem q19_213 : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b562 (468248,30838439) (by decide)) (by decide)

theorem q19_214 : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b562 (468410,30838453) (by decide)) (by decide)

theorem q19_215 : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b562 (468543,30838470) (by decide)) (by decide)

theorem q19_216 : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b562 (468704,30838485) (by decide)) (by decide)

theorem q19_217 : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b562 (468847,30838503) (by decide)) (by decide)

theorem q19_218 : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b562 (469018,30838522) (by decide)) (by decide)

theorem q19_219 : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b562 (469198,30838535) (by decide)) (by decide)

theorem q19_220 : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b562 (469322,30838544) (by decide)) (by decide)

theorem q19_221 : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b562 (469407,30838552) (by decide)) (by decide)

theorem q19_222 : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b562 (469483,30838559) (by decide)) (by decide)

theorem q19_223 : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b562 (469550,30838567) (by decide)) (by decide)

theorem q19_224 : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b562 (469626,30838580) (by decide)) (by decide)

theorem q19_225 : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b562 (469749,30838589) (by decide)) (by decide)

theorem q19_226 : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b562 (469835,30838598) (by decide)) (by decide)

theorem q19_227 : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b562 (469920,30838602) (by decide)) (by decide)

theorem q19_228 : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b562 (469958,30838605) (by decide)) (by decide)

theorem q19_229 : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b562 (469987,30838608) (by decide)) (by decide)

theorem q19_230 : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b562 (470015,30838610) (by decide)) (by decide)

theorem q19_231 : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b562 (470034,30838611) (by decide)) (by decide)

#print axioms q16_183
#print axioms q17_169
#print axioms q18_234
#print axioms q19_231
end ForwardRanks854.Table
