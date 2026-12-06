import SparseWindowCore

/-! Relative counts for all odd-index windows in the four certified trajectories. -/
namespace W854.SparseAllWindows
open H2SegT W854.SparseWindows

set_option maxRecDepth 250000
set_option maxHeartbeats 0

def r0 : List (ℕ × ℕ) := [(524286,80997)]
theorem c0 : Valid 0 0 r0 :=
  segment (S := 524286) (initial := 0) r0 (by decide) (by simp) (by decide +kernel)

def r1 : List (ℕ × ℕ) := [(62301,89964),(279880,120706),(346725,130012),(524286,154584)]
theorem c1 : Valid 0 524286 r1 :=
  segment (S := 524286) (initial := 80997) r1 (by decide) (c0 (524286,80997) (by decide)) (by decide +kernel)

def r2 : List (ℕ × ℕ) := [(142823,174094),(416676,211131),(495479,221677),(524286,225521)]
theorem c2 : Valid 0 1048572 r2 :=
  segment (S := 524286) (initial := 154584) r2 (by decide) (c1 (524286,154584) (by decide)) (by decide +kernel)

def r3 : List (ℕ × ℕ) := [(266038,260886),(351857,272259),(524286,294919)]
theorem c3 : Valid 0 1572858 r3 :=
  segment (S := 524286) (initial := 225521) r3 (by decide) (c2 (524286,225521) (by decide)) (by decide +kernel)

def r4 : List (ℕ × ℕ) := [(29187,298735),(232227,325219),(524286,363167)]
theorem c4 : Valid 0 2097144 r4 :=
  segment (S := 524286) (initial := 294919) r4 (by decide) (c3 (524286,294919) (by decide)) (by decide +kernel)

def r5 : List (ℕ × ℕ) := [(131621,380169),(408996,415723),(524286,430473)]
theorem c5 : Valid 0 2621430 r5 :=
  segment (S := 524286) (initial := 363167) r5 (by decide) (c4 (524286,363167) (by decide)) (by decide +kernel)

def r6 : List (ℕ × ℕ) := [(46935,436451),(228954,459643),(497191,493732),(524286,497149)]
theorem c6 : Valid 0 3145716 r6 :=
  segment (S := 524286) (initial := 430473) r6 (by decide) (c5 (524286,430473) (by decide)) (by decide +kernel)

def r7 : List (ℕ × ℕ) := [(431153,551433),(524286,563133)]
theorem c7 : Valid 0 3670002 r7 :=
  segment (S := 524286) (initial := 497149) r7 (by decide) (c6 (524286,497149) (by decide)) (by decide +kernel)

def r8 : List (ℕ × ℕ) := [(152253,582255),(368475,609214),(524286,628656)]
theorem c8 : Valid 0 4194288 r8 :=
  segment (S := 524286) (initial := 563133) r8 (by decide) (c7 (524286,563133) (by decide)) (by decide +kernel)

def r9 : List (ℕ × ℕ) := [(255496,660382),(306437,666684),(524286,693686)]
theorem c9 : Valid 0 4718574 r9 :=
  segment (S := 524286) (initial := 628656) r9 (by decide) (c8 (524286,628656) (by decide)) (by decide +kernel)

def r10 : List (ℕ × ℕ) := [(241911,723629),(368418,739230),(519203,757728),(524286,758372)]
theorem c10 : Valid 0 5242860 r10 :=
  segment (S := 524286) (initial := 693686) r10 (by decide) (c9 (524286,693686) (by decide)) (by decide +kernel)

def r11 : List (ℕ × ℕ) := [(173185,779704),(524286,822721)]
theorem c11 : Valid 0 5767146 r11 :=
  segment (S := 524286) (initial := 758372) r11 (by decide) (c10 (524286,758372) (by decide)) (by decide +kernel)

def r12 : List (ℕ × ℕ) := [(97499,834713),(524286,886613)]
theorem c12 : Valid 0 6291432 r12 :=
  segment (S := 524286) (initial := 822721) r12 (by decide) (c11 (524286,822721) (by decide)) (by decide +kernel)

def r13 : List (ℕ × ℕ) := [(13285,888239),(437865,939869),(441493,940306),(524286,950322)]
theorem c13 : Valid 0 6815718 r13 :=
  segment (S := 524286) (initial := 886613) r13 (by decide) (c12 (524286,886613) (by decide)) (by decide +kernel)

def r14 : List (ℕ × ℕ) := [(333743,990694),(524286,1013704)]
theorem c14 : Valid 0 7340004 r14 :=
  segment (S := 524286) (initial := 950322) r14 (by decide) (c13 (524286,950322) (by decide)) (by decide +kernel)

def r15 : List (ℕ × ℕ) := [(212561,1039327),(263271,1045435),(524286,1076840)]
theorem c15 : Valid 0 7864290 r15 :=
  segment (S := 524286) (initial := 1013704) r15 (by decide) (c14 (524286,1013704) (by decide)) (by decide +kernel)

def r16 : List (ℕ × ℕ) := [(21140,1079422),(77339,1086127),(413206,1126575),(451739,1131164),(524286,1139847)]
theorem c16 : Valid 0 8388576 r16 :=
  segment (S := 524286) (initial := 1076840) r16 (by decide) (c15 (524286,1076840) (by decide)) (by decide +kernel)

def r17 : List (ℕ × ℕ) := [(287749,1174263),(524286,1202535)]
theorem c17 : Valid 0 8912862 r17 :=
  segment (S := 524286) (initial := 1139847) r17 (by decide) (c16 (524286,1139847) (by decide)) (by decide +kernel)

def r18 : List (ℕ × ℕ) := [(108255,1215424),(437543,1254613),(524286,1264981)]
theorem c18 : Valid 0 9437148 r18 :=
  segment (S := 524286) (initial := 1202535) r18 (by decide) (c17 (524286,1202535) (by decide)) (by decide +kernel)

def r19 : List (ℕ × ℕ) := [(226769,1291936),(427349,1315780),(524286,1327200)]
theorem c19 : Valid 0 9961434 r19 :=
  segment (S := 524286) (initial := 1264981) r19 (by decide) (c18 (524286,1264981) (by decide)) (by decide +kernel)

def r20 : List (ℕ × ℕ) := [(1067,1327331),(284227,1360912),(397686,1374386),(524286,1389407)]
theorem c20 : Valid 0 10485720 r20 :=
  segment (S := 524286) (initial := 1327200) r20 (by decide) (c19 (524286,1327200) (by decide)) (by decide +kernel)

def r21 : List (ℕ × ℕ) := [(28589,1392820),(283853,1422861),(524181,1451270),(524286,1451283)]
theorem c21 : Valid 0 11010006 r21 :=
  segment (S := 524286) (initial := 1389407) r21 (by decide) (c20 (524286,1389407) (by decide)) (by decide +kernel)

def r22 : List (ℕ × ℕ) := [(227167,1478030),(441247,1503221),(462733,1505741),(524286,1512991)]
theorem c22 : Valid 0 11534292 r22 :=
  segment (S := 524286) (initial := 1451283) r22 (by decide) (c21 (524286,1451283) (by decide)) (by decide +kernel)

def r23 : List (ℕ × ℕ) := [(118489,1526986),(308609,1549380),(332018,1552140),(487761,1570354),(524286,1574629)]
theorem c23 : Valid 0 12058578 r23 :=
  segment (S := 524286) (initial := 1512991) r23 (by decide) (c22 (524286,1512991) (by decide)) (by decide +kernel)

def r24 : List (ℕ × ℕ) := [(131267,1589913),(287739,1608282),(434691,1625541),(524286,1636021)]
theorem c24 : Valid 0 12582864 r24 :=
  segment (S := 524286) (initial := 1574629) r24 (by decide) (c23 (524286,1574629) (by decide)) (by decide +kernel)

def r25 : List (ℕ × ℕ) := [(48477,1641672),(177525,1656863),(299053,1671019),(412301,1684294),(504544,1695097),(518501,1696720),(524286,1697387)]
theorem c25 : Valid 0 13107150 r25 :=
  segment (S := 524286) (initial := 1636021) r25 (by decide) (c24 (524286,1636021) (by decide)) (by decide +kernel)

def r26 : List (ℕ × ℕ) := [(93623,1708320),(186423,1719181),(212529,1722187),(273311,1729309),(354335,1738772),(430039,1747569),(500415,1755788),(524286,1758617)]
theorem c26 : Valid 0 13631436 r26 :=
  segment (S := 524286) (initial := 1697387) r26 (by decide) (c25 (524286,1697387) (by decide)) (by decide +kernel)

def r27 : List (ℕ × ℕ) := [(41881,1763466),(103305,1770647),(160753,1777346),(214345,1783574),(264169,1789313),(310081,1794693),(353121,1799677),(392993,1804296),(429945,1808562),(464073,1812495),(495537,1816213),(524286,1819612)]
theorem c27 : Valid 0 14155722 r27 :=
  segment (S := 524286) (initial := 1758617) r27 (by decide) (c26 (524286,1758617) (by decide)) (by decide +kernel)

def r28 : List (ℕ × ℕ) := [(995,1819730),(29131,1822959),(54963,1825912),(78587,1828666),(100619,1831230),(121131,1833629),(140323,1835850),(158091,1837932),(174747,1839880),(190331,1841732),(205147,1843381),(218339,1844902),(230507,1846303),(241715,1847609),(252163,1848868),(262235,1850056),(271739,1851174),(280683,1852207),(288947,1853181),(296739,1854124),(304283,1854985),(311171,1855783),(317555,1856546),(323659,1857266),(329419,1857955),(334931,1858593),(340035,1859184),(344763,1859737),(349187,1860244),(353243,1860723),(357075,1861167),(360627,1861595),(364051,1862018),(367435,1862406),(370539,1862756),(373339,1863069),(375843,1863357),(378147,1863610),(380171,1863864),(382203,1864085),(383971,1864301),(385699,1864513),(387395,1864716),(389019,1864905),(390531,1865072),(391867,1865247),(393267,1865417),(394627,1865582),(395947,1865726),(397099,1865855),(398131,1865971),(399059,1866090),(400011,1866193),(400835,1866279),(401523,1866355),(402131,1866422),(402667,1866478),(403115,1866526),(403499,1866573),(403875,1866618),(404235,1866657),(404547,1866684),(404763,1866716),(405019,1866749),(405283,1866780),(405531,1866807),(405747,1866834),(405963,1866859),(406163,1866887),(406387,1866917),(406627,1866934),(406763,1866949),(406883,1866967),(407027,1866987),(407187,1867006),(407339,1867025),(407491,1867039),(407603,1867052),(407707,1867064),(407803,1867072),(407867,1867080),(407931,1867088),(407995,1867097),(408067,1867108),(408155,1867115),(408211,1867125),(408291,1867137),(408387,1867149),(408483,1867156),(408539,1867163),(408595,1867168),(408635,1867174),(408683,1867178),(408715,1867182),(408747,1867190),(408811,1867200),(408891,1867209),(408963,1867217),(409027,1867225),(409091,1867228),(409115,1867230),(409131,1867232),(409147,1867234),(409163,1867236),(409179,1867238),(409195,1867240),(409211,1867243),(409235,1867248),(409275,1867253),(409315,1867258),(409355,1867264),(409403,1867271),(409459,1867277),(409507,1867281),(409539,1867283),(409555,1867285),(409571,1867288),(409595,1867291),(409619,1867292),(409627,1867293),(409635,1867294),(524286,1880684)]
theorem c28 : Valid 0 14680008 r28 :=
  segment (S := 524286) (initial := 1819612) r28 (by decide) (c27 (524286,1819612) (by decide)) (by decide +kernel)

def r29 : List (ℕ × ℕ) := [(16926,1882563),(524286,1941351)]
theorem c29 : Valid 0 15204294 r29 :=
  segment (S := 524286) (initial := 1880684) r29 (by decide) (c28 (524286,1880684) (by decide)) (by decide +kernel)

def r30 : List (ℕ × ℕ) := [(524286,2002057)]
theorem c30 : Valid 0 15728580 r30 :=
  segment (S := 524286) (initial := 1941351) r30 (by decide) (c29 (524286,1941351) (by decide)) (by decide +kernel)

def r31 : List (ℕ × ℕ) := [(524286,2062656)]
theorem c31 : Valid 0 16252866 r31 :=
  segment (S := 524286) (initial := 2002057) r31 (by decide) (c30 (524286,2002057) (by decide)) (by decide +kernel)

def r32 : List (ℕ × ℕ) := [(104265,2074698),(197022,2085404),(524286,2122934)]
theorem c32 : Valid 0 16777152 r32 :=
  segment (S := 524286) (initial := 2062656) r32 (by decide) (c31 (524286,2062656) (by decide)) (by decide +kernel)

def r33 : List (ℕ × ℕ) := [(524286,2183217)]
theorem c33 : Valid 0 17301438 r33 :=
  segment (S := 524286) (initial := 2122934) r33 (by decide) (c32 (524286,2122934) (by decide)) (by decide +kernel)

def r34 : List (ℕ × ℕ) := [(524286,2243446)]
theorem c34 : Valid 0 17825724 r34 :=
  segment (S := 524286) (initial := 2183217) r34 (by decide) (c33 (524286,2183217) (by decide)) (by decide +kernel)

def r35 : List (ℕ × ℕ) := [(524286,2303619)]
theorem c35 : Valid 0 18350010 r35 :=
  segment (S := 524286) (initial := 2243446) r35 (by decide) (c34 (524286,2243446) (by decide)) (by decide +kernel)

def r36 : List (ℕ × ℕ) := [(524286,2363754)]
theorem c36 : Valid 0 18874296 r36 :=
  segment (S := 524286) (initial := 2303619) r36 (by decide) (c35 (524286,2303619) (by decide)) (by decide +kernel)

def r37 : List (ℕ × ℕ) := [(524286,2423867)]
theorem c37 : Valid 0 19398582 r37 :=
  segment (S := 524286) (initial := 2363754) r37 (by decide) (c36 (524286,2363754) (by decide)) (by decide +kernel)

def r38 : List (ℕ × ℕ) := [(320259,2460435),(524286,2483734)]
theorem c38 : Valid 0 19922868 r38 :=
  segment (S := 524286) (initial := 2423867) r38 (by decide) (c37 (524286,2423867) (by decide)) (by decide +kernel)

def r39 : List (ℕ × ℕ) := [(524286,2543366)]
theorem c39 : Valid 0 20447154 r39 :=
  segment (S := 524286) (initial := 2483734) r39 (by decide) (c38 (524286,2483734) (by decide)) (by decide +kernel)

def r40 : List (ℕ × ℕ) := [(435213,2592982),(524286,2603015)]
theorem c40 : Valid 0 20971440 r40 :=
  segment (S := 524286) (initial := 2543366) r40 (by decide) (c39 (524286,2543366) (by decide)) (by decide +kernel)

def r41 : List (ℕ × ℕ) := [(349992,2642797),(524286,2662619)]
theorem c41 : Valid 0 21495726 r41 :=
  segment (S := 524286) (initial := 2603015) r41 (by decide) (c40 (524286,2603015) (by decide)) (by decide +kernel)

def r42 : List (ℕ × ℕ) := [(524286,2722229)]
theorem c42 : Valid 0 22020012 r42 :=
  segment (S := 524286) (initial := 2662619) r42 (by decide) (c41 (524286,2662619) (by decide)) (by decide +kernel)

def r43 : List (ℕ × ℕ) := [(308944,2757382),(524286,2781767)]
theorem c43 : Valid 0 22544298 r43 :=
  segment (S := 524286) (initial := 2722229) r43 (by decide) (c42 (524286,2722229) (by decide)) (by decide +kernel)

def r44 : List (ℕ × ℕ) := [(524286,2841156)]
theorem c44 : Valid 0 23068584 r44 :=
  segment (S := 524286) (initial := 2781767) r44 (by decide) (c43 (524286,2781767) (by decide)) (by decide +kernel)

def r45 : List (ℕ × ℕ) := [(25536,2844033),(524286,2900274)]
theorem c45 : Valid 0 23592870 r45 :=
  segment (S := 524286) (initial := 2841156) r45 (by decide) (c44 (524286,2841156) (by decide)) (by decide +kernel)

def r46 : List (ℕ × ℕ) := [(133486,2915389),(524286,2959501)]
theorem c46 : Valid 0 24117156 r46 :=
  segment (S := 524286) (initial := 2900274) r46 (by decide) (c45 (524286,2900274) (by decide)) (by decide +kernel)

def r47 : List (ℕ × ℕ) := [(524286,3018781)]
theorem c47 : Valid 0 24641442 r47 :=
  segment (S := 524286) (initial := 2959501) r47 (by decide) (c46 (524286,2959501) (by decide)) (by decide +kernel)

def r48 : List (ℕ × ℕ) := [(524286,3077863)]
theorem c48 : Valid 0 25165728 r48 :=
  segment (S := 524286) (initial := 3018781) r48 (by decide) (c47 (524286,3018781) (by decide)) (by decide +kernel)

def r49 : List (ℕ × ℕ) := [(524286,3136874)]
theorem c49 : Valid 0 25690014 r49 :=
  segment (S := 524286) (initial := 3077863) r49 (by decide) (c48 (524286,3077863) (by decide)) (by decide +kernel)

def r50 : List (ℕ × ℕ) := [(524286,3195838)]
theorem c50 : Valid 0 26214300 r50 :=
  segment (S := 524286) (initial := 3136874) r50 (by decide) (c49 (524286,3136874) (by decide)) (by decide +kernel)

def r51 : List (ℕ × ℕ) := [(143648,3211934),(332202,3233120),(504073,3252302),(524286,3254568)]
theorem c51 : Valid 0 26738586 r51 :=
  segment (S := 524286) (initial := 3195838) r51 (by decide) (c50 (524286,3195838) (by decide)) (by decide +kernel)

def r52 : List (ℕ × ℕ) := [(524286,3313371)]
theorem c52 : Valid 0 27262872 r52 :=
  segment (S := 524286) (initial := 3254568) r52 (by decide) (c51 (524286,3254568) (by decide)) (by decide +kernel)

def r53 : List (ℕ × ℕ) := [(327176,3350217),(524286,3372205)]
theorem c53 : Valid 0 27787158 r53 :=
  segment (S := 524286) (initial := 3313371) r53 (by decide) (c52 (524286,3313371) (by decide)) (by decide +kernel)

def r54 : List (ℕ × ℕ) := [(524286,3431040)]
theorem c54 : Valid 0 28311444 r54 :=
  segment (S := 524286) (initial := 3372205) r54 (by decide) (c53 (524286,3372205) (by decide)) (by decide +kernel)

def r55 : List (ℕ × ℕ) := [(454010,3481760),(524286,3489613)]
theorem c55 : Valid 0 28835730 r55 :=
  segment (S := 524286) (initial := 3431040) r55 (by decide) (c54 (524286,3431040) (by decide)) (by decide +kernel)

def r56 : List (ℕ × ℕ) := [(524286,3548145)]
theorem c56 : Valid 0 29360016 r56 :=
  segment (S := 524286) (initial := 3489613) r56 (by decide) (c55 (524286,3489613) (by decide)) (by decide +kernel)

def r57 : List (ℕ × ℕ) := [(523553,3606670),(524286,3606748)]
theorem c57 : Valid 0 29884302 r57 :=
  segment (S := 524286) (initial := 3548145) r57 (by decide) (c56 (524286,3548145) (by decide)) (by decide +kernel)

def r58 : List (ℕ × ℕ) := [(163983,3625061),(524286,3665099)]
theorem c58 : Valid 0 30408588 r58 :=
  segment (S := 524286) (initial := 3606748) r58 (by decide) (c57 (524286,3606748) (by decide)) (by decide +kernel)

def r59 : List (ℕ × ℕ) := [(524286,3723541)]
theorem c59 : Valid 0 30932874 r59 :=
  segment (S := 524286) (initial := 3665099) r59 (by decide) (c58 (524286,3665099) (by decide)) (by decide +kernel)

def r60 : List (ℕ × ℕ) := [(12430,3724906),(524286,3782001)]
theorem c60 : Valid 0 31457160 r60 :=
  segment (S := 524286) (initial := 3723541) r60 (by decide) (c59 (524286,3723541) (by decide)) (by decide +kernel)

def r61 : List (ℕ × ℕ) := [(493150,3836705),(524286,3840156)]
theorem c61 : Valid 0 31981446 r61 :=
  segment (S := 524286) (initial := 3782001) r61 (by decide) (c60 (524286,3782001) (by decide)) (by decide +kernel)

def r62 : List (ℕ × ℕ) := [(524286,3898468)]
theorem c62 : Valid 0 32505732 r62 :=
  segment (S := 524286) (initial := 3840156) r62 (by decide) (c61 (524286,3840156) (by decide)) (by decide +kernel)

def r63 : List (ℕ × ℕ) := [(2938,3898814),(394870,3942385)]
theorem c63 : Valid 0 33030018 r63 :=
  segment (S := 394870) (initial := 3898468) r63 (by decide) (c62 (524286,3898468) (by decide)) (by decide +kernel)

def r64 : List (ℕ × ℕ) := [(223128,24746),(524286,58110)]
theorem c64 : Valid 34100040 34100040 r64 :=
  segment (S := 524286) (initial := 0) r64 (by decide) (by simp) (by decide +kernel)

def r65 : List (ℕ × ℕ) := [(297106,91312),(524286,116515)]
theorem c65 : Valid 34100040 34624326 r65 :=
  segment (S := 524286) (initial := 58110) r65 (by decide) (c64 (524286,58110) (by decide)) (by decide +kernel)

def r66 : List (ℕ × ℕ) := [(338631,154157),(524286,174782)]
theorem c66 : Valid 34100040 35148612 r66 :=
  segment (S := 524286) (initial := 116515) r66 (by decide) (c65 (524286,116515) (by decide)) (by decide +kernel)

def r67 : List (ℕ × ℕ) := [(348527,213635),(524286,233369)]
theorem c67 : Valid 34100040 35672898 r67 :=
  segment (S := 524286) (initial := 174782) r67 (by decide) (c66 (524286,174782) (by decide)) (by decide +kernel)

def r68 : List (ℕ × ℕ) := [(329804,270178),(524286,291753)]
theorem c68 : Valid 34100040 36197184 r68 :=
  segment (S := 524286) (initial := 233369) r68 (by decide) (c67 (524286,233369) (by decide)) (by decide +kernel)

def r69 : List (ℕ × ℕ) := [(286134,323711),(524286,350176)]
theorem c69 : Valid 34100040 36721470 r69 :=
  segment (S := 524286) (initial := 291753) r69 (by decide) (c68 (524286,291753) (by decide)) (by decide +kernel)

def r70 : List (ℕ × ℕ) := [(120942,363689),(216878,374433),(524286,408811)]
theorem c70 : Valid 34100040 37245756 r70 :=
  segment (S := 524286) (initial := 350176) r70 (by decide) (c69 (524286,350176) (by decide)) (by decide +kernel)

def r71 : List (ℕ × ℕ) := [(123729,422653),(524286,467382)]
theorem c71 : Valid 34100040 37770042 r71 :=
  segment (S := 524286) (initial := 408811) r71 (by decide) (c70 (524286,408811) (by decide)) (by decide +kernel)

def r72 : List (ℕ × ℕ) := [(9313,468412),(398265,511895),(524286,525966)]
theorem c72 : Valid 34100040 38294328 r72 :=
  segment (S := 524286) (initial := 467382) r72 (by decide) (c71 (524286,467382) (by decide)) (by decide +kernel)

def r73 : List (ℕ × ℕ) := [(243584,553282),(356206,565791),(524286,584594)]
theorem c73 : Valid 34100040 38818614 r73 :=
  segment (S := 524286) (initial := 525966) r73 (by decide) (c72 (524286,525966) (by decide)) (by decide +kernel)

def r74 : List (ℕ × ℕ) := [(71088,592591),(405214,629973),(524286,643336)]
theorem c74 : Valid 34100040 39342900 r74 :=
  segment (S := 524286) (initial := 584594) r74 (by decide) (c73 (524286,584594) (by decide)) (by decide +kernel)

def r75 : List (ℕ × ℕ) := [(198675,665540),(500995,699437),(524286,702104)]
theorem c75 : Valid 34100040 39867186 r75 :=
  segment (S := 524286) (initial := 643336) r75 (by decide) (c74 (524286,643336) (by decide)) (by decide +kernel)

def r76 : List (ℕ × ℕ) := [(248427,730173),(264833,731961),(524286,761078)]
theorem c76 : Valid 34100040 40391472 r76 :=
  segment (S := 524286) (initial := 702104) r76 (by decide) (c75 (524286,702104) (by decide)) (by decide +kernel)

def r77 : List (ℕ × ℕ) := [(17001,762996),(280799,792581),(524286,820029)]
theorem c77 : Valid 34100040 40915758 r77 :=
  segment (S := 524286) (initial := 761078) r77 (by decide) (c76 (524286,761078) (by decide)) (by decide +kernel)

def r78 : List (ℕ × ℕ) := [(7985,820899),(248688,847799),(477338,873525),(524286,878835)]
theorem c78 : Valid 34100040 41440044 r78 :=
  segment (S := 524286) (initial := 820029) r78 (by decide) (c77 (524286,820029) (by decide)) (by decide +kernel)

def r79 : List (ℕ × ℕ) := [(171723,898058),(380254,921477),(524286,937652)]
theorem c79 : Valid 34100040 41964330 r79 :=
  segment (S := 524286) (initial := 878835) r79 (by decide) (c78 (524286,878835) (by decide)) (by decide +kernel)

def r80 : List (ℕ × ℕ) := [(55029,943824),(244979,965240),(427015,985688),(524286,996640)]
theorem c80 : Valid 34100040 42488616 r80 :=
  segment (S := 524286) (initial := 937652) r80 (by decide) (c79 (524286,937652) (by decide)) (by decide +kernel)

def r81 : List (ℕ × ℕ) := [(76537,1005250),(242814,1023971),(401942,1041887),(524286,1055681)]
theorem c81 : Valid 34100040 43012902 r81 :=
  segment (S := 524286) (initial := 996640) r81 (by decide) (c80 (524286,996640) (by decide)) (by decide +kernel)

def r82 : List (ℕ × ℕ) := [(29942,1058974),(175182,1075273),(313723,1090895),(401067,1100713),(446510,1105835),(524286,1114684)]
theorem c82 : Valid 34100040 43537188 r82 :=
  segment (S := 524286) (initial := 1055681) r82 (by decide) (c81 (524286,1055681) (by decide)) (by decide +kernel)

def r83 : List (ℕ × ℕ) := [(49214,1120234),(171606,1134074),(289246,1147196),(400783,1159829),(508163,1171923),(524286,1173790)]
theorem c83 : Valid 34100040 44061474 r83 :=
  segment (S := 524286) (initial := 1114684) r83 (by decide) (c82 (524286,1114684) (by decide)) (by decide +kernel)

def r84 : List (ℕ × ℕ) := [(86676,1183577),(185735,1194668),(280009,1205175),(369318,1215226),(454752,1224865),(524286,1232732)]
theorem c84 : Valid 34100040 44585760 r84 :=
  segment (S := 524286) (initial := 1173790) r84 (by decide) (c83 (524286,1173790) (by decide)) (by decide +kernel)

def r85 : List (ℕ × ℕ) := [(12397,1234143),(91260,1243066),(167106,1251617),(239789,1259769),(287274,1265139),(309081,1267618),(375798,1275178),(440058,1282375),(501232,1289305),(524286,1291927)]
theorem c85 : Valid 34100040 45110046 r85 :=
  segment (S := 524286) (initial := 1232732) r85 (by decide) (c84 (524286,1232732) (by decide)) (by decide +kernel)

def r86 : List (ℕ × ℕ) := [(35851,1295996),(92725,1302374),(146938,1308497),(198983,1314349),(248725,1320023),(296954,1325378),(342472,1330536),(386315,1335486),(428390,1340237),(468773,1344784),(507423,1349101),(524286,1350989)]
theorem c86 : Valid 34100040 45634332 r86 :=
  segment (S := 524286) (initial := 1291927) r86 (by decide) (c85 (524286,1291927) (by decide)) (by decide +kernel)

def r87 : List (ℕ × ℕ) := [(19831,1353204),(54707,1357135),(88120,1360934),(120412,1364582),(151420,1368079),(181144,1371445),(209755,1374719),(237584,1377865),(264325,1380918),(290276,1383838),(315096,1386625),(338785,1389235),(360970,1391688),(381821,1394026),(401694,1396309),(421099,1398475),(439510,1400587),(457462,1402589),(474479,1404501),(490731,1406312),(506125,1408079),(521144,1409790),(524286,1410157)]
theorem c87 : Valid 34100040 46158618 r87 :=
  segment (S := 524286) (initial := 1350989) r87 (by decide) (c86 (524286,1350989) (by decide)) (by decide +kernel)

def r88 : List (ℕ × ℕ) := [(11402,1411448),(25495,1413023),(38882,1414503),(51462,1415962),(63864,1417357),(75721,1418712),(87239,1419995),(98144,1421230),(108642,1422392),(118519,1423495),(127894,1424576),(137083,1425593),(145727,1426573),(154057,1427516),(162073,1428416),(169723,1429241),(176735,1430033),(183467,1430797),(189961,1431545),(196319,1432269),(202473,1432961),(208355,1433605),(213829,1434200),(218887,1434773),(223757,1435343),(228602,1435891),(233260,1436421),(237765,1436926),(242058,1437410),(246172,1437869),(250073,1438311),(253830,1438748),(257545,1439169),(261123,1439573),(264557,1439970),(267932,1440359),(271238,1440739),(274468,1441124),(277741,1441484),(280801,1441832),(283759,1442165),(286589,1442483),(289292,1442782),(291834,1443048),(294095,1443291),(296160,1443542),(298294,1443787),(300376,1444022),(302374,1444249),(304303,1444451),(306020,1444640),(307627,1444822),(309174,1444991),(310610,1445158),(312030,1445311),(313330,1445464),(314631,1445600),(315787,1445729),(316883,1445858),(317980,1445989),(319093,1446119),(320198,1446242),(321244,1446350),(322162,1446457),(323071,1446557),(323921,1446640),(324627,1446731),(325400,1446810),(326072,1446897),(326811,1446976),(327483,1447057),(328171,1447133),(328817,1447212),(329489,1447307),(330296,1447408),(331155,1447504),(331971,1447605),(332829,1447701),(333645,1447798),(334470,1447893),(335277,1447988),(336085,1448078),(336850,1448160),(337547,1448233),(338167,1448305),(338779,1448374),(339366,1448439),(339918,1448501),(340445,1448562),(340964,1448622),(341474,1448679),(341958,1448724),(342341,1448765),(342689,1448800),(342987,1448842),(343344,1448879),(343658,1448916),(343973,1448959),(344338,1448998),(344670,1449031),(344950,1449072),(345299,1449109),(345613,1449150),(345962,1449180),(346217,1449219),(346548,1449261),(346905,1449316),(347373,1449366),(347798,1449423),(348282,1449479),(348758,1449531),(349200,1449583),(349642,1449628),(350025,1449672),(350399,1449712),(350739,1449751),(351070,1449791),(351410,1449833),(351767,1449873),(352107,1449916),(352473,1449960),(352847,1449997),(353161,1450029),(353433,1450058),(353680,1450087),(353926,1450121),(354215,1450154),(354496,1450191),(354810,1450221),(355065,1450243),(355252,1450267),(355456,1450291),(355660,1450318),(355890,1450345),(356119,1450372),(356349,1450399),(356578,1450425),(356799,1450450),(357012,1450475),(357224,1450498),(357420,1450524),(357641,1450550),(357862,1450579),(358108,1450602),(358304,1450626),(358508,1450645),(358669,1450665),(358839,1450677),(358941,1450688),(359035,1450698),(359120,1450707),(359196,1450714),(359256,1450722),(359324,1450731),(359400,1450735),(359434,1450738),(359460,1450741),(359485,1450743),(359502,1450745),(359519,1450746),(359528,1450748),(359545,1450751),(359570,1450755),(359604,1450757)]
theorem c88 : Valid 34100040 46682904 r88 :=
  segment (S := 359604) (initial := 1410157) r88 (by decide) (c87 (524286,1410157) (by decide)) (by decide +kernel)

def r89 : List (ℕ × ℕ) := [(9,2),(26,5),(51,9),(85,12),(111,13),(119,14),(128,16),(145,19),(170,20),(179,21),(187,22),(341,38)]
theorem c89 : Valid 47042525 47042525 r89 :=
  segment (S := 341) (initial := 0) r89 (by decide) (by simp) (by decide +kernel)

def r90 : List (ℕ × ℕ) := [(524286,59356)]
theorem c90 : Valid 47273115 47273115 r90 :=
  segment (S := 524286) (initial := 0) r90 (by decide) (by simp) (by decide +kernel)

def r91 : List (ℕ × ℕ) := [(524286,118522)]
theorem c91 : Valid 47273115 47797401 r91 :=
  segment (S := 524286) (initial := 59356) r91 (by decide) (c90 (524286,59356) (by decide)) (by decide +kernel)

def r92 : List (ℕ × ℕ) := [(524286,177861)]
theorem c92 : Valid 47273115 48321687 r92 :=
  segment (S := 524286) (initial := 118522) r92 (by decide) (c91 (524286,118522) (by decide)) (by decide +kernel)

def r93 : List (ℕ × ℕ) := [(524286,237147)]
theorem c93 : Valid 47273115 48845973 r93 :=
  segment (S := 524286) (initial := 177861) r93 (by decide) (c92 (524286,177861) (by decide)) (by decide +kernel)

def r94 : List (ℕ × ℕ) := [(524286,296340)]
theorem c94 : Valid 47273115 49370259 r94 :=
  segment (S := 524286) (initial := 237147) r94 (by decide) (c93 (524286,237147) (by decide)) (by decide +kernel)

def r95 : List (ℕ × ℕ) := [(524286,355612)]
theorem c95 : Valid 47273115 49894545 r95 :=
  segment (S := 524286) (initial := 296340) r95 (by decide) (c94 (524286,296340) (by decide)) (by decide +kernel)

def r96 : List (ℕ × ℕ) := [(63990,362906),(524286,415040)]
theorem c96 : Valid 47273115 50418831 r96 :=
  segment (S := 524286) (initial := 355612) r96 (by decide) (c95 (524286,355612) (by decide)) (by decide +kernel)

def r97 : List (ℕ × ℕ) := [(466713,468115)]
theorem c97 : Valid 47273115 50943117 r97 :=
  segment (S := 466713) (initial := 415040) r97 (by decide) (c96 (524286,415040) (by decide)) (by decide +kernel)

def r98 : List (ℕ × ℕ) := [(524286,59549)]
theorem c98 : Valid 52041126 52041126 r98 :=
  segment (S := 524286) (initial := 0) r98 (by decide) (by simp) (by decide +kernel)

def r99 : List (ℕ × ℕ) := [(524286,119022)]
theorem c99 : Valid 52041126 52565412 r99 :=
  segment (S := 524286) (initial := 59549) r99 (by decide) (c98 (524286,59549) (by decide)) (by decide +kernel)

def r100 : List (ℕ × ℕ) := [(524286,178626)]
theorem c100 : Valid 52041126 53089698 r100 :=
  segment (S := 524286) (initial := 119022) r100 (by decide) (c99 (524286,119022) (by decide)) (by decide +kernel)

def r101 : List (ℕ × ℕ) := [(134991,194011),(524286,238279)]
theorem c101 : Valid 52041126 53613984 r101 :=
  segment (S := 524286) (initial := 178626) r101 (by decide) (c100 (524286,178626) (by decide)) (by decide +kernel)

def r102 : List (ℕ × ℕ) := [(524286,298019)]
theorem c102 : Valid 52041126 54138270 r102 :=
  segment (S := 524286) (initial := 238279) r102 (by decide) (c101 (524286,238279) (by decide)) (by decide +kernel)

def r103 : List (ℕ × ℕ) := [(33300,301791)]
theorem c103 : Valid 52041126 54662556 r103 :=
  segment (S := 33300) (initial := 298019) r103 (by decide) (c102 (524286,298019) (by decide)) (by decide +kernel)

def r104 : List (ℕ × ℕ) := [(524286,59622)]
theorem c104 : Valid 56928198 56928198 r104 :=
  segment (S := 524286) (initial := 0) r104 (by decide) (by simp) (by decide +kernel)

def r105 : List (ℕ × ℕ) := [(445734,110418)]
theorem c105 : Valid 56928198 57452484 r105 :=
  segment (S := 445734) (initial := 59622) r105 (by decide) (c104 (524286,59622) (by decide)) (by decide +kernel)

def r106 : List (ℕ × ℕ) := [(441066,50330)]
theorem c106 : Valid 58827451 58827451 r106 :=
  segment (S := 441066) (initial := 0) r106 (by decide) (by simp) (by decide +kernel)

def r107 : List (ℕ × ℕ) := [(524286,59788)]
theorem c107 : Valid 60011346 60011346 r107 :=
  segment (S := 524286) (initial := 0) r107 (by decide) (by simp) (by decide +kernel)

def r108 : List (ℕ × ℕ) := [(469476,113420)]
theorem c108 : Valid 60011346 60535632 r108 :=
  segment (S := 469476) (initial := 59788) r108 (by decide) (c107 (524286,59788) (by decide)) (by decide +kernel)

def r109 : List (ℕ × ℕ) := [(524286,60088)]
theorem c109 : Valid 62990796 62990796 r109 :=
  segment (S := 524286) (initial := 0) r109 (by decide) (by simp) (by decide +kernel)

def r110 : List (ℕ × ℕ) := [(496494,116943)]
theorem c110 : Valid 62990796 63515082 r110 :=
  segment (S := 496494) (initial := 60088) r110 (by decide) (c109 (524286,60088) (by decide)) (by decide +kernel)

def r111 : List (ℕ × ℕ) := [(34623,3913),(512758,58664)]
theorem c111 : Valid 65863308 65863308 r111 :=
  segment (S := 512758) (initial := 0) r111 (by decide) (by simp) (by decide +kernel)

def r112 : List (ℕ × ℕ) := [(524286,60169)]
theorem c112 : Valid 68665332 68665332 r112 :=
  segment (S := 524286) (initial := 0) r112 (by decide) (by simp) (by decide +kernel)

def r113 : List (ℕ × ℕ) := [(522306,120193)]
theorem c113 : Valid 68665332 69189618 r113 :=
  segment (S := 522306) (initial := 60169) r113 (by decide) (c112 (524286,60169) (by decide)) (by decide +kernel)

def r114 : List (ℕ × ℕ) := [(524286,60447)]
theorem c114 : Valid 71316291 71316291 r114 :=
  segment (S := 524286) (initial := 0) r114 (by decide) (by simp) (by decide +kernel)

def r115 : List (ℕ × ℕ) := [(524286,120920)]
theorem c115 : Valid 71316291 71840577 r115 :=
  segment (S := 524286) (initial := 60447) r115 (by decide) (c114 (524286,60447) (by decide)) (by decide +kernel)

def r116 : List (ℕ × ℕ) := [(33165,124688)]
theorem c116 : Valid 71316291 72364863 r116 :=
  segment (S := 33165) (initial := 120920) r116 (by decide) (c115 (524286,120920) (by decide)) (by decide +kernel)

def r117 : List (ℕ × ℕ) := [(524286,60412)]
theorem c117 : Valid 73096926 73096926 r117 :=
  segment (S := 524286) (initial := 0) r117 (by decide) (by simp) (by decide +kernel)

def r118 : List (ℕ × ℕ) := [(232071,87106),(524286,120775)]
theorem c118 : Valid 73096926 73621212 r118 :=
  segment (S := 524286) (initial := 60412) r118 (by decide) (c117 (524286,60412) (by decide)) (by decide +kernel)

def r119 : List (ℕ × ℕ) := [(524286,181219)]
theorem c119 : Valid 73096926 74145498 r119 :=
  segment (S := 524286) (initial := 120775) r119 (by decide) (c118 (524286,120775) (by decide)) (by decide +kernel)

def r120 : List (ℕ × ℕ) := [(305691,216445)]
theorem c120 : Valid 73096926 74669784 r120 :=
  segment (S := 305691) (initial := 181219) r120 (by decide) (c119 (524286,181219) (by decide)) (by decide +kernel)

def r121 : List (ℕ × ℕ) := [(524286,60539)]
theorem c121 : Valid 76277793 76277793 r121 :=
  segment (S := 524286) (initial := 0) r121 (by decide) (by simp) (by decide +kernel)

def r122 : List (ℕ × ℕ) := [(524286,121098)]
theorem c122 : Valid 76277793 76802079 r122 :=
  segment (S := 524286) (initial := 60539) r122 (by decide) (c121 (524286,60539) (by decide)) (by decide +kernel)

def r123 : List (ℕ × ℕ) := [(115479,134400)]
theorem c123 : Valid 76277793 77326365 r123 :=
  segment (S := 115479) (initial := 121098) r123 (by decide) (c122 (524286,121098) (by decide)) (by decide +kernel)

def r124 : List (ℕ × ℕ) := [(524286,60543)]
theorem c124 : Valid 78586194 78586194 r124 :=
  segment (S := 524286) (initial := 0) r124 (by decide) (by simp) (by decide +kernel)

def r125 : List (ℕ × ℕ) := [(524286,120966)]
theorem c125 : Valid 78586194 79110480 r125 :=
  segment (S := 524286) (initial := 60543) r125 (by decide) (c124 (524286,60543) (by decide)) (by decide +kernel)

def r126 : List (ℕ × ℕ) := [(161028,139525)]
theorem c126 : Valid 78586194 79634766 r126 :=
  segment (S := 161028) (initial := 120966) r126 (by decide) (c125 (524286,120966) (by decide)) (by decide +kernel)

def r127 : List (ℕ × ℕ) := [(517003,59738),(524286,60571)]
theorem c127 : Valid 80267621 80267621 r127 :=
  segment (S := 524286) (initial := 0) r127 (by decide) (by simp) (by decide +kernel)

def r128 : List (ℕ × ℕ) := [(524286,121100)]
theorem c128 : Valid 80267621 80791907 r128 :=
  segment (S := 524286) (initial := 60571) r128 (by decide) (c127 (524286,60571) (by decide)) (by decide +kernel)

def r129 : List (ℕ × ℕ) := [(524286,181869)]
theorem c129 : Valid 80267621 81316193 r129 :=
  segment (S := 524286) (initial := 121100) r129 (by decide) (c128 (524286,121100) (by decide)) (by decide +kernel)

def r130 : List (ℕ × ℕ) := [(524286,242487)]
theorem c130 : Valid 80267621 81840479 r130 :=
  segment (S := 524286) (initial := 181869) r130 (by decide) (c129 (524286,181869) (by decide)) (by decide +kernel)

def r131 : List (ℕ × ℕ) := [(313810,278656),(524286,302955)]
theorem c131 : Valid 80267621 82364765 r131 :=
  segment (S := 524286) (initial := 242487) r131 (by decide) (c130 (524286,242487) (by decide)) (by decide +kernel)

def r132 : List (ℕ × ℕ) := [(524286,363706)]
theorem c132 : Valid 80267621 82889051 r132 :=
  segment (S := 524286) (initial := 302955) r132 (by decide) (c131 (524286,302955) (by decide)) (by decide +kernel)

def r133 : List (ℕ × ℕ) := [(524286,424428)]
theorem c133 : Valid 80267621 83413337 r133 :=
  segment (S := 524286) (initial := 363706) r133 (by decide) (c132 (524286,363706) (by decide)) (by decide +kernel)

def r134 : List (ℕ × ℕ) := [(241306,452359)]
theorem c134 : Valid 80267621 83937623 r134 :=
  segment (S := 241306) (initial := 424428) r134 (by decide) (c133 (524286,424428) (by decide)) (by decide +kernel)

def r135 : List (ℕ × ℕ) := [(524286,60792)]
theorem c135 : Valid 84648837 84648837 r135 :=
  segment (S := 524286) (initial := 0) r135 (by decide) (by simp) (by decide +kernel)

def r136 : List (ℕ × ℕ) := [(524286,121554)]
theorem c136 : Valid 84648837 85173123 r136 :=
  segment (S := 524286) (initial := 60792) r136 (by decide) (c135 (524286,60792) (by decide)) (by decide +kernel)

def r137 : List (ℕ × ℕ) := [(514755,181215)]
theorem c137 : Valid 84648837 85697409 r137 :=
  segment (S := 514755) (initial := 121554) r137 (by decide) (c136 (524286,121554) (by decide)) (by decide +kernel)

def r138 : List (ℕ × ℕ) := [(524286,60859)]
theorem c138 : Valid 86514015 86514015 r138 :=
  segment (S := 524286) (initial := 0) r138 (by decide) (by simp) (by decide +kernel)

def r139 : List (ℕ × ℕ) := [(245697,89256),(524286,121541)]
theorem c139 : Valid 86514015 87038301 r139 :=
  segment (S := 524286) (initial := 60859) r139 (by decide) (c138 (524286,60859) (by decide)) (by decide +kernel)

def r140 : List (ℕ × ℕ) := [(524286,182386)]
theorem c140 : Valid 86514015 87562587 r140 :=
  segment (S := 524286) (initial := 121541) r140 (by decide) (c139 (524286,121541) (by decide)) (by decide +kernel)

def r141 : List (ℕ × ℕ) := [(58077,189120)]
theorem c141 : Valid 86514015 88086873 r141 :=
  segment (S := 58077) (initial := 182386) r141 (by decide) (c140 (524286,182386) (by decide)) (by decide +kernel)

def r142 : List (ℕ × ℕ) := [(307328,35670)]
theorem c142 : Valid 94608394 94608394 r142 :=
  segment (S := 307328) (initial := 0) r142 (by decide) (by simp) (by decide +kernel)

def r143 : List (ℕ × ℕ) := [(524286,61149)]
theorem c143 : Valid 96384342 96384342 r143 :=
  segment (S := 524286) (initial := 0) r143 (by decide) (by simp) (by decide +kernel)

def r144 : List (ℕ × ℕ) := [(524286,122184)]
theorem c144 : Valid 96384342 96908628 r144 :=
  segment (S := 524286) (initial := 61149) r144 (by decide) (c143 (524286,61149) (by decide)) (by decide +kernel)

def r145 : List (ℕ × ℕ) := [(191367,144526),(335997,161304)]
theorem c145 : Valid 96384342 97432914 r145 :=
  segment (S := 335997) (initial := 122184) r145 (by decide) (c144 (524286,122184) (by decide)) (by decide +kernel)

def r146 : List (ℕ × ℕ) := [(151002,17517)]
theorem c146 : Valid 98925015 98925015 r146 :=
  segment (S := 151002) (initial := 0) r146 (by decide) (by simp) (by decide +kernel)

def r147 : List (ℕ × ℕ) := [(19629,2298),(40311,4713),(62046,7270),(85059,9963),(109296,12784),(134685,15718),(161091,18829),(189090,22059),(218160,25455),(248724,28995),(280584,32741),(314298,36637),(349362,40754),(386415,45065),(425214,49594),(465975,54292),(508257,59251),(524286,61099)]
theorem c147 : Valid 100304724 100304724 r147 :=
  segment (S := 524286) (initial := 0) r147 (by decide) (by simp) (by decide +kernel)

def r148 : List (ℕ × ℕ) := [(28602,64435),(75258,69877),(124236,75594),(175689,81643),(230130,87967),(287046,94591),(346662,101535),(409158,108778),(474345,116387),(524286,122185)]
theorem c148 : Valid 100304724 100829010 r148 :=
  segment (S := 524286) (initial := 61099) r148 (by decide) (c147 (524286,61099) (by decide)) (by decide +kernel)

def r149 : List (ℕ × ℕ) := [(18540,124321),(89946,132679),(165168,141404),(243693,150648),(326889,160338),(414099,170544),(505953,181184),(524286,183335)]
theorem c149 : Valid 100304724 101353296 r149 :=
  segment (S := 524286) (initial := 122185) r149 (by decide) (c148 (524286,122185) (by decide)) (by decide +kernel)

def r150 : List (ℕ × ℕ) := [(77427,192425),(102261,195332),(178596,204257),(285084,216590),(396081,229563),(512838,243161),(524286,244537)]
theorem c150 : Valid 100304724 101877582 r150 :=
  segment (S := 524286) (initial := 183335) r150 (by decide) (c149 (524286,183335) (by decide)) (by decide +kernel)

def r151 : List (ℕ × ℕ) := [(110934,257502),(240003,272544),(375381,288305),(517230,304812),(524286,305647)]
theorem c151 : Valid 100304724 102401868 r151 :=
  segment (S := 524286) (initial := 244537) r151 (by decide) (c150 (524286,244537) (by decide)) (by decide +kernel)

def r152 : List (ℕ × ℕ) := [(141507,322159),(297630,340401),(461808,359546),(524286,366854)]
theorem c152 : Valid 100304724 102926154 r152 :=
  segment (S := 524286) (initial := 305647) r152 (by decide) (c151 (524286,305647) (by decide)) (by decide +kernel)

def r153 : List (ℕ × ℕ) := [(109827,379676),(290997,400864),(481689,423158),(524286,428112)]
theorem c153 : Valid 100304724 103450440 r153 :=
  segment (S := 524286) (initial := 366854) r153 (by decide) (c152 (524286,366854) (by decide)) (by decide +kernel)

def r154 : List (ℕ × ℕ) := [(158049,446563),(368694,471035),(524286,489234)]
theorem c154 : Valid 100304724 103974726 r154 :=
  segment (S := 524286) (initial := 428112) r154 (by decide) (c153 (524286,428112) (by decide)) (by decide +kernel)

def r155 : List (ℕ × ℕ) := [(64656,496714),(295767,523780),(524286,550525)]
theorem c155 : Valid 100304724 104499012 r155 :=
  segment (S := 524286) (initial := 489234) r155 (by decide) (c154 (524286,489234) (by decide)) (by decide +kernel)

def r156 : List (ℕ × ℕ) := [(15075,552260),(271395,582080),(524286,611556)]
theorem c156 : Valid 100304724 105023298 r156 :=
  segment (S := 524286) (initial := 550525) r156 (by decide) (c155 (524286,550525) (by decide)) (by decide +kernel)

def r157 : List (ℕ × ℕ) := [(15489,613384),(297225,646342),(524286,672781)]
theorem c157 : Valid 100304724 105547584 r157 :=
  segment (S := 524286) (initial := 611556) r157 (by decide) (c156 (524286,611556) (by decide)) (by decide +kernel)

def r158 : List (ℕ × ℕ) := [(69561,680892),(380511,717206),(524286,734086)]
theorem c158 : Valid 100304724 106071870 r158 :=
  segment (S := 524286) (initial := 672781) r158 (by decide) (c157 (524286,672781) (by decide)) (by decide +kernel)

def r159 : List (ℕ × ℕ) := [(183051,755407),(524286,795150)]
theorem c159 : Valid 100304724 106596156 r159 :=
  segment (S := 524286) (initial := 734086) r159 (by decide) (c158 (524286,734086) (by decide)) (by decide +kernel)

def r160 : List (ℕ × ℕ) := [(2574,795453),(362988,837670),(524286,856576)]
theorem c160 : Valid 100304724 107120442 r160 :=
  segment (S := 524286) (initial := 795150) r160 (by decide) (c159 (524286,795150) (by decide)) (by decide +kernel)

def r161 : List (ℕ × ℕ) := [(218655,882105),(524286,917808)]
theorem c161 : Valid 100304724 107644728 r161 :=
  segment (S := 524286) (initial := 856576) r161 (by decide) (c160 (524286,856576) (by decide)) (by decide +kernel)

def r162 : List (ℕ × ℕ) := [(94284,928865),(164248,936979),(515124,978046),(524286,979121)]
theorem c162 : Valid 100304724 108169014 r162 :=
  segment (S := 524286) (initial := 917808) r162 (by decide) (c161 (524286,917808) (by decide)) (by decide +kernel)

def r163 : List (ℕ × ℕ) := [(433467,1029718),(524286,1040234)]
theorem c163 : Valid 100304724 108693300 r163 :=
  segment (S := 524286) (initial := 979121) r163 (by decide) (c162 (524286,979121) (by decide)) (by decide +kernel)

def r164 : List (ℕ × ℕ) := [(374229,1083993),(524286,1101551)]
theorem c164 : Valid 100304724 109217586 r164 :=
  segment (S := 524286) (initial := 1040234) r164 (by decide) (c163 (524286,1040234) (by decide)) (by decide +kernel)

def r165 : List (ℕ × ℕ) := [(338418,1141034),(524286,1162694)]
theorem c165 : Valid 100304724 109741872 r165 :=
  segment (S := 524286) (initial := 1101551) r165 (by decide) (c164 (524286,1101551) (by decide)) (by decide +kernel)

def r166 : List (ℕ × ℕ) := [(241550,1190982)]
theorem c166 : Valid 100304724 110266158 r166 :=
  segment (S := 241550) (initial := 1162694) r166 (by decide) (c165 (524286,1162694) (by decide)) (by decide +kernel)

def r167 : List (ℕ × ℕ) := [(837,102),(1755,196),(2601,299),(3528,420),(4617,555),(5832,692),(7065,843),(8424,996),(9801,1150),(11187,1307),(12600,1479),(14148,1652),(15705,1845),(17442,2049),(19278,2263),(21204,2488),(23229,2725),(25362,2967),(27540,3238),(29979,3531),(32616,3841),(35406,4166),(38331,4507),(41400,4881),(44766,5290),(48447,5708),(52209,6162),(56295,6642),(60615,7164),(65313,7723),(70344,8308),(75609,8930),(81207,9592),(87165,10273),(93294,11011),(99936,11753),(106614,12515),(113472,13291),(120456,14105),(127782,14957),(135450,15832),(143325,16751),(151596,17707),(160200,18695),(169092,19755),(178632,20857),(188550,22028),(199089,23281),(210366,24571),(221976,25935),(234252,27422),(247635,29007),(261900,30681),(276966,32440),(292797,34312),(309645,36283),(327384,38336),(345861,40504),(365373,42769),(385758,45142),(407115,47628),(429489,50270),(453267,53048),(478269,56002),(504855,59101),(524286,61378)]
theorem c167 : Valid 111043191 111043191 r167 :=
  segment (S := 524286) (initial := 0) r167 (by decide) (by simp) (by decide +kernel)

def r168 : List (ℕ × ℕ) := [(8460,62398),(38133,65905),(69696,69634),(103257,73572),(138699,77737),(176184,82163),(216018,86881),(258480,91886),(303525,97143),(350838,102621),(400140,108358),(451773,114372),(505899,120719),(524286,122865)]
theorem c168 : Valid 111043191 111567477 r168 :=
  segment (S := 524286) (initial := 61378) r168 (by decide) (c167 (524286,61378) (by decide)) (by decide +kernel)

def r169 : List (ℕ × ℕ) := [(38736,127435),(99180,134546),(163179,141997),(230238,149864),(301041,158067),(374868,166691),(452484,175831),(524286,184175)]
theorem c169 : Valid 111043191 112091763 r169 :=
  segment (S := 524286) (initial := 122865) r169 (by decide) (c168 (524286,122865) (by decide)) (by decide +kernel)

def r170 : List (ℕ × ℕ) := [(10458,185389),(96480,195442),(186957,205983),(281826,217057),(381492,228768),(486891,241094),(524286,245453)]
theorem c170 : Valid 111043191 112616049 r170 :=
  segment (S := 524286) (initial := 184175) r170 (by decide) (c169 (524286,184175) (by decide)) (by decide +kernel)

def r171 : List (ℕ × ℕ) := [(73539,254070),(190323,267740),(313353,282169),(443214,297380),(524286,306884)]
theorem c171 : Valid 111043191 113140335 r171 :=
  segment (S := 524286) (initial := 245453) r171 (by decide) (c170 (524286,245453) (by decide)) (by decide +kernel)

def r172 : List (ℕ × ℕ) := [(55827,313425),(200232,330155),(350802,347720),(508887,366323),(524286,368109)]
theorem c172 : Valid 111043191 113664621 r172 :=
  segment (S := 524286) (initial := 306884) r172 (by decide) (c171 (524286,306884) (by decide)) (by decide +kernel)

def r173 : List (ℕ × ℕ) := [(152028,385942),(328599,406632),(514809,428396),(524286,429485)]
theorem c173 : Valid 111043191 114188907 r173 :=
  segment (S := 524286) (initial := 368109) r173 (by decide) (c172 (524286,368109) (by decide)) (by decide +kernel)

def r174 : List (ℕ × ℕ) := [(186399,451318),(392697,475510),(524286,490919)]
theorem c174 : Valid 111043191 114713193 r174 :=
  segment (S := 524286) (initial := 429485) r174 (by decide) (c173 (524286,429485) (by decide)) (by decide +kernel)

def r175 : List (ℕ × ℕ) := [(65304,498625)]
theorem c175 : Valid 111043191 115237479 r175 :=
  segment (S := 65304) (initial := 490919) r175 (by decide) (c174 (524286,490919) (by decide)) (by decide +kernel)

def r176 : List (ℕ × ℕ) := [(82998,9742),(170676,20060),(263538,30917),(361251,42361),(464247,54462),(524286,61468)]
theorem c176 : Valid 115531653 115531653 r176 :=
  segment (S := 524286) (initial := 0) r176 (by decide) (by simp) (by decide +kernel)

def r177 : List (ℕ × ℕ) := [(48870,67171),(163251,80515),(283347,94534),(409518,109400),(524286,122802)]
theorem c177 : Valid 115531653 116055939 r177 :=
  segment (S := 524286) (initial := 61468) r177 (by decide) (c176 (524286,61468) (by decide)) (by decide +kernel)

def r178 : List (ℕ × ℕ) := [(19026,125025),(45414,128084)]
theorem c178 : Valid 115531653 116580225 r178 :=
  segment (S := 45414) (initial := 122802) r178 (by decide) (c177 (524286,122802) (by decide)) (by decide +kernel)

def r179 : List (ℕ × ℕ) := [(49662,5849),(102303,12000),(157662,18426),(215496,25107),(275625,32194),(339408,39699),(406953,47606),(478116,55942),(524286,61331)]
theorem c179 : Valid 116739876 116739876 r179 :=
  segment (S := 524286) (initial := 0) r179 (by decide) (by simp) (by decide +kernel)

def r180 : List (ℕ × ℕ) := [(28854,64714),(107802,74023),(170109,81420)]
theorem c180 : Valid 116739876 117264162 r180 :=
  segment (S := 170109) (initial := 61331) r180 (by decide) (c179 (524286,61331) (by decide)) (by decide +kernel)

def r181 : List (ℕ × ℕ) := [(2493,282),(5031,600),(7893,940),(10953,1281),(14022,1642),(17271,2036),(20817,2452),(24561,2903),(28620,3384),(32949,3872),(37341,4377),(41886,4909),(46674,5475),(51768,6051),(56952,6656),(62397,7274),(67959,7921),(73782,8602),(79911,9341),(86562,10105),(93438,10944),(100989,11839),(109044,12782),(117531,13809),(126774,14893),(136530,16071),(147132,17310),(158283,18618),(170055,20035),(182808,21477),(195786,22967),(209196,24560),(223533,26248),(238725,28050),(254943,29967),(272196,32007),(290556,34145),(309798,36374),(329859,38673),(350550,41065),(372078,43608),(394965,46264),(418869,49094),(444339,52078),(471195,55209),(499374,58533),(524286,61449)]
theorem c181 : Valid 117522318 117522318 r181 :=
  segment (S := 524286) (initial := 0) r181 (by decide) (by simp) (by decide +kernel)

def r182 : List (ℕ × ℕ) := [(5004,62030),(36477,65748),(69939,69741),(105876,73934),(133695,77178)]
theorem c182 : Valid 117522318 118046604 r182 :=
  segment (S := 133695) (initial := 61449) r182 (by decide) (c181 (524286,61449) (by decide)) (by decide +kernel)

def r183 : List (ℕ × ℕ) := [(13707,1593),(28044,3293),(43344,5033),(59004,6904),(75843,8928),(94059,11061),(113256,13304),(133443,15642),(154485,18080),(176427,20700),(183591,21536)]
theorem c183 : Valid 118219413 118219413 r183 :=
  segment (S := 183591) (initial := 0) r183 (by decide) (by simp) (by decide +kernel)

def r184 : List (ℕ × ℕ) := [(7983,935),(16398,1927),(25326,2986),(34857,4105),(44928,5295),(55638,6595),(67338,7987),(79866,9434),(92889,10963),(106650,12574),(121149,14265),(124461,14647)]
theorem c184 : Valid 118419420 118419420 r184 :=
  segment (S := 124461) (initial := 0) r184 (by decide) (by simp) (by decide +kernel)

def r185 : List (ℕ × ℕ) := [(4995,570),(10125,1192),(15723,1872),(21843,2600),(28395,3363),(35262,4178),(42597,5055),(50490,5958),(58617,6946),(67509,7987),(76878,9068),(77508,9136)]
theorem c185 : Valid 118555788 118555788 r185 :=
  segment (S := 77508) (initial := 0) r185 (by decide) (by simp) (by decide +kernel)

def r186 : List (ℕ × ℕ) := [(3564,399),(7155,817),(10917,1265),(14949,1742),(19242,2248),(23796,2774),(28530,3333),(33561,3944),(39060,4600),(44964,5255),(46557,5418)]
theorem c186 : Valid 118642395 118642395 r186 :=
  segment (S := 46557) (initial := 0) r186 (by decide) (by simp) (by decide +kernel)

def r187 : List (ℕ × ℕ) := [(1953,227),(3996,489),(6354,770),(8883,1054),(11439,1362),(14211,1695),(17208,2038),(20295,2390),(23463,2752),(26721,3149),(30132,3535)]
theorem c187 : Valid 118693254 118693254 r187 :=
  segment (S := 30132) (initial := 0) r187 (by decide) (by simp) (by decide +kernel)

def r188 : List (ℕ × ℕ) := [(1197,138),(2439,287),(3780,434),(5103,581),(6426,744),(7893,913),(9414,1105),(11142,1320),(13077,1535),(15012,1752),(16668,1955)]
theorem c188 : Valid 118727022 118727022 r188 :=
  segment (S := 16668) (initial := 0) r188 (by decide) (by simp) (by decide +kernel)

def r189 : List (ℕ × ℕ) := [(864,103),(1791,212),(2772,328),(3816,439),(4815,564),(5940,697),(7137,835),(8379,976),(9648,1130),(10440,1214)]
theorem c189 : Valid 118745814 118745814 r189 :=
  segment (S := 10440) (initial := 0) r189 (by decide) (by simp) (by decide +kernel)

def r190 : List (ℕ × ℕ) := [(387,54),(873,111),(1386,168),(1899,235),(2502,310),(3177,395),(3942,482),(4725,579),(5598,672),(6435,775),(7245,866)]
theorem c190 : Valid 118757604 118757604 r190 :=
  segment (S := 7245) (initial := 0) r190 (by decide) (by simp) (by decide +kernel)

def r191 : List (ℕ × ℕ) := [(378,44),(774,92),(1206,144),(1674,197),(2151,257),(2691,316),(3222,381),(3807,451),(4437,532),(5121,615)]
theorem c191 : Valid 118765785 118765785 r191 :=
  segment (S := 5121) (initial := 0) r191 (by decide) (by simp) (by decide +kernel)

def r192 : List (ℕ × ℕ) := [(342,39),(693,84),(1098,127),(1485,167),(1845,213),(2259,264),(2718,320),(3222,376),(3726,435),(3888,455)]
theorem c192 : Valid 118771698 118771698 r192 :=
  segment (S := 3888) (initial := 0) r192 (by decide) (by simp) (by decide +kernel)

def r193 : List (ℕ × ℕ) := [(144,17),(297,45),(549,73),(801,102),(1062,133),(1341,164),(1620,191),(1863,221),(2133,248),(2376,270),(2547,292)]
theorem c193 : Valid 118776135 118776135 r193 :=
  segment (S := 2547) (initial := 0) r193 (by decide) (by simp) (by decide +kernel)

def r194 : List (ℕ × ℕ) := [(81,8),(153,15),(216,20),(261,23),(288,28),(333,33),(378,36),(405,40),(441,47),(504,54),(567,62),(639,67),(684,76),(765,86),(855,95),(936,103),(1008,109),(1062,115)]
theorem c194 : Valid 118778907 118778907 r194 :=
  segment (S := 1062) (initial := 0) r194 (by decide) (by simp) (by decide +kernel)

def r195 : List (ℕ × ℕ) := [(9,1),(18,2),(27,3),(36,5),(54,10),(99,14),(135,17),(162,21),(198,24)]
theorem c195 : Valid 118780023 118780023 r195 :=
  segment (S := 198) (initial := 0) r195 (by decide) (by simp) (by decide +kernel)

def r196 : List (ℕ × ℕ) := [(9,2),(27,3),(36,5)]
theorem c196 : Valid 118780248 118780248 r196 :=
  segment (S := 36) (initial := 0) r196 (by decide) (by simp) (by decide +kernel)

def r197 : List (ℕ × ℕ) := [(9,1),(18,3),(36,5),(54,7),(72,8),(81,10),(99,13),(126,16)]
theorem c197 : Valid 118780302 118780302 r197 :=
  segment (S := 126) (initial := 0) r197 (by decide) (by simp) (by decide +kernel)

def r198 : List (ℕ × ℕ) := [(36,4),(72,6),(90,9),(117,14),(162,23)]
theorem c198 : Valid 118780455 118780455 r198 :=
  segment (S := 162) (initial := 0) r198 (by decide) (by simp) (by decide +kernel)

def r199 : List (ℕ × ℕ) := [(36,4),(72,11),(135,19),(207,24),(252,29),(297,32),(324,35),(351,38),(378,40),(396,43),(423,46),(450,52),(504,60),(576,69),(657,80),(756,94),(792,98)]
theorem c199 : Valid 118780698 118780698 r199 :=
  segment (S := 792) (initial := 0) r199 (by decide) (by simp) (by decide +kernel)

def r200 : List (ℕ × ℕ) := [(81,12),(189,30),(351,51),(540,68),(648,78)]
theorem c200 : Valid 118781580 118781580 r200 :=
  segment (S := 648) (initial := 0) r200 (by decide) (by simp) (by decide +kernel)

def r201 : List (ℕ × ℕ) := [(63,7),(126,15),(198,25),(288,35),(378,50),(513,72),(711,97),(873,121)]
theorem c201 : Valid 118782363 118782363 r201 :=
  segment (S := 873) (initial := 0) r201 (by decide) (by simp) (by decide +kernel)

def r202 : List (ℕ × ℕ) := [(153,15),(288,30),(423,45),(558,58),(675,71),(792,85),(846,93)]
theorem c202 : Valid 118783515 118783515 r202 :=
  segment (S := 846) (initial := 0) r202 (by decide) (by simp) (by decide +kernel)

def r203 : List (ℕ × ℕ) := [(9,2),(27,4),(45,7),(72,12),(117,21),(198,33),(306,43),(396,54),(495,67),(612,83),(657,92)]
theorem c203 : Valid 118784505 118784505 r203 :=
  segment (S := 657) (initial := 0) r203 (by decide) (by simp) (by decide +kernel)

def r204 : List (ℕ × ℕ) := [(99,10),(189,20),(279,30),(369,36),(423,39),(432,39)]
theorem c204 : Valid 118785342 118785342 r204 :=
  segment (S := 432) (initial := 0) r204 (by decide) (by simp) (by decide +kernel)

def r205 : List (ℕ × ℕ) := [(524286,61431)]
theorem c205 : Valid 122529758 122529758 r205 :=
  segment (S := 524286) (initial := 0) r205 (by decide) (by simp) (by decide +kernel)

def r206 : List (ℕ × ℕ) := [(524286,122934)]
theorem c206 : Valid 122529758 123054044 r206 :=
  segment (S := 524286) (initial := 61431) r206 (by decide) (c205 (524286,61431) (by decide)) (by decide +kernel)

def r207 : List (ℕ × ℕ) := [(524286,184450)]
theorem c207 : Valid 122529758 123578330 r207 :=
  segment (S := 524286) (initial := 122934) r207 (by decide) (c206 (524286,122934) (by decide)) (by decide +kernel)

def r208 : List (ℕ × ℕ) := [(524286,246100)]
theorem c208 : Valid 122529758 124102616 r208 :=
  segment (S := 524286) (initial := 184450) r208 (by decide) (c207 (524286,184450) (by decide)) (by decide +kernel)

def r209 : List (ℕ × ℕ) := [(357333,288047)]
theorem c209 : Valid 122529758 124626902 r209 :=
  segment (S := 357333) (initial := 246100) r209 (by decide) (c208 (524286,246100) (by decide)) (by decide +kernel)

def r210 : List (ℕ × ℕ) := [(524286,61637)]
theorem c210 : Valid 129328167 129328167 r210 :=
  segment (S := 524286) (initial := 0) r210 (by decide) (by simp) (by decide +kernel)

def r211 : List (ℕ × ℕ) := [(524286,123159)]
theorem c211 : Valid 129328167 129852453 r211 :=
  segment (S := 524286) (initial := 61637) r211 (by decide) (c210 (524286,61637) (by decide)) (by decide +kernel)

def r212 : List (ℕ × ℕ) := [(524286,184927)]
theorem c212 : Valid 129328167 130376739 r212 :=
  segment (S := 524286) (initial := 123159) r212 (by decide) (c211 (524286,123159) (by decide)) (by decide +kernel)

def r213 : List (ℕ × ℕ) := [(524286,246696)]
theorem c213 : Valid 129328167 130901025 r213 :=
  segment (S := 524286) (initial := 184927) r213 (by decide) (c212 (524286,184927) (by decide)) (by decide +kernel)

def r214 : List (ℕ × ℕ) := [(524286,308130)]
theorem c214 : Valid 129328167 131425311 r214 :=
  segment (S := 524286) (initial := 246696) r214 (by decide) (c213 (524286,246696) (by decide)) (by decide +kernel)

def r215 : List (ℕ × ℕ) := [(115017,321565)]
theorem c215 : Valid 129328167 131949597 r215 :=
  segment (S := 115017) (initial := 308130) r215 (by decide) (c214 (524286,308130) (by decide)) (by decide +kernel)

def r216 : List (ℕ × ℕ) := [(524286,61737)]
theorem c216 : Valid 135955348 135955348 r216 :=
  segment (S := 524286) (initial := 0) r216 (by decide) (by simp) (by decide +kernel)

def r217 : List (ℕ × ℕ) := [(524286,123617)]
theorem c217 : Valid 135955348 136479634 r217 :=
  segment (S := 524286) (initial := 61737) r217 (by decide) (c216 (524286,61737) (by decide)) (by decide +kernel)

def r218 : List (ℕ × ℕ) := [(524286,185357)]
theorem c218 : Valid 135955348 137003920 r218 :=
  segment (S := 524286) (initial := 123617) r218 (by decide) (c217 (524286,123617) (by decide)) (by decide +kernel)

def r219 : List (ℕ × ℕ) := [(524286,247215)]
theorem c219 : Valid 135955348 137528206 r219 :=
  segment (S := 524286) (initial := 185357) r219 (by decide) (c218 (524286,185357) (by decide)) (by decide +kernel)

def r220 : List (ℕ × ℕ) := [(524286,309021)]
theorem c220 : Valid 135955348 138052492 r220 :=
  segment (S := 524286) (initial := 247215) r220 (by decide) (c219 (524286,247215) (by decide)) (by decide +kernel)

def r221 : List (ℕ × ℕ) := [(433438,360082)]
theorem c221 : Valid 135955348 138576778 r221 :=
  segment (S := 433438) (initial := 309021) r221 (by decide) (c220 (524286,309021) (by decide)) (by decide +kernel)

def r222 : List (ℕ × ℕ) := [(524286,61701)]
theorem c222 : Valid 142386573 142386573 r222 :=
  segment (S := 524286) (initial := 0) r222 (by decide) (by simp) (by decide +kernel)

def r223 : List (ℕ × ℕ) := [(524286,123521)]
theorem c223 : Valid 142386573 142910859 r223 :=
  segment (S := 524286) (initial := 61701) r223 (by decide) (c222 (524286,61701) (by decide)) (by decide +kernel)

def r224 : List (ℕ × ℕ) := [(524286,185446)]
theorem c224 : Valid 142386573 143435145 r224 :=
  segment (S := 524286) (initial := 123521) r224 (by decide) (c223 (524286,123521) (by decide)) (by decide +kernel)

def r225 : List (ℕ × ℕ) := [(524286,247359)]
theorem c225 : Valid 142386573 143959431 r225 :=
  segment (S := 524286) (initial := 185446) r225 (by decide) (c224 (524286,185446) (by decide)) (by decide +kernel)

def r226 : List (ℕ × ℕ) := [(524286,309320)]
theorem c226 : Valid 142386573 144483717 r226 :=
  segment (S := 524286) (initial := 247359) r226 (by decide) (c225 (524286,247359) (by decide)) (by decide +kernel)

def r227 : List (ℕ × ℕ) := [(524286,371085)]
theorem c227 : Valid 142386573 145008003 r227 :=
  segment (S := 524286) (initial := 309320) r227 (by decide) (c226 (524286,309320) (by decide)) (by decide +kernel)

def r228 : List (ℕ × ℕ) := [(275063,403489)]
theorem c228 : Valid 142386573 145532289 r228 :=
  segment (S := 275063) (initial := 371085) r228 (by decide) (c227 (524286,371085) (by decide)) (by decide +kernel)

def r229 : List (ℕ × ℕ) := [(524286,61847)]
theorem c229 : Valid 148605339 148605339 r229 :=
  segment (S := 524286) (initial := 0) r229 (by decide) (by simp) (by decide +kernel)

def r230 : List (ℕ × ℕ) := [(524286,123723)]
theorem c230 : Valid 148605339 149129625 r230 :=
  segment (S := 524286) (initial := 61847) r230 (by decide) (c229 (524286,61847) (by decide)) (by decide +kernel)

def r231 : List (ℕ × ℕ) := [(524286,185713)]
theorem c231 : Valid 148605339 149653911 r231 :=
  segment (S := 524286) (initial := 123723) r231 (by decide) (c230 (524286,123723) (by decide)) (by decide +kernel)

def r232 : List (ℕ × ℕ) := [(524286,247732)]
theorem c232 : Valid 148605339 150178197 r232 :=
  segment (S := 524286) (initial := 185713) r232 (by decide) (c231 (524286,185713) (by decide)) (by decide +kernel)

def r233 : List (ℕ × ℕ) := [(524286,309627)]
theorem c233 : Valid 148605339 150702483 r233 :=
  segment (S := 524286) (initial := 247732) r233 (by decide) (c232 (524286,247732) (by decide)) (by decide +kernel)

def r234 : List (ℕ × ℕ) := [(524286,371518)]
theorem c234 : Valid 148605339 151226769 r234 :=
  segment (S := 524286) (initial := 309627) r234 (by decide) (c233 (524286,309627) (by decide)) (by decide +kernel)

def r235 : List (ℕ × ℕ) := [(524286,433450)]
theorem c235 : Valid 148605339 151751055 r235 :=
  segment (S := 524286) (initial := 371518) r235 (by decide) (c234 (524286,371518) (by decide)) (by decide +kernel)

def r236 : List (ℕ × ℕ) := [(163144,452811)]
theorem c236 : Valid 148605339 152275341 r236 :=
  segment (S := 163144) (initial := 433450) r236 (by decide) (c235 (524286,433450) (by decide)) (by decide +kernel)

def r237 : List (ℕ × ℕ) := [(524286,61996)]
theorem c237 : Valid 154594405 154594405 r237 :=
  segment (S := 524286) (initial := 0) r237 (by decide) (by simp) (by decide +kernel)

def r238 : List (ℕ × ℕ) := [(524286,123901)]
theorem c238 : Valid 154594405 155118691 r238 :=
  segment (S := 524286) (initial := 61996) r238 (by decide) (c237 (524286,61996) (by decide)) (by decide +kernel)

def r239 : List (ℕ × ℕ) := [(524286,185886)]
theorem c239 : Valid 154594405 155642977 r239 :=
  segment (S := 524286) (initial := 123901) r239 (by decide) (c238 (524286,123901) (by decide)) (by decide +kernel)

def r240 : List (ℕ × ℕ) := [(524286,248018)]
theorem c240 : Valid 154594405 156167263 r240 :=
  segment (S := 524286) (initial := 185886) r240 (by decide) (c239 (524286,185886) (by decide)) (by decide +kernel)

def r241 : List (ℕ × ℕ) := [(524286,309986)]
theorem c241 : Valid 154594405 156691549 r241 :=
  segment (S := 524286) (initial := 248018) r241 (by decide) (c240 (524286,248018) (by decide)) (by decide +kernel)

def r242 : List (ℕ × ℕ) := [(524286,371914)]
theorem c242 : Valid 154594405 157215835 r242 :=
  segment (S := 524286) (initial := 309986) r242 (by decide) (c241 (524286,309986) (by decide)) (by decide +kernel)

def r243 : List (ℕ × ℕ) := [(524286,433912)]
theorem c243 : Valid 154594405 157740121 r243 :=
  segment (S := 524286) (initial := 371914) r243 (by decide) (c242 (524286,371914) (by decide)) (by decide +kernel)

def r244 : List (ℕ × ℕ) := [(524286,495937)]
theorem c244 : Valid 154594405 158264407 r244 :=
  segment (S := 524286) (initial := 433912) r244 (by decide) (c243 (524286,433912) (by decide)) (by decide +kernel)

def r245 : List (ℕ × ℕ) := [(107417,508694)]
theorem c245 : Valid 154594405 158788693 r245 :=
  segment (S := 107417) (initial := 495937) r245 (by decide) (c244 (524286,495937) (by decide)) (by decide +kernel)

def r246 : List (ℕ × ℕ) := [(524286,61990)]
theorem c246 : Valid 160338751 160338751 r246 :=
  segment (S := 524286) (initial := 0) r246 (by decide) (by simp) (by decide +kernel)

def r247 : List (ℕ × ℕ) := [(524286,124083)]
theorem c247 : Valid 160338751 160863037 r247 :=
  segment (S := 524286) (initial := 61990) r247 (by decide) (c246 (524286,61990) (by decide)) (by decide +kernel)

def r248 : List (ℕ × ℕ) := [(524286,186182)]
theorem c248 : Valid 160338751 161387323 r248 :=
  segment (S := 524286) (initial := 124083) r248 (by decide) (c247 (524286,124083) (by decide)) (by decide +kernel)

def r249 : List (ℕ × ℕ) := [(524286,248158)]
theorem c249 : Valid 160338751 161911609 r249 :=
  segment (S := 524286) (initial := 186182) r249 (by decide) (c248 (524286,186182) (by decide)) (by decide +kernel)

def r250 : List (ℕ × ℕ) := [(524286,310283)]
theorem c250 : Valid 160338751 162435895 r250 :=
  segment (S := 524286) (initial := 248158) r250 (by decide) (c249 (524286,248158) (by decide)) (by decide +kernel)

def r251 : List (ℕ × ℕ) := [(524286,372399)]
theorem c251 : Valid 160338751 162960181 r251 :=
  segment (S := 524286) (initial := 310283) r251 (by decide) (c250 (524286,310283) (by decide)) (by decide +kernel)

def r252 : List (ℕ × ℕ) := [(524286,434572)]
theorem c252 : Valid 160338751 163484467 r252 :=
  segment (S := 524286) (initial := 372399) r252 (by decide) (c251 (524286,372399) (by decide)) (by decide +kernel)

def r253 : List (ℕ × ℕ) := [(524286,496548)]
theorem c253 : Valid 160338751 164008753 r253 :=
  segment (S := 524286) (initial := 434572) r253 (by decide) (c252 (524286,434572) (by decide)) (by decide +kernel)

def r254 : List (ℕ × ℕ) := [(524286,558635)]
theorem c254 : Valid 160338751 164533039 r254 :=
  segment (S := 524286) (initial := 496548) r254 (by decide) (c253 (524286,496548) (by decide)) (by decide +kernel)

def r255 : List (ℕ × ℕ) := [(114019,572071)]
theorem c255 : Valid 160338751 165057325 r255 :=
  segment (S := 114019) (initial := 558635) r255 (by decide) (c254 (524286,558635) (by decide)) (by decide +kernel)

def r256 : List (ℕ × ℕ) := [(140400,16823),(300219,36077),(483132,58011),(524286,62943)]
theorem c256 : Valid 274056250 274056250 r256 :=
  segment (S := 524286) (initial := 0) r256 (by decide) (by simp) (by decide +kernel)

def r257 : List (ℕ × ℕ) := [(167219,83073),(405308,111727),(524286,126055)]
theorem c257 : Valid 274056250 274580536 r257 :=
  segment (S := 524286) (initial := 62943) r257 (by decide) (c256 (524286,62943) (by decide)) (by decide +kernel)

def r258 : List (ℕ × ℕ) := [(153235,144462),(464217,181957),(524286,189135)]
theorem c258 : Valid 274056250 275104822 r258 :=
  segment (S := 524286) (initial := 126055) r258 (by decide) (c257 (524286,126055) (by decide)) (by decide +kernel)

def r259 : List (ℕ × ℕ) := [(296134,224683),(524286,252189)]
theorem c259 : Valid 274056250 275629108 r259 :=
  segment (S := 524286) (initial := 189135) r259 (by decide) (c258 (524286,189135) (by decide)) (by decide +kernel)

def r260 : List (ℕ × ℕ) := [(177745,273478),(524286,315242)]
theorem c260 : Valid 274056250 276153394 r260 :=
  segment (S := 524286) (initial := 252189) r260 (by decide) (c259 (524286,252189) (by decide)) (by decide +kernel)

def r261 : List (ℕ × ℕ) := [(117011,329331),(524286,378160)]
theorem c261 : Valid 274056250 276677680 r261 :=
  segment (S := 524286) (initial := 315242) r261 (by decide) (c260 (524286,315242) (by decide)) (by decide +kernel)

def r262 : List (ℕ × ℕ) := [(123329,392925),(524286,441179)]
theorem c262 : Valid 274056250 277201966 r262 :=
  segment (S := 524286) (initial := 378160) r262 (by decide) (c261 (524286,378160) (by decide)) (by decide +kernel)

def r263 : List (ℕ × ℕ) := [(203186,465495),(524286,504132)]
theorem c263 : Valid 274056250 277726252 r263 :=
  segment (S := 524286) (initial := 441179) r263 (by decide) (c262 (524286,441179) (by decide)) (by decide +kernel)

def r264 : List (ℕ × ℕ) := [(368315,548355),(524286,567036)]
theorem c264 : Valid 274056250 278250538 r264 :=
  segment (S := 524286) (initial := 504132) r264 (by decide) (c263 (524286,504132) (by decide)) (by decide +kernel)

def r265 : List (ℕ × ℕ) := [(524286,630059)]
theorem c265 : Valid 274056250 278774824 r265 :=
  segment (S := 524286) (initial := 567036) r265 (by decide) (c264 (524286,567036) (by decide)) (by decide +kernel)

def r266 : List (ℕ × ℕ) := [(106913,642963),(172111,650808)]
theorem c266 : Valid 274056250 279299110 r266 :=
  segment (S := 172111) (initial := 630059) r266 (by decide) (c265 (524286,630059) (by decide)) (by decide +kernel)

def r267 : List (ℕ × ℕ) := [(86953,10524),(186931,22471),(300428,36070),(429618,51484),(524286,62911)]
theorem c267 : Valid 280304799 280304799 r267 :=
  segment (S := 524286) (initial := 0) r267 (by decide) (by simp) (by decide +kernel)

def r268 : List (ℕ × ℕ) := [(51765,69123),(219336,89377),(411749,112491),(524286,126009)]
theorem c268 : Valid 280304799 280829085 r268 :=
  segment (S := 524286) (initial := 62911) r268 (by decide) (c267 (524286,62911) (by decide)) (by decide +kernel)

def r269 : List (ℕ × ℕ) := [(107046,138812),(357095,168860),(524286,188983)]
theorem c269 : Valid 280304799 281353371 r269 :=
  segment (S := 524286) (initial := 126009) r269 (by decide) (c268 (524286,126009) (by decide)) (by decide +kernel)

def r270 : List (ℕ × ℕ) := [(118265,203229),(444771,242309),(524286,251891)]
theorem c270 : Valid 280304799 281877657 r270 :=
  segment (S := 524286) (initial := 188983) r270 (by decide) (c269 (524286,188983) (by decide)) (by decide +kernel)

def r271 : List (ℕ × ℕ) := [(291745,287050),(524286,315020)]
theorem c271 : Valid 280304799 282401943 r271 :=
  segment (S := 524286) (initial := 251891) r271 (by decide) (c270 (524286,251891) (by decide)) (by decide +kernel)

def r272 : List (ℕ × ℕ) := [(192498,338157),(524286,377863)]
theorem c272 : Valid 280304799 282926229 r272 :=
  segment (S := 524286) (initial := 315020) r272 (by decide) (c271 (524286,315020) (by decide)) (by decide +kernel)

def r273 : List (ℕ × ℕ) := [(153729,396383),(524286,440884)]
theorem c273 : Valid 280304799 283450515 r273 :=
  segment (S := 524286) (initial := 377863) r273 (by decide) (c272 (524286,377863) (by decide)) (by decide +kernel)

def r274 : List (ℕ × ℕ) := [(182590,462897),(221910,467595)]
theorem c274 : Valid 280304799 283974801 r274 :=
  segment (S := 221910) (initial := 440884) r274 (by decide) (c273 (524286,440884) (by decide)) (by decide +kernel)

def r275 : List (ℕ × ℕ) := [(60277,7238),(129038,15455),(207100,24767),(295564,35415),(396720,47504),(511565,61323),(524286,62886)]
theorem c275 : Valid 284789274 284789274 r275 :=
  segment (S := 524286) (initial := 0) r275 (by decide) (by simp) (by decide +kernel)

def r276 : List (ℕ × ℕ) := [(118560,77099),(268432,95158),(439992,115764),(524286,125900)]
theorem c276 : Valid 284789274 285313560 r276 :=
  segment (S := 524286) (initial := 62886) r276 (by decide) (c275 (524286,62886) (by decide)) (by decide +kernel)

def r277 : List (ℕ × ℕ) := [(111463,139267),(334742,166118),(524286,188974)]
theorem c277 : Valid 284789274 285837846 r277 :=
  segment (S := 524286) (initial := 125900) r277 (by decide) (c276 (524286,125900) (by decide)) (by decide +kernel)

def r278 : List (ℕ × ℕ) := [(65540,196849),(357485,232010),(524286,252074)]
theorem c278 : Valid 284789274 286362132 r278 :=
  segment (S := 524286) (initial := 188974) r278 (by decide) (c277 (524286,188974) (by decide)) (by decide +kernel)

def r279 : List (ℕ × ℕ) := [(167228,272117),(524286,315057)]
theorem c279 : Valid 284789274 286886418 r279 :=
  segment (S := 524286) (initial := 252074) r279 (by decide) (c278 (524286,252074) (by decide)) (by decide +kernel)

def r280 : List (ℕ × ℕ) := [(23959,317946),(95579,326598)]
theorem c280 : Valid 284789274 287410704 r280 :=
  segment (S := 95579) (initial := 315057) r280 (by decide) (c279 (524286,315057) (by decide)) (by decide +kernel)

def r281 : List (ℕ × ℕ) := [(45667,5481),(97736,11720),(157007,18811),(224371,26941),(301606,36225),(389804,46900),(491217,59120),(524286,63058)]
theorem c281 : Valid 287952232 287952232 r281 :=
  segment (S := 524286) (initial := 0) r281 (by decide) (by simp) (by decide +kernel)

def r282 : List (ℕ × ℕ) := [(83021,73043),(215289,89029),(367156,107219),(524286,126077)]
theorem c282 : Valid 287952232 288476518 r282 :=
  segment (S := 524286) (initial := 63058) r282 (by decide) (c281 (524286,63058) (by decide)) (by decide +kernel)

def r283 : List (ℕ × ℕ) := [(15675,127918),(212316,151636),(437637,178630),(524286,189081)]
theorem c283 : Valid 287952232 289000804 r283 :=
  segment (S := 524286) (initial := 126077) r283 (by decide) (c282 (524286,126077) (by decide)) (by decide +kernel)

def r284 : List (ℕ × ℕ) := [(169794,209607),(294956,224606)]
theorem c284 : Valid 287952232 289525090 r284 :=
  segment (S := 294956) (initial := 189081) r284 (by decide) (c283 (524286,189081) (by decide)) (by decide +kernel)

def r285 : List (ℕ × ℕ) := [(31255,3824),(67583,8152),(108699,13099),(155695,18700),(208905,25164),(270313,32519),(340185,40930),(420090,50475),(510767,61368),(524286,62960)]
theorem c285 : Valid 290131656 290131656 r285 :=
  segment (S := 524286) (initial := 0) r285 (by decide) (by simp) (by decide +kernel)

def r286 : List (ℕ × ℕ) := [(89965,73832),(208373,88137),(344270,104433),(499082,123059),(524286,126103)]
theorem c286 : Valid 290131656 290655942 r286 :=
  segment (S := 524286) (initial := 62960) r286 (by decide) (c285 (524286,62960) (by decide)) (by decide +kernel)

def r287 : List (ℕ × ℕ) := [(151743,144383),(254001,156710)]
theorem c287 : Valid 290131656 291180228 r287 :=
  segment (S := 254001) (initial := 126103) r287 (by decide) (c286 (524286,126103) (by decide)) (by decide +kernel)

def r288 : List (ℕ × ℕ) := [(20197,2468),(43643,5316),(70699,8568),(101593,12364),(137655,16712),(178961,21693),(226280,27369),(280202,33865),(341914,41293),(412480,49731),(492641,59328),(524286,63145)]
theorem c288 : Valid 291651656 291651656 r288 :=
  segment (S := 524286) (initial := 0) r288 (by decide) (by simp) (by decide +kernel)

def r289 : List (ℕ × ℕ) := [(59527,70270),(163476,82802),(282530,97095),(387619,109695)]
theorem c289 : Valid 291651656 292175942 r289 :=
  segment (S := 387619) (initial := 63145) r289 (by decide) (c288 (524286,63145) (by decide)) (by decide +kernel)

def r290 : List (ℕ × ℕ) := [(15048,1823),(32367,3932),(52402,6352),(75392,9142),(101897,12322),(132107,15989),(166944,20183),(206787,24923),(251817,30317),(303060,36427),(361105,43357),(426940,51285),(502256,60332),(524286,62976)]
theorem c290 : Valid 292713955 292713955 r290 :=
  segment (S := 524286) (initial := 0) r290 (by decide) (by simp) (by decide +kernel)

def r291 : List (ℕ × ℕ) := [(63916,70738),(103370,75507)]
theorem c291 : Valid 292713955 293238241 r291 :=
  segment (S := 103370) (initial := 62976) r291 (by decide) (c290 (524286,62976) (by decide)) (by decide +kernel)

def r292 : List (ℕ × ℕ) := [(9576,1157),(20567,2491),(33240,3993),(47509,5663),(63374,7588),(81662,9810),(102771,12352),(126920,15255),(154498,18565),(185943,22343),(221834,26667),(262912,31658),(310327,37361),(364505,43870),(426341,51308),(435613,52429)]
theorem c292 : Valid 293446320 293446320 r292 :=
  segment (S := 435613) (initial := 0) r292 (by decide) (by simp) (by decide +kernel)

def r293 : List (ℕ × ℕ) := [(7809,947),(16806,1992),(26733,3212),(38323,4608),(51585,6204),(66747,7954),(83372,9984),(102657,12263),(124308,14905),(149407,17900),(177859,21314),(210292,25224),(247437,29659),(289570,34744),(298633,35826)]
theorem c293 : Valid 293953971 293953971 r293 :=
  segment (S := 298633) (initial := 0) r293 (by decide) (by simp) (by decide +kernel)

def r294 : List (ℕ × ℕ) := [(4684,541),(9823,1145),(15561,1833),(22097,2625),(29621,3492),(37858,4492),(47358,5637),(58235,6954),(70747,8436),(84826,10162),(101223,12172),(120318,14461),(142063,17096),(167096,20123),(195852,23616),(202360,24435)]
theorem c294 : Valid 294302127 294302127 r294 :=
  segment (S := 202360) (initial := 0) r294 (by decide) (by simp) (by decide +kernel)

def r295 : List (ℕ × ℕ) := [(3610,425),(7648,905),(12208,1458),(17461,2082),(23389,2794),(30153,3603),(37839,4525),(46598,5587),(56687,6822),(68419,8248),(81966,9847),(97157,11681),(114580,13776),(134482,16136),(146424,17587)]
theorem c295 : Valid 294538943 294538943 r295 :=
  segment (S := 146424) (initial := 0) r295 (by decide) (by simp) (by decide +kernel)

def r296 : List (ℕ × ℕ) := [(2574,301),(5434,637),(8626,1013),(12198,1457),(16416,1975),(21337,2574),(27027,3267),(33611,4055),(41097,4925),(49362,5931),(58919,7043),(69483,8340),(81804,9806),(95731,11482),(102885,12336)]
theorem c296 : Valid 294709630 294709630 r296 :=
  segment (S := 102885) (initial := 0) r296 (by decide) (by simp) (by decide +kernel)

def r297 : List (ℕ × ℕ) := [(1625,198),(3506,412),(5539,682),(8104,998),(11106,1354),(14488,1749),(18240,2181),(22344,2702),(27294,3285),(32832,3967),(39311,4717),(46436,5584),(54673,6601),(64334,7733),(71307,8583)]
theorem c297 : Valid 294829396 294829396 r297 :=
  segment (S := 71307) (initial := 0) r297 (by decide) (by simp) (by decide +kernel)

def r298 : List (ℕ × ℕ) := [(656,79),(1406,167),(2242,276),(3278,391),(4370,532),(5710,700),(7306,909),(9291,1157),(11647,1429),(14231,1749),(17271,2134),(20929,2576),(25128,3115),(30248,3709),(35891,4374),(42209,5153),(49609,6042),(52260,6357)]
theorem c298 : Valid 294912559 294912559 r298 :=
  segment (S := 52260) (initial := 0) r298 (by decide) (by simp) (by decide +kernel)

def r299 : List (ℕ × ℕ) := [(1064,124),(2242,270),(3629,442),(5263,638),(7125,848),(9120,1080),(11324,1348),(13870,1664),(16872,2025),(20302,2443),(24273,2914),(28747,3468),(34010,4109),(37763,4535)]
theorem c299 : Valid 294973606 294973606 r299 :=
  segment (S := 37763) (initial := 0) r299 (by decide) (by simp) (by decide +kernel)

def r300 : List (ℕ × ℕ) := [(541,67),(1178,133),(1805,199),(2432,288),(3277,386),(4208,493),(5225,621),(6441,753),(7695,913),(9215,1091),(10906,1304),(12929,1550),(15266,1840),(18021,2166),(21118,2549),(24757,2998),(26277,3180)]
theorem c300 : Valid 295017753 295017753 r300 :=
  segment (S := 26277) (initial := 0) r300 (by decide) (by simp) (by decide +kernel)

def r301 : List (ℕ × ℕ) := [(124,15),(266,30),(409,47),(570,67),(760,83),(912,101),(1083,123),(1292,157),(1615,189),(1919,221),(2223,265),(2641,308),(3050,345),(3401,390),(3829,434),(4247,479),(4674,526),(5121,573),(5567,630),(6109,692),(6698,769),(7429,854),(8237,948),(9130,1059),(10184,1184),(11372,1342),(12873,1508),(14450,1697),(16245,1912),(18288,2166),(20701,2461),(20872,2476)]
theorem c301 : Valid 295048504 295048504 r301 :=
  segment (S := 20872) (initial := 0) r301 (by decide) (by simp) (by decide +kernel)

def r302 : List (ℕ × ℕ) := [(66,9),(152,21),(266,33),(380,50),(541,68),(712,88),(902,110),(1111,127),(1273,142),(1415,163),(1615,184),(1814,211),(2071,238),(2327,271),(2641,306),(2973,347),(3363,394),(3809,455),(4389,521),(5016,595),(5719,684),(6564,776),(7438,889),(8512,1031),(9861,1191),(11381,1367),(13053,1563),(13414,1601)]
theorem c302 : Valid 295072150 295072150 r302 :=
  segment (S := 13414) (initial := 0) r302 (by decide) (by simp) (by decide +kernel)

def r303 : List (ℕ × ℕ) := [(114,16),(266,38),(475,65),(731,95),(1016,128),(1330,159),(1624,193),(1947,235),(2346,279),(2764,334),(3287,388),(3800,449),(4379,526),(5111,614),(5947,713),(6887,827),(7704,940)]
theorem c303 : Valid 295087426 295087426 r303 :=
  segment (S := 7704) (initial := 0) r303 (by decide) (by simp) (by decide +kernel)

def r304 : List (ℕ × ℕ) := [(180,25),(418,54),(693,87),(1007,130),(1415,173),(1824,213),(2204,260),(2650,317),(3192,377),(3762,445),(4408,526),(5073,609)]
theorem c304 : Valid 295096470 295096470 r304 :=
  segment (S := 5073) (initial := 0) r304 (by decide) (by simp) (by decide +kernel)

def r305 : List (ℕ × ℕ) := [(152,21),(351,44),(570,71),(826,101),(1111,136),(1444,177),(1833,222),(2261,278),(2793,346),(3439,419),(4132,497),(4256,509)]
theorem c305 : Valid 295102436 295102436 r305 :=
  segment (S := 4256) (initial := 0) r305 (by decide) (by simp) (by decide +kernel)

def r306 : List (ℕ × ℕ) := [(57,11),(162,31),(352,56),(589,87),(884,125),(1245,161),(1587,209),(2043,272),(2641,339),(2869,367)]
theorem c306 : Valid 295107423 295107423 r306 :=
  segment (S := 2869) (initial := 0) r306 (by decide) (by simp) (by decide +kernel)

def r307 : List (ℕ × ℕ) := [(28,4),(66,9),(114,16),(180,22),(237,32),(332,46),(465,60),(598,75),(741,91),(893,104),(1016,115),(1121,128),(1244,139),(1349,150),(1453,159),(1539,172),(1662,189),(1824,207),(1995,230),(2213,257),(2470,292),(2802,328),(2878,338)]
theorem c307 : Valid 295110967 295110967 r307 :=
  segment (S := 2878) (initial := 0) r307 (by decide) (by simp) (by decide +kernel)

def r308 : List (ℕ × ℕ) := [(86,9),(171,17),(247,27),(342,41),(475,56),(618,73),(779,90),(941,103),(1064,119),(1216,136),(1378,155),(1558,175),(1615,180)]
theorem c308 : Valid 295114206 295114206 r308 :=
  segment (S := 1615) (initial := 0) r308 (by decide) (by simp) (by decide +kernel)

def r309 : List (ℕ × ℕ) := [(38,6),(95,14),(171,23),(256,29),(313,36),(380,44),(456,52),(532,62),(627,74),(741,87),(845,99)]
theorem c309 : Valid 295116002 295116002 r309 :=
  segment (S := 845) (initial := 0) r309 (by decide) (by simp) (by decide +kernel)

def r310 : List (ℕ × ℕ) := [(38,2),(57,3),(67,5),(86,6),(95,7),(105,9),(124,13),(162,16),(190,20),(228,23),(257,29),(314,37),(390,45),(466,56),(570,73),(599,77)]
theorem c310 : Valid 295116980 295116980 r310 :=
  segment (S := 599) (initial := 0) r310 (by decide) (by simp) (by decide +kernel)

def r311 : List (ℕ × ℕ) := [(47,8),(123,16),(199,24),(275,33),(361,39),(418,45),(475,51),(532,58),(598,67),(646,76)]
theorem c311 : Valid 295117712 295117712 r311 :=
  segment (S := 646) (initial := 0) r311 (by decide) (by simp) (by decide +kernel)

def r312 : List (ℕ × ℕ) := [(19,2),(38,4),(57,7),(86,11),(124,15),(162,18),(190,21),(219,23),(238,26)]
theorem c312 : Valid 295118481 295118481 r312 :=
  segment (S := 238) (initial := 0) r312 (by decide) (by simp) (by decide +kernel)

def r313 : List (ℕ × ℕ) := [(115,16)]
theorem c313 : Valid 295118766 295118766 r313 :=
  segment (S := 115) (initial := 0) r313 (by decide) (by simp) (by decide +kernel)

end W854.SparseAllWindows
