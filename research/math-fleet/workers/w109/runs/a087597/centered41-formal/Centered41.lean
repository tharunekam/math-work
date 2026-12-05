import Init

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A087597.Centered41

/-- Last digit, exact weighted difference, and current input digit sum modulo three. -/
structure St where
  last : Nat
  k : Int
  r : Nat
  deriving BEq, DecidableEq, Inhabited, Repr

def start (b : Nat) : St := ⟨b, -(b : Int), b % 3⟩

def advance (s : St) (a : Nat) : St :=
  ⟨a, 10 * s.k + 1681 * (((s.last : Int) - (a : Int)).natAbs : Int) - (a : Int),
    (s.r + a) % 3⟩

def supports : Nat → Nat → List Int
  | 0, 0 => [-1649,-1570,-1457,-1440,-1428,-1392,-1366,-1353,-1350,-1337,-1314,-1310,-1299,-1258,-1181,-1131,-1122,-969,-957,-883,-830,-758,-754,-748,-696,-569,-512,-432,-430,-377,-352,-253,-235,-190,-157,-144,-135,-131,-83,-43,-19,1]
  | 0, 1 => [-1633,-1628,-1482,-1476,-1440,-1380,-1363,-1353,-1344,-1324,-1258,-1137,-969,-957,-896,-883,-876,-849,-803,-796,-740,-606,-533,-519,-277,-235,-144,-138,-74]
  | 0, 2 => [-1667,-1641,-1631,-1502,-1440,-1350,-1314,-1259,-1258,-1122,-1119,-1014,-957,-921,-883,-766,-760,-738,-645,-416,-371,-305,-292,-222,-210,-144,-135,-76,-21]
  | 1, 0 => [-1644,-1597,-1554,-1507,-1475,-1426,-1370,-1310,-1240,-1226,-1185,-1064,-1048,-1017,-1016,-1010,-917,-890,-830,-817,-759,-725,-675,-668,-614,-561,-545,-540,-420,-410,-333,-298,-265,-225,-170,-168,-146,-140,-111,-56]
  | 1, 1 => [-1681,-1670,-1558,-1461,-1440,-1434,-1419,-1401,-1370,-1226,-1187,-1116,-1111,-1085,-1019,-998,-954,-850,-820,-819,-817,-725,-675,-670,-623,-613,-561,-540,-517,-455,-265,-253,-220,-146,-1]
  | 1, 2 => [-1629,-1565,-1461,-1436,-1416,-1377,-1226,-1126,-1116,-1090,-1064,-1059,-1045,-1017,-1010,-907,-890,-830,-820,-817,-670,-668,-614,-440,-436,-403,-294,-280,-56,-11]
  | 2, 0 => [-1679,-1637,-1598,-1360,-1352,-1222,-1221,-1141,-1079,-1047,-1028,-980,-971,-912,-851,-818,-802,-767,-750,-625,-521,-479,-462,-412,-411,-335,-312,-305,-250,-222,-122,-80,-46,-18,-12,-8,-1]
  | 2, 1 => [-1640,-1602,-1261,-1222,-1216,-1135,-1121,-1096,-1047,-1018,-822,-800,-770,-767,-755,-625,-499,-462,-350,-269,-257,-251,-250,-212,-196,-135,-122,-91,-80,-46,-41,-31,-22,-12,-1]
  | 2, 2 => [-1651,-1617,-1489,-1360,-1345,-1301,-1236,-1230,-1222,-1098,-1080,-1047,-988,-971,-960,-940,-908,-838,-802,-766,-731,-640,-571,-559,-509,-462,-410,-299,-269,-257,-251,-209,-185,-182,-160,-122,-82,-46,-21,-12,-2,-1]
  | 3, 0 => [-1672,-1620,-1579,-1528,-1522,-1520,-1489,-1479,-1442,-1400,-1372,-1198,-1049,-1039,-993,-968,-941,-852,-841,-839,-822,-803,-783,-752,-741,-707,-650,-638,-600,-542,-520,-478,-438,-418,-333,-241,-193,-99,-80,-78,-33,-19,-3]
  | 3, 1 => [-1673,-1662,-1627,-1551,-1517,-1503,-1479,-1462,-1309,-1293,-1198,-1191,-1039,-1029,-1020,-1012,-941,-939,-892,-852,-832,-822,-810,-778,-752,-722,-697,-678,-618,-600,-532,-499,-442,-290,-282,-209,-168,-167,-150,-129]
  | 3, 2 => [-1673,-1670,-1627,-1479,-1449,-1423,-1410,-1378,-1312,-1309,-1198,-1181,-1041,-1020,-1012,-1001,-989,-968,-941,-892,-880,-832,-697,-678,-671,-600,-412,-193,-177,-172,-171,-168,-167,-142,-19]
  | 4, 0 => [-1680,-1661,-1652,-1641,-1611,-1592,-1473,-1424,-1314,-1262,-1202,-1194,-1101,-940,-880,-849,-809,-742,-660,-604,-472,-459,-444,-400,-320,-253,-243,-93,-43,-34,-33,-31,-3]
  | 4, 1 => [-1653,-1652,-1641,-1639,-1589,-1580,-1432,-1331,-1320,-1262,-1101,-1089,-1050,-934,-860,-820,-762,-760,-752,-733,-571,-472,-434,-411,-361,-344,-334,-314,-253,-243,-240,-221,-71,-53,-34,-4]
  | 4, 2 => [-1661,-1632,-1592,-1473,-1392,-1331,-1310,-1262,-1240,-1223,-1209,-1191,-1143,-1091,-1060,-1039,-1020,-749,-714,-680,-609,-571,-534,-521,-500,-413,-361,-344,-142,-131,-119,-60,-44,-3]
  | 5, 0 => [-1664,-1633,-1531,-1481,-1471,-1464,-1451,-1441,-1290,-1212,-1203,-1170,-1154,-1125,-1063,-1042,-864,-854,-791,-754,-724,-653,-560,-555,-534,-531,-525,-430,-360,-192,-173,-90,-31,-12]
  | 5, 1 => [-1673,-1581,-1531,-1481,-1451,-1372,-1362,-1255,-1170,-1035,-1032,-864,-810,-774,-763,-754,-672,-612,-552,-491,-430,-315,-112,-55,-52]
  | 5, 2 => [-1581,-1531,-1524,-1491,-1464,-1451,-1423,-1403,-1290,-1212,-1170,-1102,-1042,-1023,-905,-871,-854,-832,-823,-774,-764,-754,-554,-531,-454,-430,-353,-315,-192,-172,-125,-103,-31,-5]
  | 6, 0 => [-1654,-1636,-1614,-1494,-1463,-1462,-1414,-1365,-1364,-1343,-1302,-1234,-1230,-1214,-1140,-1084,-1023,-963,-952,-855,-782,-771,-763,-756,-666,-656,-644,-564,-556,-501,-383,-314,-245,-244,-223,-213,-163,-75,-66,-65,-55,-6]
  | 6, 1 => [-1654,-1614,-1581,-1533,-1502,-1475,-1404,-1364,-1290,-1282,-1143,-1141,-1023,-1016,-984,-982,-963,-953,-952,-884,-846,-832,-775,-754,-674,-673,-585,-564,-495,-475,-283,-254,-101,-84]
  | 6, 2 => [-1673,-1662,-1654,-1644,-1475,-1444,-1404,-1302,-1140,-1110,-1023,-983,-963,-942,-855,-846,-774,-671,-606,-592,-564,-501,-495,-456,-383,-254,-245,-243,-84,-60,-45]
  | 7, 0 => [-1603,-1482,-1425,-1380,-1376,-1312,-1265,-1202,-1185,-1181,-1117,-1081,-1076,-1054,-1035,-1002,-945,-866,-830,-821,-820,-777,-776,-756,-682,-674,-637,-561,-526,-511,-476,-371,-346,-304,-253,-175,-174,-125,-91,-63,-21]
  | 7, 1 => [-1673,-1610,-1564,-1503,-1466,-1402,-1380,-1340,-1313,-1312,-1265,-1257,-1230,-1165,-1113,-1004,-945,-917,-820,-803,-776,-775,-766,-722,-693,-685,-637,-561,-556,-456,-401,-353,-245,-226,-217,-215,-112,-91,-81,-50,-21,-7]
  | 7, 2 => [-1680,-1603,-1555,-1503,-1480,-1383,-1265,-1156,-1127,-1081,-1076,-1063,-1035,-1031,-945,-917,-866,-820,-817,-803,-771,-674,-665,-507,-503,-253,-217,-111,-77,-63]
  | 8, 0 => [-1596,-1484,-1457,-1396,-1388,-1380,-1320,-1272,-1132,-1085,-1013,-993,-960,-937,-904,-888,-884,-882,-848,-804,-777,-614,-608,-587,-523,-501,-497,-485,-477,-457,-392,-367,-360,-190,-123,-111,-102,-97,-90,0]
  | 8, 1 => [-1657,-1656,-1637,-1613,-1596,-1580,-1493,-1283,-1238,-1206,-1013,-960,-918,-908,-902,-857,-778,-774,-722,-678,-608,-523,-505,-501,-497,-476,-424,-403,-392,-275,-138,-88,-84,-60]
  | 8, 2 => [-1656,-1533,-1495,-1457,-1374,-1367,-1341,-1332,-1283,-1238,-1130,-1118,-1028,-1013,-978,-960,-937,-908,-857,-840,-712,-704,-641,-607,-565,-515,-501,-480,-476,-392,-305,-275,-220,-215,-202,-123,-91,-90,-77,-67,-60,-13,-8]
  | 9, 0 => [-1631,-1626,-1526,-1407,-1406,-1370,-1311,-1195,-1079,-1004,-999,-949,-825,-821,-606,-580,-526,-525,-462,-452,-413,-404,-357,-313,-261,-228,-107,-99,-94,-9]
  | 9, 1 => [-1385,-1239,-1210,-1207,-1171,-1160,-1078,-1025,-961,-944,-915,-901,-852,-825,-816,-751,-657,-606,-599,-571,-462,-439,-402,-313,-261,-213,-204,-177,-123,-59,-43,-5]
  | 9, 2 => [-1677,-1676,-1605,-1550,-1515,-1378,-1290,-1252,-1239,-1190,-1171,-1078,-1026,-1025,-925,-921,-886,-825,-721,-606,-602,-542,-528,-478,-462,-439,-348,-333,-331,-123,-43]
  | _, _ => []

def Good (s : St) : Prop :=
  s.k < -1681 ∨ 1 < s.k ∨ s.k ∈ supports s.last s.r

instance (s : St) : Decidable (Good s) := by
  unfold Good
  infer_instance

def checkGroup (b r : Nat) : Bool :=
  (supports b r).all fun k => (List.range 10).all fun a => decide (Good (advance ⟨b,k,r⟩ a))
theorem group_0_0 : checkGroup 0 0 = true := by decide
theorem group_0_1 : checkGroup 0 1 = true := by decide
theorem group_0_2 : checkGroup 0 2 = true := by decide
theorem group_1_0 : checkGroup 1 0 = true := by decide
theorem group_1_1 : checkGroup 1 1 = true := by decide
theorem group_1_2 : checkGroup 1 2 = true := by decide
theorem group_2_0 : checkGroup 2 0 = true := by decide
theorem group_2_1 : checkGroup 2 1 = true := by decide
theorem group_2_2 : checkGroup 2 2 = true := by decide
theorem group_3_0 : checkGroup 3 0 = true := by decide
theorem group_3_1 : checkGroup 3 1 = true := by decide
theorem group_3_2 : checkGroup 3 2 = true := by decide
theorem group_4_0 : checkGroup 4 0 = true := by decide
theorem group_4_1 : checkGroup 4 1 = true := by decide
theorem group_4_2 : checkGroup 4 2 = true := by decide
theorem group_5_0 : checkGroup 5 0 = true := by decide
theorem group_5_1 : checkGroup 5 1 = true := by decide
theorem group_5_2 : checkGroup 5 2 = true := by decide
theorem group_6_0 : checkGroup 6 0 = true := by decide
theorem group_6_1 : checkGroup 6 1 = true := by decide
theorem group_6_2 : checkGroup 6 2 = true := by decide
theorem group_7_0 : checkGroup 7 0 = true := by decide
theorem group_7_1 : checkGroup 7 1 = true := by decide
theorem group_7_2 : checkGroup 7 2 = true := by decide
theorem group_8_0 : checkGroup 8 0 = true := by decide
theorem group_8_1 : checkGroup 8 1 = true := by decide
theorem group_8_2 : checkGroup 8 2 = true := by decide
theorem group_9_0 : checkGroup 9 0 = true := by decide
theorem group_9_1 : checkGroup 9 1 = true := by decide
theorem group_9_2 : checkGroup 9 2 = true := by decide
theorem all_groups (b r : Nat) (hb : b < 10) (hr : r < 3) :
    checkGroup b r = true := by
  by_cases h0 : b = 0
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_0_0
    by_cases hr1 : r = 1
    · subst r; exact group_0_1
    have hr2 : r=2 := by omega
    subst r; exact group_0_2
  by_cases h1 : b = 1
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_1_0
    by_cases hr1 : r = 1
    · subst r; exact group_1_1
    have hr2 : r=2 := by omega
    subst r; exact group_1_2
  by_cases h2 : b = 2
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_2_0
    by_cases hr1 : r = 1
    · subst r; exact group_2_1
    have hr2 : r=2 := by omega
    subst r; exact group_2_2
  by_cases h3 : b = 3
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_3_0
    by_cases hr1 : r = 1
    · subst r; exact group_3_1
    have hr2 : r=2 := by omega
    subst r; exact group_3_2
  by_cases h4 : b = 4
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_4_0
    by_cases hr1 : r = 1
    · subst r; exact group_4_1
    have hr2 : r=2 := by omega
    subst r; exact group_4_2
  by_cases h5 : b = 5
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_5_0
    by_cases hr1 : r = 1
    · subst r; exact group_5_1
    have hr2 : r=2 := by omega
    subst r; exact group_5_2
  by_cases h6 : b = 6
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_6_0
    by_cases hr1 : r = 1
    · subst r; exact group_6_1
    have hr2 : r=2 := by omega
    subst r; exact group_6_2
  by_cases h7 : b = 7
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_7_0
    by_cases hr1 : r = 1
    · subst r; exact group_7_1
    have hr2 : r=2 := by omega
    subst r; exact group_7_2
  by_cases h8 : b = 8
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_8_0
    by_cases hr1 : r = 1
    · subst r; exact group_8_1
    have hr2 : r=2 := by omega
    subst r; exact group_8_2
  by_cases h9 : b = 9
  · subst b
    by_cases hr0 : r = 0
    · subst r; exact group_9_0
    by_cases hr1 : r = 1
    · subst r; exact group_9_1
    have hr2 : r=2 := by omega
    subst r; exact group_9_2
  omega

theorem initial_certificate : (List.range 10).all (fun b => decide (b=0 ∨ Good (start b))) = true := by decide

theorem accepting_certificate : (List.range 10).all (fun b => (List.range 3).all
    (fun r => decide ((-210 : Int) ∉ supports b r ∨ r=2))) = true := by decide

#print axioms initial_certificate
#print axioms all_groups
#print axioms accepting_certificate
theorem start_good (b : Nat) (hb : 0 < b) (h : b < 10) : Good (start b) := by
  have cert := (List.all_eq_true.mp initial_certificate) b (List.mem_range.mpr h)
  exact (of_decide_eq_true cert).resolve_left (by omega)

theorem good_step (s : St) (a : Nat) (hs : s.last < 10) (hr : s.r < 3)
    (ha : a < 10) (h : Good s) : Good (advance s a) := by
  have hU : (((s.last : Int) - (a : Int)).natAbs : Int) ≤ 9 := by
    by_cases hsign : 0 ≤ (s.last : Int) - (a : Int)
    · rw [Int.natAbs_of_nonneg hsign]; omega
    · rw [← Int.natAbs_neg ((s.last : Int) - (a : Int)), Int.natAbs_of_nonneg (by omega)]; omega
  have hL : 0 ≤ (((s.last : Int) - (a : Int)).natAbs : Int) := by omega
  rcases h with lo | hi | hk
  · left; change 10*s.k+1681*_-(a:Int) < -1681; omega
  · right; left; change 1 < 10*s.k+1681*_-(a:Int); omega
  · have all := all_groups s.last s.r hs hr
    have edges := List.all_eq_true.mp all s.k hk
    exact of_decide_eq_true (List.all_eq_true.mp edges a (List.mem_range.mpr ha))

theorem final_good (s : St) (hb : s.last < 10) (hr : s.r < 3)
    (h : Good s) (hk : s.k = -210) : s.r = 2 := by
  rcases h with h | h | mem
  · omega
  · omega
  · have all := List.all_eq_true.mp accepting_certificate s.last (List.mem_range.mpr hb)
    have good := List.all_eq_true.mp all s.r (List.mem_range.mpr hr)
    exact (of_decide_eq_true good).resolve_left (by rw [←hk]; exact fun hn => hn mem)

/-- Physical word semantics with a positive leading digit and decimal append. -/
inductive Reads : Nat → Nat → St → Prop
  | first (b : Nat) (hb : 0 < b) (hh : b < 10) : Reads b 0 (start b)
  | append {m d : Nat} {s : St} (prev : Reads m d s) (a : Nat) (ha : a < 10) :
      Reads (10*m+a) (10*d+((s.last : Int)-(a : Int)).natAbs) (advance s a)

theorem reads_state {m d : Nat} {s : St} (h : Reads m d s) :
    s.last < 10 ∧ s.r < 3 ∧ Good s ∧ s.k = 1681*(d:Int)-(m:Int) ∧ s.r = m%3 := by
  induction h with
  | first b hb hh =>
    exact ⟨hh,Nat.mod_lt _ (by decide),start_good b hb hh,by simp [start],rfl⟩
  | @append m d s prev a ha ih =>
    obtain ⟨hDigit,hr,hGood,hK,hR⟩ := ih
    refine ⟨ha,Nat.mod_lt _ (by decide),good_step s a hDigit hr ha hGood,?_,?_⟩
    · change 10*s.k+1681*_-(a:Int) = _
      simp only [Int.natCast_add,Int.natCast_mul]
      omega
    · change (s.r + a)%3=(10*m+a)%3
      omega

theorem accepted_mod_three {m d : Nat} {s : St} (h : Reads m d s)
    (eq : 1681*(d:Int) - (m:Int) = -210) : m%3=2 := by
  obtain ⟨hb,hrr,hg,hk,hr⟩ := reads_state h
  simpa [hr] using final_good s hb hrr hg (hk.trans eq)

theorem accepted_input_is_not_triangular {m d : Nat} {s : St} (h : Reads m d s)
    (eq : 1681*(d:Int) - (m:Int) = -210) (n : Nat) : 8*m+1 ≠ n*n := by
  have hm := accepted_mod_three h eq
  intro hn
  have reduced : (8*m+1)%3=(n%3)*(n%3)%3 := by
    exact (congrArg (fun x : Nat => x%3) hn).trans (Nat.mul_mod n n 3)
  have hn3 : n%3<3 := Nat.mod_lt _ (by decide)
  have alternatives : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  have bad : (8*m+1)%3=2 := by omega
  rw [bad] at reduced
  rcases alternatives with h0 | h1 | h2
  · simp [h0] at reduced
  · simp [h1] at reduced
  · simp [h2] at reduced

#print axioms accepted_mod_three
#print axioms accepted_input_is_not_triangular

end A087597.Centered41
