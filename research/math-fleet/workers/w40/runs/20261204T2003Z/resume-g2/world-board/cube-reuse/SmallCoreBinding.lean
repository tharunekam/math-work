import SmallCoreLemmas
import RowAudit
namespace W40SmallCore
open W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
structure Cert where
  lits : List Lit
  refutes : ∀ v : Nat → Bool, (∀ j, modelsClause v (read j)) → (∀ l ∈ lits, v l.1 = l.2) → False

def certs : Array Cert := #[

  ⟨[(550,true),(556,true),(559,true)],fun v hr hv => core48 v hr (hv (550,true) (by decide)) (hv (556,true) (by decide)) (hv (559,true) (by decide))⟩,
  ⟨[(343,false),(274,false),(196,false),(105,false)],fun v hr hv => core53 v hr (hv (343,false) (by decide)) (hv (274,false) (by decide)) (hv (196,false) (by decide)) (hv (105,false) (by decide))⟩,
  ⟨[(455,false),(397,false),(274,true),(540,true)],fun v hr hv => core55 v hr (hv (455,false) (by decide)) (hv (397,false) (by decide)) (hv (274,true) (by decide)) (hv (540,true) (by decide))⟩,
  ⟨[(0,true),(105,true),(196,true)],fun v hr hv => core61 v hr (hv (0,true) (by decide)) (hv (105,true) (by decide)) (hv (196,true) (by decide))⟩,
  ⟨[(530,false),(456,false),(352,false),(275,false)],fun v hr hv => core66 v hr (hv (530,false) (by decide)) (hv (456,false) (by decide)) (hv (352,false) (by decide)) (hv (275,false) (by decide))⟩,
  ⟨[(559,false),(547,false),(527,false),(455,false)],fun v hr hv => core67 v hr (hv (559,false) (by decide)) (hv (547,false) (by decide)) (hv (527,false) (by decide)) (hv (455,false) (by decide))⟩,
  ⟨[(531,false),(505,false)],fun v hr hv => core68 v hr (hv (531,false) (by decide)) (hv (505,false) (by decide))⟩,
  ⟨[(404,true),(477,true),(510,true)],fun v hr hv => core70 v hr (hv (404,true) (by decide)) (hv (477,true) (by decide)) (hv (510,true) (by decide))⟩,
  ⟨[(525,false),(477,false),(404,false),(340,false),(352,true),(456,true)],fun v hr hv => core72 v hr (hv (525,false) (by decide)) (hv (477,false) (by decide)) (hv (404,false) (by decide)) (hv (340,false) (by decide)) (hv (352,true) (by decide)) (hv (456,true) (by decide))⟩,
  ⟨[(105,true),(196,true),(276,true)],fun v hr hv => core74 v hr (hv (105,true) (by decide)) (hv (196,true) (by decide)) (hv (276,true) (by decide))⟩,
  ⟨[(505,false),(359,false),(274,false),(404,true)],fun v hr hv => core75 v hr (hv (505,false) (by decide)) (hv (359,false) (by decide)) (hv (274,false) (by decide)) (hv (404,true) (by decide))⟩,
  ⟨[(558,false),(556,true),(559,true)],fun v hr hv => core82 v hr (hv (558,false) (by decide)) (hv (556,true) (by decide)) (hv (559,true) (by decide))⟩,
  ⟨[(196,true),(275,true),(350,true)],fun v hr hv => core83 v hr (hv (196,true) (by decide)) (hv (275,true) (by decide)) (hv (350,true) (by decide))⟩,
  ⟨[(525,true),(540,true)],fun v hr hv => core84 v hr (hv (525,true) (by decide)) (hv (540,true) (by decide))⟩,
  ⟨[(505,false),(350,false)],fun v hr hv => core89 v hr (hv (505,false) (by decide)) (hv (350,false) (by decide))⟩,
  ⟨[(505,true),(530,true),(550,true)],fun v hr hv => core91 v hr (hv (505,true) (by decide)) (hv (530,true) (by decide)) (hv (550,true) (by decide))⟩,
  ⟨[(105,true),(196,true),(274,true)],fun v hr hv => core96 v hr (hv (105,true) (by decide)) (hv (196,true) (by decide)) (hv (274,true) (by decide))⟩,
  ⟨[(107,true),(209,true),(340,true)],fun v hr hv => core105 v hr (hv (107,true) (by decide)) (hv (209,true) (by decide)) (hv (340,true) (by decide))⟩,
  ⟨[(105,true),(198,true),(295,true)],fun v hr hv => core116 v hr (hv (105,true) (by decide)) (hv (198,true) (by decide)) (hv (295,true) (by decide))⟩,
  ⟨[(404,true),(477,true),(511,true)],fun v hr hv => core119 v hr (hv (404,true) (by decide)) (hv (477,true) (by decide)) (hv (511,true) (by decide))⟩,
  ⟨[(285,false),(197,false),(105,false),(0,false)],fun v hr hv => core125 v hr (hv (285,false) (by decide)) (hv (197,false) (by decide)) (hv (105,false) (by decide)) (hv (0,false) (by decide))⟩,
  ⟨[(413,false),(404,true),(477,true)],fun v hr hv => core130 v hr (hv (413,false) (by decide)) (hv (404,true) (by decide)) (hv (477,true) (by decide))⟩,
  ⟨[(340,true),(404,true),(477,true)],fun v hr hv => core132 v hr (hv (340,true) (by decide)) (hv (404,true) (by decide)) (hv (477,true) (by decide))⟩,
  ⟨[(340,true),(397,true),(456,true)],fun v hr hv => core133 v hr (hv (340,true) (by decide)) (hv (397,true) (by decide)) (hv (456,true) (by decide))⟩,
  ⟨[(540,false),(478,false),(477,true),(515,true)],fun v hr hv => core135 v hr (hv (540,false) (by decide)) (hv (478,false) (by decide)) (hv (477,true) (by decide)) (hv (515,true) (by decide))⟩,
  ⟨[(275,false),(105,true),(198,true),(274,true)],fun v hr hv => core136 v hr (hv (275,false) (by decide)) (hv (105,true) (by decide)) (hv (198,true) (by decide)) (hv (274,true) (by decide))⟩,
  ⟨[(478,false),(455,true),(525,true)],fun v hr hv => core162 v hr (hv (478,false) (by decide)) (hv (455,true) (by decide)) (hv (525,true) (by decide))⟩,
  ⟨[(406,false),(404,true),(477,true)],fun v hr hv => core177 v hr (hv (406,false) (by decide)) (hv (404,true) (by decide)) (hv (477,true) (by decide))⟩,
  ⟨[(341,false),(274,false),(196,false),(105,false)],fun v hr hv => core182 v hr (hv (341,false) (by decide)) (hv (274,false) (by decide)) (hv (196,false) (by decide)) (hv (105,false) (by decide))⟩,
  ⟨[(478,false),(359,false),(352,true),(456,true)],fun v hr hv => core185 v hr (hv (478,false) (by decide)) (hv (359,false) (by decide)) (hv (352,true) (by decide)) (hv (456,true) (by decide))⟩,
  ⟨[(397,true),(455,true),(525,true)],fun v hr hv => core188 v hr (hv (397,true) (by decide)) (hv (455,true) (by decide)) (hv (525,true) (by decide))⟩,
  ⟨[(343,false),(274,false),(105,false),(275,true)],fun v hr hv => core189 v hr (hv (343,false) (by decide)) (hv (274,false) (by decide)) (hv (105,false) (by decide)) (hv (275,true) (by decide))⟩,
  ⟨[(397,false),(107,false),(0,false),(106,true),(274,true)],fun v hr hv => core192 v hr (hv (397,false) (by decide)) (hv (107,false) (by decide)) (hv (0,false) (by decide)) (hv (106,true) (by decide)) (hv (274,true) (by decide))⟩,
  ⟨[(39,true),(340,true)],fun v hr hv => core195 v hr (hv (39,true) (by decide)) (hv (340,true) (by decide))⟩,
  ⟨[(540,true),(550,true),(556,true)],fun v hr hv => core199 v hr (hv (540,true) (by decide)) (hv (550,true) (by decide)) (hv (556,true) (by decide))⟩,
  ⟨[(286,true),(404,true),(477,true)],fun v hr hv => core200 v hr (hv (286,true) (by decide)) (hv (404,true) (by decide)) (hv (477,true) (by decide))⟩,
  ⟨[(352,false),(209,false),(106,false),(0,false)],fun v hr hv => core203 v hr (hv (352,false) (by decide)) (hv (209,false) (by decide)) (hv (106,false) (by decide)) (hv (0,false) (by decide))⟩,
  ⟨[(531,false),(456,false),(352,false),(209,false)],fun v hr hv => core206 v hr (hv (531,false) (by decide)) (hv (456,false) (by decide)) (hv (352,false) (by decide)) (hv (209,false) (by decide))⟩,
  ⟨[(397,false),(340,false),(274,false),(107,false),(105,true)],fun v hr hv => core218 v hr (hv (397,false) (by decide)) (hv (340,false) (by decide)) (hv (274,false) (by decide)) (hv (107,false) (by decide)) (hv (105,true) (by decide))⟩]

def within (i k : Nat) : Bool := match certs[k]? with
  | none => false
  | some c => c.lits.all fun l => (regionAt i).units.contains l

theorem covered {i k : Nat} (valid : within i k = true) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  let v := fun n => W40Rules.atomValue h (W40GuardedRows.decode n)
  have models : ∀ j, modelsClause v (read j) :=
    tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)
  have seen : holds v (regionAt i) := W40SharedGeometry.compatible (treeAt i) hp hq
  cases hc : certs[k]? with
  | none => simp [within,hc] at valid
  | some c =>
    have all : c.lits.all (fun l => (regionAt i).units.contains l) = true := by simpa [within,hc] using valid
    exact c.refutes v models (fun l hl => seen l (List.contains_iff_mem.mp (List.all_eq_true.mp all l hl)))


def witnesses : List (Nat × Nat) := [(12,0),(16,0),(17,0),(25,0),(28,0),(29,0),(45,0),(47,0),(61,0),(62,0),(64,0),(65,0),(66,0),(67,0),(197,3),(213,3),(243,0),(246,0),(247,0),(254,0),(257,0),(258,0),(261,13),(269,0),(270,0),(282,0),(283,0),(284,0),(285,3),(286,3),(287,3),(288,3),(289,0),(291,3),(292,12),(293,3),(294,3),(296,12),(300,0),(301,0),(304,0),(306,0),(308,0),(309,0),(314,0),(316,11),(321,11),(322,11),(327,0),(328,0),(332,0),(337,3),(344,3),(384,23),(400,3),(404,14),(409,13),(415,3),(438,0),(440,11),(445,11),(446,11),(448,35),(451,0),(452,0),(455,0),(457,0),(459,0),(462,0),(464,11),(469,11),(470,11),(477,0),(478,0),(480,0),(482,0),(483,0),(485,0),(487,11),(492,11),(493,11),(500,0),(501,0),(503,0),(505,0),(506,0),(509,3),(525,3),(555,13),(558,34),(567,27),(575,0),(577,0),(578,0),(580,0),(582,0),(583,0),(585,0),(586,0),(587,0),(588,0),(590,0),(591,0),(595,20),(598,20),(600,20),(601,20),(602,14),(603,14),(604,3),(605,12),(606,3),(607,3),(610,12),(613,12),(614,12),(626,14),(646,3),(653,3),(708,13),(723,11),(726,19),(728,11),(729,11),(731,19),(734,0),(735,0),(737,19),(738,0),(740,0),(742,0),(743,3),(744,3),(746,3),(747,3),(748,3),(749,3),(752,3),(753,3),(754,3),(755,3),(768,0),(770,0),(771,0),(773,0),(775,0),(778,0),(779,0),(780,0),(781,0),(782,0),(783,0),(784,0),(785,0),(793,0),(794,0),(795,0),(799,0),(801,0),(803,0),(806,0),(807,0),(814,0),(815,0),(824,0),(825,0),(827,0),(828,0),(829,0),(830,0),(926,13),(941,13),(942,13),(945,8),(973,7),(977,7),(979,7),(980,7),(983,7),(985,7),(987,7),(989,7),(993,7),(1010,15),(1011,15),(1015,15),(1017,15),(1020,15),(1021,15),(1030,3),(1031,3),(1032,3),(1033,3),(1034,3),(1037,3),(1038,3),(1040,3),(1046,3),(1047,3),(1048,3),(1049,3),(1050,3),(1054,3),(1055,3),(1057,3),(1061,3),(1095,23),(1105,23),(1106,23),(1116,23),(1143,6),(1147,14),(1151,6),(1166,6),(1167,6),(1171,35),(1172,3),(1196,23),(1207,3),(1208,3),(1209,3),(1210,3),(1212,3),(1213,3),(1214,3),(1215,3),(1228,13),(1239,11),(1240,11),(1242,35),(1245,0),(1246,0),(1249,0),(1251,0),(1253,0),(1254,11),(1256,35),(1259,0),(1260,0),(1263,0),(1265,0),(1267,0),(1273,26),(1286,26),(1287,26),(1288,26),(1290,3),(1291,3),(1292,3),(1295,3),(1296,3),(1297,3),(1298,3),(1308,3),(1309,3),(1310,3),(1311,3),(1314,3),(1315,3),(1326,0),(1327,0),(1332,14),(1334,13),(1336,6),(1337,34),(1339,10),(1346,27),(1350,6),(1351,6),(1352,10),(1355,34),(1357,22),(1358,22),(1359,22),(1360,22),(1363,27),(1366,22),(1367,2),(1368,2),(1369,32),(1375,0),(1376,0),(1377,38),(1378,2),(1379,32),(1384,0),(1385,0),(1386,2),(1387,17),(1393,0),(1394,33),(1395,33),(1396,33),(1397,2),(1403,0),(1404,0),(1409,0),(1410,0),(1420,0),(1421,0),(1423,0),(1424,0),(1427,0),(1428,0),(1445,28),(1448,31),(1449,31),(1452,28),(1458,18),(1459,18),(1460,25),(1461,25),(1462,18),(1463,18),(1464,18),(1465,18),(1472,36),(1473,36),(1480,19),(1482,19),(1484,19),(1486,19),(1490,19),(1501,15),(1502,15),(1506,15),(1508,4),(1509,4),(1512,4),(1513,4),(1514,4),(1515,4),(1523,4),(1526,4),(1527,4),(1528,4),(1529,4),(1558,37),(1570,37),(1571,37),(1578,9),(1579,23),(1582,16),(1583,16),(1584,16),(1587,9),(1590,23),(1599,29),(1600,23),(1604,24),(1606,24),(1607,24),(1608,26),(1609,26),(1610,26),(1612,30),(1623,30),(1638,5),(1644,3),(1645,3),(1646,3),(1661,1),(1662,1),(1663,28),(1664,3),(1665,3),(1666,3),(1667,3),(1691,0),(1692,0),(1695,0),(1696,0),(1697,0),(1698,0),(1707,0),(1708,0),(1709,32),(1710,32),(1714,27),(1721,21),(1728,2),(1736,0),(1737,0),(1766,12),(1767,12),(1770,15),(1772,15),(1775,15),(1776,15),(1779,12),(1782,15),(1784,15),(1787,15),(1788,15),(1791,4),(1792,4),(1794,4),(1795,4),(1802,4),(1804,4),(1805,4),(1820,4),(1821,4),(1829,4),(1830,37),(1831,37),(1832,37),(1886,29),(1889,29),(1890,29),(1896,29),(1897,29),(1898,29)]
def certPage0 : PLift (((witnesses.drop 0).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage1 : PLift (((witnesses.drop 25).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage2 : PLift (((witnesses.drop 50).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage3 : PLift (((witnesses.drop 75).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage4 : PLift (((witnesses.drop 100).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage5 : PLift (((witnesses.drop 125).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage6 : PLift (((witnesses.drop 150).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage7 : PLift (((witnesses.drop 175).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage8 : PLift (((witnesses.drop 200).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage9 : PLift (((witnesses.drop 225).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage10 : PLift (((witnesses.drop 250).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage11 : PLift (((witnesses.drop 275).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage12 : PLift (((witnesses.drop 300).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage13 : PLift (((witnesses.drop 325).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage14 : PLift (((witnesses.drop 350).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage15 : PLift (((witnesses.drop 375).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def certPage16 : PLift (((witnesses.drop 400).take 25).all (fun w => within w.1 w.2) = true) := ⟨by decide +kernel⟩
def coverTable := witnesses.all (fun w => within w.1 w.2)
private theorem appendTrue {xs ys : List (Nat × Nat)} (a : xs.all (fun w => within w.1 w.2) = true) (b : ys.all (fun w => within w.1 w.2) = true) : (xs++ys).all (fun w => within w.1 w.2) = true := by simp [List.all_append,a,b]
theorem coverTable_true : coverTable = true := (appendTrue certPage0.down (appendTrue certPage1.down (appendTrue certPage2.down (appendTrue certPage3.down (appendTrue certPage4.down (appendTrue certPage5.down (appendTrue certPage6.down (appendTrue certPage7.down (appendTrue certPage8.down (appendTrue certPage9.down (appendTrue certPage10.down (appendTrue certPage11.down (appendTrue certPage12.down (appendTrue certPage13.down (appendTrue certPage14.down (appendTrue certPage15.down (appendTrue certPage16.down rfl)))))))))))))))))
theorem selected {i k : Nat} (mem : (i,k) ∈ witnesses) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  covered (List.all_eq_true.mp coverTable_true (i,k) mem) hp hq
end W40SmallCore
#print axioms W40SmallCore.selected
