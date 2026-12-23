import PrimeCompatible

/-! A complete classification of the arithmetic-progression periods that avoid
all 2,677 Type-I congruences. Each listed period gives a coprime prime
progression. Every other positive period is excluded by one of 46 coverings
using at most 40 small starting residues each. -/

namespace SierpinskiPeriodClassification

open SierpinskiBlindPeriod SierpinskiPrimePeriods

set_option maxRecDepth 40000
set_option maxHeartbeats 150000000

def periods : List ℕ := primeWitnesses.map Prod.fst

private def familyWitnesses : List FamilyWitness := [⟨2,4,7,⟨32,2,539⟩⟩,⟨5,1,1,⟨5,1,14⟩⟩,⟨7,1,4,⟨49,1,174⟩⟩,⟨11,2,71,⟨11,33,134⟩⟩,⟨19,2,103,⟨2527,1,69⟩⟩,⟨23,2,478,⟨23,23,454⟩⟩,⟨29,2,228,⟨841,1,65489⟩⟩,⟨31,2,597,⟨961,2,156529⟩⟩,⟨37,2,395,⟨37,37,7449⟩⟩,⟨131,1,30,⟨1,262,69⟩⟩,⟨137,1,39,⟨1,137,49⟩⟩,⟨139,1,9,⟨1,139,29⟩⟩,⟨149,1,22,⟨149,1,14⟩⟩,⟨151,1,23,⟨1,151,84⟩⟩,⟨157,1,71,⟨157,1,13694⟩⟩,⟨163,1,148,⟨1,163,24⟩⟩,⟨167,1,134,⟨1,167,4⟩⟩,⟨173,1,66,⟨173,1,294⟩⟩,⟨179,1,70,⟨1,179,4⟩⟩,⟨181,1,136,⟨181,1,69⟩⟩,⟨191,1,77,⟨1,191,239⟩⟩,⟨193,1,41,⟨193,1,54⟩⟩,⟨197,1,137,⟨1,197,29⟩⟩,⟨199,1,64,⟨1,199,4⟩⟩,⟨211,1,18,⟨1,211,24⟩⟩,⟨223,1,100,⟨1,223,9⟩⟩,⟨227,1,14,⟨1,227,284⟩⟩,⟨229,1,61,⟨229,1,14⟩⟩,⟨233,1,203,⟨233,1,19389⟩⟩,⟨239,1,227,⟨1,239,299⟩⟩,⟨241,1,203,⟨241,1,10014⟩⟩,⟨251,1,159,⟨1,251,4⟩⟩,⟨257,1,237,⟨257,1,9⟩⟩,⟨263,1,75,⟨1,263,329⟩⟩,⟨269,1,34,⟨269,1,3849⟩⟩,⟨271,1,180,⟨1,271,4⟩⟩,⟨277,1,238,⟨1,277,154⟩⟩,⟨281,1,67,⟨281,1,174⟩⟩,⟨283,1,5,⟨1,283,59⟩⟩,⟨293,1,219,⟨293,1,47694⟩⟩,⟨307,1,22,⟨1,307,64⟩⟩,⟨311,1,6,⟨311,1,53734⟩⟩,⟨313,1,206,⟨313,1,749⟩⟩,⟨317,1,281,⟨317,1,35889⟩⟩,⟨331,1,130,⟨331,1,14⟩⟩,⟨337,1,275,⟨337,1,9⟩⟩,⟨347,1,232,⟨1,347,4⟩⟩,⟨349,1,229,⟨1,349,194⟩⟩,⟨353,1,155,⟨706,1,9⟩⟩,⟨359,1,21,⟨1,359,449⟩⟩,⟨367,1,8,⟨1,367,9⟩⟩,⟨373,1,240,⟨373,1,9⟩⟩,⟨379,1,361,⟨1,379,4⟩⟩,⟨383,1,226,⟨383,1,52389⟩⟩,⟨389,1,275,⟨389,1,94⟩⟩,⟨397,1,223,⟨397,1,174⟩⟩,⟨401,1,234,⟨401,1,14889⟩⟩,⟨409,1,274,⟨409,1,92934⟩⟩,⟨419,1,12,⟨1,419,4⟩⟩,⟨421,1,375,⟨1,421,234⟩⟩,⟨431,1,234,⟨431,1,1094⟩⟩,⟨433,1,84,⟨1,433,19⟩⟩,⟨439,1,108,⟨439,1,14⟩⟩,⟨443,1,138,⟨1,443,554⟩⟩,⟨449,1,211,⟨449,1,7814⟩⟩,⟨457,1,224,⟨457,1,3174⟩⟩,⟨461,1,160,⟨922,1,472269⟩⟩,⟨463,1,5,⟨463,1,19849⟩⟩,⟨467,1,253,⟨467,1,22254⟩⟩,⟨479,1,116,⟨1,479,4⟩⟩,⟨487,1,249,⟨1,487,84⟩⟩,⟨491,1,142,⟨491,1,133934⟩⟩,⟨499,1,493,⟨499,1,88929⟩⟩,⟨503,1,38,⟨503,1,14214⟩⟩,⟨509,1,41,⟨509,1,9⟩⟩,⟨521,1,40,⟨1,1042,579⟩⟩,⟨523,1,269,⟨523,1,97689⟩⟩,⟨541,1,273,⟨541,1,104529⟩⟩,⟨547,1,70,⟨1,547,144⟩⟩,⟨557,1,239,⟨557,1,6774⟩⟩,⟨563,1,385,⟨563,1,2174⟩⟩,⟨569,1,54,⟨569,1,115629⟩⟩,⟨571,1,110,⟨571,1,694⟩⟩,⟨577,1,375,⟨1,577,74⟩⟩,⟨587,1,193,⟨1,587,4⟩⟩,⟨593,1,344,⟨593,1,14⟩⟩,⟨599,1,120,⟨1,599,14⟩⟩,⟨601,1,51,⟨601,1,3174⟩⟩,⟨607,1,473,⟨607,1,204694⟩⟩,⟨613,1,115,⟨1,613,219⟩⟩,⟨617,1,185,⟨617,1,35249⟩⟩,⟨619,1,43,⟨1,619,774⟩⟩,⟨631,1,530,⟨1,631,789⟩⟩,⟨641,1,607,⟨641,1,69⟩⟩,⟨643,1,592,⟨1,643,804⟩⟩,⟨647,1,573,⟨647,1,12029⟩⟩,⟨653,1,213,⟨653,1,9⟩⟩,⟨659,1,76,⟨1,659,824⟩⟩,⟨661,1,468,⟨1,661,174⟩⟩,⟨673,1,95,⟨673,1,1929⟩⟩,⟨677,1,630,⟨677,1,163689⟩⟩,⟨683,1,259,⟨1,683,244⟩⟩,⟨691,1,226,⟨1,691,864⟩⟩,⟨701,1,98,⟨701,1,849⟩⟩,⟨709,1,649,⟨709,1,14⟩⟩,⟨719,1,389,⟨1,719,4⟩⟩,⟨727,1,76,⟨1,727,9⟩⟩,⟨733,1,60,⟨733,1,1134⟩⟩,⟨739,1,11,⟨739,1,94⟩⟩,⟨743,1,733,⟨743,1,306694⟩⟩,⟨751,1,393,⟨1,751,939⟩⟩,⟨757,1,165,⟨757,1,214⟩⟩,⟨761,1,451,⟨761,1,6174⟩⟩,⟨769,1,375,⟨769,1,9⟩⟩,⟨773,1,393,⟨773,1,2694⟩⟩,⟨787,1,519,⟨1,787,4⟩⟩,⟨797,1,685,⟨797,1,909⟩⟩,⟨809,1,383,⟨1,809,289⟩⟩,⟨811,1,404,⟨1,811,24⟩⟩,⟨821,1,642,⟨821,1,5534⟩⟩,⟨823,1,648,⟨1646,1,669⟩⟩,⟨827,1,686,⟨1,827,1034⟩⟩,⟨829,1,187,⟨829,1,1614⟩⟩,⟨839,1,124,⟨1,839,4⟩⟩,⟨853,1,366,⟨1,853,79⟩⟩,⟨857,1,132,⟨1714,1,9⟩⟩,⟨859,1,333,⟨859,1,1869⟩⟩,⟨863,1,651,⟨1,863,4⟩⟩,⟨877,1,493,⟨877,1,414⟩⟩,⟨881,1,436,⟨881,1,2049⟩⟩,⟨883,1,182,⟨1,883,64⟩⟩,⟨887,1,413,⟨1,887,4⟩⟩,⟨907,1,395,⟨1,907,189⟩⟩,⟨911,1,15,⟨1,911,34⟩⟩,⟨919,1,139,⟨919,1,6934⟩⟩,⟨929,1,394,⟨929,1,308229⟩⟩,⟨937,1,756,⟨937,1,29⟩⟩,⟨941,1,443,⟨941,1,491934⟩⟩,⟨947,1,310,⟨1,947,1184⟩⟩,⟨953,1,319,⟨2,953,389⟩⟩,⟨967,1,636,⟨967,1,654⟩⟩,⟨971,1,641,⟨1,971,1214⟩⟩,⟨977,1,281,⟨977,1,669⟩⟩,⟨983,1,29,⟨1,983,4⟩⟩,⟨991,1,753,⟨1,991,354⟩⟩,⟨997,1,984,⟨997,1,5854⟩⟩,⟨1009,1,722,⟨1,1009,174⟩⟩,⟨1013,1,410,⟨1013,1,6629⟩⟩,⟨1019,1,153,⟨2038,1,9⟩⟩,⟨1021,1,684,⟨1021,1,909⟩⟩,⟨1031,1,229,⟨1031,1,9⟩⟩,⟨1033,1,792,⟨1,1033,14⟩⟩,⟨1039,1,332,⟨1039,1,11889⟩⟩,⟨1049,1,292,⟨1049,1,611334⟩⟩,⟨1051,1,775,⟨1,1051,584⟩⟩,⟨1061,1,455,⟨1,1061,14⟩⟩,⟨1063,1,1040,⟨1,1063,4⟩⟩,⟨1069,1,812,⟨1069,1,14⟩⟩,⟨1087,1,503,⟨1,1087,4⟩⟩,⟨1091,1,337,⟨2182,1,345009⟩⟩,⟨1093,1,799,⟨1093,1,34329⟩⟩,⟨1097,1,413,⟨1097,1,14⟩⟩,⟨1103,1,871,⟨1103,1,9⟩⟩,⟨1109,1,32,⟨1,1109,94⟩⟩,⟨1117,1,64,⟨1,1117,294⟩⟩,⟨1123,1,346,⟨1,1123,624⟩⟩,⟨1129,1,1059,⟨1129,1,14⟩⟩,⟨1151,1,744,⟨1,1151,4⟩⟩,⟨1153,1,762,⟨1153,1,69⟩⟩,⟨1163,1,661,⟨1163,1,134⟩⟩,⟨1171,1,876,⟨1,2342,49⟩⟩,⟨1181,1,517,⟨2,1181,79⟩⟩,⟨1187,1,774,⟨1,1187,1484⟩⟩,⟨1193,1,71,⟨1193,1,790694⟩⟩,⟨1201,1,824,⟨1201,1,9⟩⟩,⟨1213,1,562,⟨1,1213,674⟩⟩,⟨1217,1,638,⟨1,1217,179⟩⟩,⟨1223,1,104,⟨1223,1,13029⟩⟩,⟨1229,1,705,⟨1,1229,14⟩⟩,⟨1231,1,630,⟨1,1231,9⟩⟩,⟨1237,1,962,⟨1237,1,14⟩⟩,⟨1249,1,290,⟨1,1249,694⟩⟩,⟨1259,1,1024,⟨1,1259,1574⟩⟩,⟨1277,1,551,⟨1277,1,89⟩⟩,⟨1279,1,463,⟨1279,1,2614⟩⟩,⟨1283,1,471,⟨1283,1,14⟩⟩,⟨1291,1,705,⟨1,1291,1614⟩⟩,⟨1297,1,241,⟨1297,1,62769⟩⟩,⟨1301,1,1081,⟨1301,1,940334⟩⟩,⟨1303,1,1287,⟨1303,1,90309⟩⟩,⟨1307,1,303,⟨1,1307,4⟩⟩,⟨1319,1,618,⟨1,1319,1649⟩⟩,⟨1321,1,390,⟨1,1321,9⟩⟩,⟨1327,1,230,⟨1327,1,1854⟩⟩,⟨1361,1,14,⟨1361,1,7629⟩⟩,⟨1367,1,758,⟨1367,1,5789⟩⟩,⟨1373,1,794,⟨1373,1,1047294⟩⟩,⟨1381,1,699,⟨1381,1,8409⟩⟩,⟨1399,1,1370,⟨1399,1,1087334⟩⟩,⟨1409,1,712,⟨1409,1,1102934⟩⟩,⟨1423,1,270,⟨1,1423,4⟩⟩,⟨1427,1,1244,⟨1427,1,9⟩⟩,⟨1429,1,1026,⟨1,1429,9⟩⟩,⟨1433,1,948,⟨1433,1,14⟩⟩,⟨1439,1,567,⟨1439,1,7454⟩⟩,⟨1447,1,323,⟨1447,1,10174⟩⟩,⟨1453,1,1126,⟨1453,1,4174⟩⟩,⟨1459,1,566,⟨1,1459,114⟩⟩,⟨1471,1,1014,⟨1471,1,9⟩⟩,⟨1481,1,76,⟨1,1481,529⟩⟩,⟨1483,1,970,⟨1,1483,4⟩⟩,⟨1487,1,1429,⟨1,1487,1859⟩⟩,⟨1489,1,316,⟨1489,1,58654⟩⟩,⟨1493,1,1185,⟨1493,1,294⟩⟩,⟨1499,1,16,⟨1499,1,1248334⟩⟩,⟨1511,1,1070,⟨1,1511,1889⟩⟩,⟨1523,1,728,⟨1,1523,34⟩⟩,⟨1531,1,1220,⟨1,1531,44⟩⟩,⟨1543,1,101,⟨1543,1,220449⟩⟩,⟨1549,1,272,⟨1549,1,856929⟩⟩,⟨1553,1,1136,⟨1553,1,9⟩⟩,⟨1559,1,369,⟨1,1559,1949⟩⟩,⟨1567,1,518,⟨1567,1,69⟩⟩,⟨1571,1,1531,⟨1571,1,9⟩⟩,⟨1579,1,869,⟨1579,1,9⟩⟩,⟨1597,1,633,⟨1597,1,59589⟩⟩,⟨1601,1,1598,⟨1601,1,915429⟩⟩,⟨1607,1,340,⟨1,1607,4⟩⟩,⟨1609,1,390,⟨1,1609,54⟩⟩,⟨1613,1,870,⟨1613,1,60789⟩⟩,⟨1619,1,1265,⟨1,1619,2024⟩⟩,⟨1621,1,1520,⟨1621,1,109⟩⟩,⟨1627,1,1331,⟨1,1627,339⟩⟩,⟨1637,1,203,⟨1637,1,6414⟩⟩,⟨1663,1,45,⟨1,1663,4⟩⟩,⟨1667,1,1032,⟨1667,1,28414⟩⟩,⟨1669,1,1593,⟨1,1669,39⟩⟩,⟨1697,1,717,⟨1697,1,1599894⟩⟩,⟨1699,1,1285,⟨1699,1,30774⟩⟩,⟨1723,1,564,⟨1723,1,9⟩⟩,⟨1733,1,749,⟨1733,1,9⟩⟩,⟨1741,1,1439,⟨1741,1,309294⟩⟩,⟨1747,1,305,⟨1,1747,104⟩⟩,⟨1759,1,1399,⟨1759,1,189⟩⟩,⟨1783,1,50,⟨1,1783,2229⟩⟩,⟨1787,1,822,⟨1787,1,2709⟩⟩,⟨1801,1,609,⟨1,1801,19⟩⟩,⟨1811,1,21,⟨1811,1,1869⟩⟩,⟨1831,1,1641,⟨1,1831,654⟩⟩,⟨1847,1,1138,⟨1,1847,2309⟩⟩,⟨1861,1,944,⟨1,1861,9⟩⟩,⟨1867,1,931,⟨1867,1,322749⟩⟩,⟨1873,1,1685,⟨1873,1,129⟩⟩,⟨1901,1,1668,⟨1,1901,49⟩⟩,⟨1913,1,952,⟨1913,1,54⟩⟩,⟨1931,1,365,⟨1,1931,284⟩⟩,⟨1933,1,255,⟨1933,1,1454⟩⟩,⟨1951,1,11,⟨1,1951,9⟩⟩,⟨1979,1,1927,⟨1979,1,1398729⟩⟩,⟨1987,1,1166,⟨1987,1,210009⟩⟩,⟨1993,1,1388,⟨1993,1,9⟩⟩,⟨1999,1,307,⟨1,1999,14⟩⟩,⟨2003,1,419,⟨2003,1,9⟩⟩,⟨2011,1,768,⟨1,2011,2514⟩⟩,⟨2039,1,67,⟨2039,1,29⟩⟩,⟨2053,1,1807,⟨2053,1,2814⟩⟩,⟨2081,1,140,⟨2081,1,3134⟩⟩,⟨2083,1,1696,⟨1,2083,14⟩⟩,⟨2111,1,1597,⟨1,2111,2639⟩⟩,⟨2129,1,1515,⟨2129,1,5094⟩⟩,⟨2131,1,95,⟨1,2131,2664⟩⟩,⟨2143,1,911,⟨1,2143,564⟩⟩,⟨2161,1,1133,⟨2161,1,14⟩⟩,⟨2203,1,507,⟨1,2203,34⟩⟩,⟨2213,1,808,⟨2213,1,29⟩⟩,⟨2237,1,895,⟨2237,1,2469⟩⟩,⟨2251,1,1431,⟨2251,1,367174⟩⟩,⟨2297,1,1774,⟨2297,1,177054⟩⟩,⟨2333,1,70,⟨2333,1,14⟩⟩,⟨2347,1,967,⟨1,2347,489⟩⟩,⟨2371,1,2330,⟨1,2371,494⟩⟩,⟨2381,1,2173,⟨2381,1,1854⟩⟩,⟨2389,1,1722,⟨2389,1,14⟩⟩,⟨2579,1,2473,⟨1,2579,104⟩⟩,⟨2677,1,67,⟨2677,1,15254⟩⟩,⟨2699,1,610,⟨1,2699,964⟩⟩,⟨2713,1,2341,⟨2713,1,99734⟩⟩,⟨2741,1,132,⟨1,2741,89⟩⟩,⟨2777,1,371,⟨2777,1,204014⟩⟩,⟨2819,1,1215,⟨2819,1,810894⟩⟩,⟨2851,1,2768,⟨2851,1,47589⟩⟩,⟨2887,1,1582,⟨1,2887,3609⟩⟩,⟨3061,1,1046,⟨3061,1,294⟩⟩,⟨3343,1,1265,⟨3343,1,9⟩⟩,⟨3391,1,1114,⟨1,3391,4239⟩⟩,⟨3793,1,1690,⟨1,3793,109⟩⟩]

private def ruleCheck (q r : ℕ) (w : Family) : Bool :=
  decide (r<q ∧ w∈bank ∧ modulus w ∣ 278460*q ∧ modulus w ∣ 278460*r+1+w.f)

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then true
    else (n % d != 0) && noDivFrom n fuel (d + 1)

private def isPrimeFast (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n (n + 1) 2

private theorem noDivFrom_sound {n : ℕ} :
    ∀ {fuel d m : ℕ}, noDivFrom n fuel d = true →
      d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d m h; simp [noDivFrom] at h
  | succ fuel ih =>
    intro d m h dm sq md
    unfold noDivFrom at h
    have hlt : Nat.blt n (d * d) = false := by
      have : d * d ≤ m * m := Nat.mul_le_mul dm dm
      have : ¬ n < d * d := by omega
      exact Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using this)
    rw [hlt] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : m = d
    · subst m
      simp [Nat.mod_eq_zero_of_dvd md] at here
    · exact ih rest (by omega) sq md

private theorem isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  obtain ⟨h2, hnd⟩ := Bool.and_eq_true_iff.mp h
  have two_le : 2 ≤ n := by simpa [Nat.ble_eq] using h2
  rw [Nat.prime_def_lt']
  refine ⟨two_le, ?_⟩
  intro m hm2 hmn hmd
  let k := n / m
  have mk : m * k = n := Nat.mul_div_cancel' hmd
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hle1 : k ≤ 1 := by omega
    have := Nat.mul_le_mul_left m hle1
    omega
  have hkd : k ∣ n := ⟨m, by rw [← mk, Nat.mul_comm]⟩
  rcases le_total m k with le | le
  · exact noDivFrom_sound hnd hm2 (by rw [← mk]; exact Nat.mul_le_mul_left m le) hmd
  · exact noDivFrom_sound hnd hk2 (by rw [← mk]; exact Nat.mul_le_mul_right k le) hkd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem familyCheck : familyWitnesses.all (fun v =>
    isPrimeFast v.p && ruleCheck (v.p^v.e) v.r v.w) = true := by decide +kernel

private theorem reaches {q m : ℕ} (hq : 0<q) (hm : 0<m) (a r : ℕ) (compatible : r ≡ a [MOD Nat.gcd q m]) : ∃ t, a+m*t ≡ r [MOD q] := by
  let z := Nat.chineseRemainder' compatible
  let y := (z:ℕ)+q*m*a
  have one : 1 ≤ q*m := Nat.mul_pos hq hm
  have large := Nat.mul_le_mul_right a one
  have ay : a≤y := by
    simp only [Nat.one_mul] at large
    dsimp [y]
    omega
  have ym : y ≡ (z:ℕ) [MOD m] := by
    change ((z:ℕ)+q*m*a)%m=(z:ℕ)%m
    rw [show (z:ℕ)+q*m*a=(z:ℕ)+m*(q*a) by ring,Nat.add_mul_mod_self_left]
  have yq : y ≡ (z:ℕ) [MOD q] := by
    change ((z:ℕ)+q*m*a)%q=(z:ℕ)%q
    rw [Nat.mul_assoc q m a,Nat.add_mul_mod_self_left]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add ay).mp (ym.trans z.property.2).symm
  refine ⟨t,?_⟩
  rw [← ht]
  exact yq.trans z.property.1

private theorem excluded_hit {a m q r t : ℕ} {w : Family} (avoid : avoids a m)
    (cert : ruleCheck q r w = true) (hit : a+m*t ≡ r [MOD q]) : False := by
  change decide (r<q ∧ w∈bank ∧ modulus w ∣ 278460*q ∧ modulus w ∣ 278460*r+1+w.f) = true at cert
  obtain ⟨hr,hmem,⟨u,hu⟩,⟨v,hv⟩⟩ := of_decide_eq_true cert
  let k := a+m*t
  have rem : k%q=r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr,k] using hit
  have decomp := Nat.mod_add_div k q
  rw [rem] at decomp
  apply avoid t w hmem
  refine ⟨v+u*(k/q),?_⟩
  change 278460*k+1+w.f = modulus w*(v+u*(k/q))
  calc
    278460*k+1+w.f = 278460*(r+q*(k/q))+1+w.f := by rw [decomp]
    _ = (278460*r+1+w.f)+(278460*q)*(k/q) := by ring
    _ = _ := by rw [hv,hu]; ring

private theorem family_forces {a m} (hm : 0<m) (avoid : avoids a m)
    (v : FamilyWitness) (mem : v∈familyWitnesses) : v.p ∣ m := by
  by_contra hn
  obtain ⟨hp,cert⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp familyCheck v mem)
  have prime : v.p.Prime := isPrimeFast_sound hp
  have cop := (prime.coprime_iff_not_dvd.mpr hn).pow_left v.e
  obtain ⟨t,hit⟩ := reaches (q := v.p^v.e) (Nat.pow_pos prime.pos) hm a v.r (by
    rw [cop.gcd_eq_one]
    exact Nat.modEq_one)
  exact excluded_hit avoid cert hit

private theorem fold_dvd (xs : List ℕ) (m : ℕ) (all : ∀ x∈xs, x∣m) :
    xs.foldr Nat.lcm 1 ∣ m := by
  induction xs with
  | nil => exact one_dvd _
  | cons a xs ih =>
    exact Nat.lcm_dvd (all _ (by simp)) (ih (fun x hx => all x (by simp [hx])))

private def base : ℕ := 282511067918917635623109414847180235598451102271133981221415382240375030013140333544014277603446730817248333585883719876805064745382340467271946341221743915749956674584800330113360906717269324770457068048215561767530512793145388580051043255498330963200926674591032182684773031120928869899186786548754330131586638052965566432360668821918071620350348108980450895378654823763014145696388419052460824871583588711418226043216768156673584149743967342826114286671855505939717630932405658678658350493343183124757237606536694861414855751906297440754053215865838059324164695765980660553576246863227899497240675645023976661617781356692637369637687625196750409916884544671591803394789094982044473974554778161116000215815300535379038331733846061607316119449884386929471556066368303871584599673308179195366780757989901127980648024270177073680618896907063334188523003196330

private theorem base_eq : (familyWitnesses.map FamilyWitness.p).foldr Nat.lcm 1 = base := by
  decide +kernel

private theorem base_dvd {a m : ℕ} (hm : 0<m) (avoid : avoids a m) : base ∣ m := by
  rw [← base_eq]
  apply fold_dvd
  intro p hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact family_forces hm avoid v hv

private structure Rule where
  q : ℕ
  r : ℕ
  g : ℕ
  w : Family
  deriving DecidableEq

private structure Block where
  period : ℕ
  absent : List ℕ
  rules : List Rule
  deriving DecidableEq

private def divTest (g : ℕ) (absent : List ℕ) (d : ℕ) : Bool :=
  decide (g % d = 0) || absent.any (fun z => decide (d % z = 0))

private def allDivsFuel (q g : ℕ) (absent : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if q < d * d then true
    else
      (if q % d = 0 then divTest g absent d && divTest g absent (q / d) else true) &&
        allDivsFuel q g absent fuel (d + 1)

private theorem divTest_sound {g d : ℕ} {absent : List ℕ} (h : divTest g absent d = true) :
    d ∣ g ∨ ∃ z ∈ absent, z ∣ d := by
  rcases Bool.or_eq_true_iff.mp h with hg | hz
  · exact Or.inl (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hg))
  · obtain ⟨z, hzm, hzd⟩ := List.any_eq_true.mp hz
    exact Or.inr ⟨z, hzm, Nat.dvd_of_mod_eq_zero (of_decide_eq_true hzd)⟩

private theorem allDivsFuel_sound {q g : ℕ} {absent : List ℕ} :
    ∀ {fuel d m : ℕ}, allDivsFuel q g absent fuel d = true →
      d ≤ m → m * m ≤ q → m ∣ q →
      divTest g absent m = true ∧ divTest g absent (q / m) = true := by
  intro fuel
  induction fuel with
  | zero => intro d m h; simp [allDivsFuel] at h
  | succ fuel ih =>
    intro d m h dm sq md
    unfold allDivsFuel at h
    have nlt : ¬ q < d * d := by
      have : d * d ≤ m * m := Nat.mul_le_mul dm dm
      omega
    rw [if_neg nlt] at h
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : m = d
    · subst m
      rw [if_pos (Nat.mod_eq_zero_of_dvd md)] at here
      exact Bool.and_eq_true_iff.mp here
    · exact ih rest (by omega) sq md

private theorem div_check_sound {q g G : ℕ} {absent : List ℕ} (qpos : 0 < q)
    (ok : allDivsFuel q g absent (q + 1) 1 = true) (hGq : G ∣ q) :
    G ∣ g ∨ ∃ z ∈ absent, z ∣ G := by
  have Gpos : 0 < G := Nat.pos_of_dvd_of_pos hGq qpos
  let H := q / G
  have GH : G * H = q := Nat.mul_div_cancel' hGq
  have Hpos : 0 < H := by
    by_contra h
    have hz : H = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.mul_zero] at GH
    omega
  have Hq : H ∣ q := ⟨G, by rw [← GH, Nat.mul_comm]⟩
  rcases le_total G H with le | le
  · have sq : G * G ≤ q := by rw [← GH]; exact Nat.mul_le_mul_left G le
    exact divTest_sound (allDivsFuel_sound ok Gpos sq hGq).1
  · have sq : H * H ≤ q := by rw [← GH]; exact Nat.mul_le_mul_right H le
    have eqG : q / H = G := by
      have : H * G = q := by rw [Nat.mul_comm]; exact GH
      rw [← this, Nat.mul_div_cancel_left G Hpos]
    exact divTest_sound (eqG ▸ (allDivsFuel_sound ok Hpos sq Hq).2)

private def ruleOK (b : Block) (v : Rule) : Bool :=
  (ruleCheck v.q v.r v.w && decide (b.period % v.g = 0)) &&
    allDivsFuel v.q v.g b.absent (v.q + 1) 1

private def blockOK (b : Block) : Bool :=
  (decide (0<b.period) && b.rules.all (ruleOK b)) &&
    (List.range b.period).all (fun a =>
      b.rules.any (fun v => decide (a%v.g = v.r%v.g)))

/-- Each inner congruence at a blocked exponent pattern gives a genuine
hit of the underlying Type-I family when its small residue class matches. -/
private theorem blocked {b : Block} {a m : ℕ} (hm : 0<m)
    (avoid : avoids a m) (checked : blockOK b = true)
    (missing : ∀ z ∈ b.absent, ¬z ∣ m) : False := by
  obtain ⟨both,cover⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hpos,all⟩ := Bool.and_eq_true_iff.mp both
  have pos : 0<b.period := of_decide_eq_true hpos
  obtain ⟨v,hv,passes⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp cover (a%b.period) (List.mem_range.mpr (Nat.mod_lt _ pos)))
  obtain ⟨params,divs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all v hv)
  obtain ⟨cert,gdiv⟩ := Bool.and_eq_true_iff.mp params
  have valid : v.r<v.q ∧ v.w∈bank ∧ modulus v.w ∣ 278460*v.q ∧
      modulus v.w ∣ 278460*v.r+1+v.w.f := of_decide_eq_true cert
  have qpos : 0<v.q := lt_of_le_of_lt (Nat.zero_le _) valid.1
  let G := Nat.gcd v.q m
  have hGq : G∣v.q := Nat.gcd_dvd_left _ _
  have hGm : G∣m := Nat.gcd_dvd_right _ _
  have small : G ∣ v.g := by
    rcases div_check_sound qpos divs hGq with good | ⟨z, hz, hdiv⟩
    · exact good
    · exact False.elim ((missing z hz) (dvd_trans hdiv hGm))
  have dper : v.g∣b.period := Nat.dvd_of_mod_eq_zero (of_decide_eq_true gdiv)
  have beginEq : a ≡ v.r [MOD v.g] := by
    change a%v.g = v.r%v.g
    rw [← Nat.mod_mod_of_dvd a dper]
    exact of_decide_eq_true passes
  obtain ⟨t,hit⟩ := reaches qpos hm a v.r (Nat.ModEq.of_dvd small beginEq.symm)
  exact excluded_hit avoid cert hit

private def blocked0 : Block := ⟨5,[25],[⟨125,105,5,⟨125,1,449⟩⟩,⟨25,8,5,⟨15,5,194⟩⟩,⟨25,7,5,⟨15,5,29⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude0 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn25 : ¬25∣m) : False := by
  apply blocked (b := blocked0) hm h (by decide +kernel)
  intro z hz
  change z ∈ [25] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn25

private def blocked1 : Block := ⟨1,[41,43],[⟨1763,494,1,⟨82,43,7649⟩⟩]⟩

private theorem exclude1 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn41 : ¬41∣m) (hn43 : ¬43∣m) : False := by
  apply blocked (b := blocked1) hm h (by decide +kernel)
  intro z hz
  change z ∈ [41,43] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn41
  · exact hn43

private def blocked2 : Block := ⟨5,[47],[⟨235,105,5,⟨1410,2,5099⟩⟩,⟨235,162,5,⟨2,470,79⟩⟩,⟨235,8,5,⟨2,470,119⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude2 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn47 : ¬47∣m) : False := by
  apply blocked (b := blocked2) hm h (by decide +kernel)
  intro z hz
  change z ∈ [47] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn47

private def blocked3 : Block := ⟨2,[4,53],[⟨424,338,2,⟨16,106,39⟩⟩,⟨16,7,2,⟨32,2,539⟩⟩]⟩

private theorem exclude3 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn4 : ¬4∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked3) hm h (by decide +kernel)
  intro z hz
  change z ∈ [4,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn4
  · exact hn53

private def blocked4 : Block := ⟨1,[3,53],[⟨159,45,1,⟨1431,1,76409⟩⟩]⟩

private theorem exclude4 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn3 : ¬3∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked4) hm h (by decide +kernel)
  intro z hz
  change z ∈ [3,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn3
  · exact hn53

private def blocked5 : Block := ⟨25,[125,53],[⟨125,103,25,⟨75,15,494⟩⟩,⟨125,87,25,⟨75,15,854⟩⟩,⟨25,17,25,⟨50,6,179⟩⟩,⟨25,23,25,⟨50,6,419⟩⟩,⟨25,22,25,⟨325,1,129⟩⟩,⟨25,18,25,⟨325,1,4094⟩⟩,⟨25,2,25,⟨25,2,329⟩⟩,⟨25,13,25,⟨25,2,19⟩⟩,⟨25,8,25,⟨15,5,194⟩⟩,⟨25,7,25,⟨15,5,29⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude5 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn125 : ¬125∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked5) hm h (by decide +kernel)
  intro z hz
  change z ∈ [125,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn125
  · exact hn53

private def blocked6 : Block := ⟨5,[13,53],[⟨65,3,5,⟨845,1,1169⟩⟩,⟨65,62,5,⟨845,1,3054⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude6 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn13 : ¬13∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked6) hm h (by decide +kernel)
  intro z hz
  change z ∈ [13,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn13
  · exact hn53

private def blocked7 : Block := ⟨5,[41,53],[⟨265,170,5,⟨53,5,74⟩⟩,⟨205,98,5,⟨10,82,519⟩⟩,⟨205,157,5,⟨10,82,79⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude7 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn41 : ¬41∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked7) hm h (by decide +kernel)
  intro z hz
  change z ∈ [41,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn41
  · exact hn53

private def blocked8 : Block := ⟨1,[43,53],[⟨2279,1636,1,⟨53,43,144⟩⟩]⟩

private theorem exclude8 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn43 : ¬43∣m) (hn53 : ¬53∣m) : False := by
  apply blocked (b := blocked8) hm h (by decide +kernel)
  intro z hz
  change z ∈ [43,53] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn43
  · exact hn53

private def blocked9 : Block := ⟨5,[53,61],[⟨305,82,5,⟨1,915,104⟩⟩,⟨305,253,5,⟨1,915,44⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude9 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn61 : ¬61∣m) : False := by
  apply blocked (b := blocked9) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,61] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn61

private def blocked10 : Block := ⟨5,[53,73],[⟨265,170,5,⟨53,5,74⟩⟩,⟨365,182,5,⟨10,73,529⟩⟩,⟨365,173,5,⟨73,5,4594⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude10 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn73 : ¬73∣m) : False := by
  apply blocked (b := blocked10) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,73] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn73

private def blocked11 : Block := ⟨5,[53,101],[⟨505,302,5,⟨1010,1,2729⟩⟩,⟨505,353,5,⟨1010,1,1869⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude11 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn101 : ¬101∣m) : False := by
  apply blocked (b := blocked11) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,101] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn101

private def blocked12 : Block := ⟨5,[53,103],[⟨515,413,5,⟨1030,1,669⟩⟩,⟨515,307,5,⟨1030,1,7929⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude12 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn103 : ¬103∣m) : False := by
  apply blocked (b := blocked12) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,103] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn103

private def blocked13 : Block := ⟨5,[53,109],[⟨545,32,5,⟨1,545,29⟩⟩,⟨545,283,5,⟨1,545,94⟩⟩,⟨265,170,5,⟨53,5,74⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude13 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn109 : ¬109∣m) : False := by
  apply blocked (b := blocked13) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,109] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn109

private def blocked14 : Block := ⟨5,[59],[⟨295,282,5,⟨10,177,329⟩⟩,⟨295,43,5,⟨10,177,269⟩⟩,⟨295,35,5,⟨59,10,699⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude14 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn59 : ¬59∣m) : False := by
  apply blocked (b := blocked14) hm h (by decide +kernel)
  intro z hz
  change z ∈ [59] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn59

private def blocked15 : Block := ⟨20,[8,67],[⟨670,128,10,⟨40,67,1119⟩⟩,⟨670,342,10,⟨40,67,479⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩,⟨16,5,4,⟨32,2,19⟩⟩,⟨16,7,4,⟨32,2,539⟩⟩]⟩

private theorem exclude15 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn8 : ¬8∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked15) hm h (by decide +kernel)
  intro z hz
  change z ∈ [8,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn8
  · exact hn67

private def blocked16 : Block := ⟨1,[3,67],[⟨201,173,1,⟨27,67,89⟩⟩]⟩

private theorem exclude16 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn3 : ¬3∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked16) hm h (by decide +kernel)
  intro z hz
  change z ∈ [3,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn3
  · exact hn67

private def blocked17 : Block := ⟨25,[125,67],[⟨125,103,25,⟨75,15,494⟩⟩,⟨125,87,25,⟨75,15,854⟩⟩,⟨25,17,25,⟨50,6,179⟩⟩,⟨25,23,25,⟨50,6,419⟩⟩,⟨25,22,25,⟨325,1,129⟩⟩,⟨25,18,25,⟨325,1,4094⟩⟩,⟨25,2,25,⟨25,2,329⟩⟩,⟨25,13,25,⟨25,2,19⟩⟩,⟨25,8,25,⟨15,5,194⟩⟩,⟨25,7,25,⟨15,5,29⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude17 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn125 : ¬125∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked17) hm h (by decide +kernel)
  intro z hz
  change z ∈ [125,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn125
  · exact hn67

private def blocked18 : Block := ⟨5,[13,67],[⟨65,3,5,⟨845,1,1169⟩⟩,⟨65,62,5,⟨845,1,3054⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude18 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn13 : ¬13∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked18) hm h (by decide +kernel)
  intro z hz
  change z ∈ [13,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn13
  · exact hn67

private def blocked19 : Block := ⟨5,[41,67],[⟨335,325,5,⟨67,30,749⟩⟩,⟨205,98,5,⟨10,82,519⟩⟩,⟨205,157,5,⟨10,82,79⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude19 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn41 : ¬41∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked19) hm h (by decide +kernel)
  intro z hz
  change z ∈ [41,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn41
  · exact hn67

private def blocked20 : Block := ⟨5,[43,67],[⟨215,207,5,⟨35,43,279⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨215,188,5,⟨35,43,944⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude20 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn43 : ¬43∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked20) hm h (by decide +kernel)
  intro z hz
  change z ∈ [43,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn43
  · exact hn67

private def blocked21 : Block := ⟨3,[53,67],[⟨201,151,3,⟨27,67,2744⟩⟩,⟨159,45,3,⟨1431,1,76409⟩⟩,⟨201,173,3,⟨27,67,89⟩⟩]⟩

private theorem exclude21 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn53 : ¬53∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked21) hm h (by decide +kernel)
  intro z hz
  change z ∈ [53,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn53
  · exact hn67

private def blocked22 : Block := ⟨5,[61,67],[⟨305,82,5,⟨1,915,104⟩⟩,⟨305,253,5,⟨1,915,44⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude22 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn61 : ¬61∣m) (hn67 : ¬67∣m) : False := by
  apply blocked (b := blocked22) hm h (by decide +kernel)
  intro z hz
  change z ∈ [61,67] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn61
  · exact hn67

private def blocked23 : Block := ⟨5,[67,73],[⟨365,182,5,⟨10,73,529⟩⟩,⟨365,173,5,⟨73,5,4594⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude23 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn67 : ¬67∣m) (hn73 : ¬73∣m) : False := by
  apply blocked (b := blocked23) hm h (by decide +kernel)
  intro z hz
  change z ∈ [67,73] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn67
  · exact hn73

private def blocked24 : Block := ⟨5,[67,101],[⟨505,302,5,⟨1010,1,2729⟩⟩,⟨505,353,5,⟨1010,1,1869⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude24 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn67 : ¬67∣m) (hn101 : ¬101∣m) : False := by
  apply blocked (b := blocked24) hm h (by decide +kernel)
  intro z hz
  change z ∈ [67,101] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn67
  · exact hn101

private def blocked25 : Block := ⟨5,[67,103],[⟨515,413,5,⟨1030,1,669⟩⟩,⟨515,307,5,⟨1030,1,7929⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude25 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn67 : ¬67∣m) (hn103 : ¬103∣m) : False := by
  apply blocked (b := blocked25) hm h (by decide +kernel)
  intro z hz
  change z ∈ [67,103] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn67
  · exact hn103

private def blocked26 : Block := ⟨5,[67,109],[⟨545,32,5,⟨1,545,29⟩⟩,⟨545,283,5,⟨1,545,94⟩⟩,⟨335,325,5,⟨67,30,749⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude26 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn67 : ¬67∣m) (hn109 : ¬109∣m) : False := by
  apply blocked (b := blocked26) hm h (by decide +kernel)
  intro z hz
  change z ∈ [67,109] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn67
  · exact hn109

private def blocked27 : Block := ⟨5,[71],[⟨355,75,5,⟨426,5,149⟩⟩,⟨355,248,5,⟨710,1,69⟩⟩,⟨355,347,5,⟨355,1,54⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude27 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn71 : ¬71∣m) : False := by
  apply blocked (b := blocked27) hm h (by decide +kernel)
  intro z hz
  change z ∈ [71] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn71

private def blocked28 : Block := ⟨40,[16,73],[⟨320,145,40,⟨640,2,13699⟩⟩,⟨320,155,40,⟨640,2,299⟩⟩,⟨16,5,8,⟨32,2,19⟩⟩,⟨16,7,8,⟨32,2,539⟩⟩,⟨365,182,5,⟨10,73,529⟩⟩,⟨365,173,5,⟨73,5,4594⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩,⟨146,22,2,⟨8,73,39⟩⟩]⟩

private theorem exclude28 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn16 : ¬16∣m) (hn73 : ¬73∣m) : False := by
  apply blocked (b := blocked28) hm h (by decide +kernel)
  intro z hz
  change z ∈ [16,73] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn16
  · exact hn73

private def blocked29 : Block := ⟨4,[61,73],[⟨244,65,4,⟨488,2,19⟩⟩,⟨244,119,4,⟨488,2,125339⟩⟩,⟨146,22,2,⟨8,73,39⟩⟩]⟩

private theorem exclude29 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn61 : ¬61∣m) (hn73 : ¬73∣m) : False := by
  apply blocked (b := blocked29) hm h (by decide +kernel)
  intro z hz
  change z ∈ [61,73] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn61
  · exact hn73

private def blocked30 : Block := ⟨2,[73,103],[⟨206,143,2,⟨412,2,19⟩⟩,⟨146,22,2,⟨8,73,39⟩⟩]⟩

private theorem exclude30 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn73 : ¬73∣m) (hn103 : ¬103∣m) : False := by
  apply blocked (b := blocked30) hm h (by decide +kernel)
  intro z hz
  change z ∈ [73,103] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn73
  · exact hn103

private def blocked31 : Block := ⟨5,[79],[⟨395,293,5,⟨79,10,2419⟩⟩,⟨395,272,5,⟨79,10,129⟩⟩,⟨395,230,5,⟨1185,1,9374⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude31 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn79 : ¬79∣m) : False := by
  apply blocked (b := blocked31) hm h (by decide +kernel)
  intro z hz
  change z ∈ [79] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn79

private def blocked32 : Block := ⟨5,[83],[⟨415,172,5,⟨415,1,29⟩⟩,⟨415,308,5,⟨415,1,294⟩⟩,⟨415,35,5,⟨415,1,174⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude32 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn83 : ¬83∣m) : False := by
  apply blocked (b := blocked32) hm h (by decide +kernel)
  intro z hz
  change z ∈ [83] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn83

private def blocked33 : Block := ⟨5,[89],[⟨445,168,5,⟨445,2,6019⟩⟩,⟨445,92,5,⟨445,2,329⟩⟩,⟨445,110,5,⟨1335,1,974⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude33 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn89 : ¬89∣m) : False := by
  apply blocked (b := blocked33) hm h (by decide +kernel)
  intro z hz
  change z ∈ [89] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn89

private def blocked34 : Block := ⟨5,[97],[⟨485,480,5,⟨97,5,349⟩⟩,⟨485,158,5,⟨5,97,94⟩⟩,⟨485,12,5,⟨5,97,129⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude34 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn97 : ¬97∣m) : False := by
  apply blocked (b := blocked34) hm h (by decide +kernel)
  intro z hz
  change z ∈ [97] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn97

private def blocked35 : Block := ⟨5,[107],[⟨535,390,5,⟨107,10,249⟩⟩,⟨535,267,5,⟨535,1,129⟩⟩,⟨535,113,5,⟨5,107,44⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude35 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn107 : ¬107∣m) : False := by
  apply blocked (b := blocked35) hm h (by decide +kernel)
  intro z hz
  change z ∈ [107] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn107

private def blocked36 : Block := ⟨5,[113],[⟨565,482,5,⟨565,1,854⟩⟩,⟨565,248,5,⟨565,1,1869⟩⟩,⟨565,350,5,⟨565,1,32574⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude36 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn113 : ¬113∣m) : False := by
  apply blocked (b := blocked36) hm h (by decide +kernel)
  intro z hz
  change z ∈ [113] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst z
  exact hn113

private def blocked37 : Block := ⟨25,[125,127],[⟨125,87,25,⟨75,15,854⟩⟩,⟨25,17,25,⟨50,6,179⟩⟩,⟨25,22,25,⟨325,1,129⟩⟩,⟨25,2,25,⟨25,2,329⟩⟩,⟨25,7,25,⟨15,5,29⟩⟩,⟨635,63,5,⟨381,5,2069⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude37 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn125 : ¬125∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked37) hm h (by decide +kernel)
  intro z hz
  change z ∈ [125,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn125
  · exact hn127

private def blocked38 : Block := ⟨5,[13,127],[⟨65,3,5,⟨845,1,1169⟩⟩,⟨65,62,5,⟨845,1,3054⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude38 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn13 : ¬13∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked38) hm h (by decide +kernel)
  intro z hz
  change z ∈ [13,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn13
  · exact hn127

private def blocked39 : Block := ⟨5,[41,127],[⟨635,250,5,⟨5,127,49⟩⟩,⟨205,98,5,⟨10,82,519⟩⟩,⟨205,157,5,⟨10,82,79⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude39 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn41 : ¬41∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked39) hm h (by decide +kernel)
  intro z hz
  change z ∈ [41,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn41
  · exact hn127

private def blocked40 : Block := ⟨5,[43,127],[⟨215,207,5,⟨35,43,279⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨215,188,5,⟨35,43,944⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude40 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn43 : ¬43∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked40) hm h (by decide +kernel)
  intro z hz
  change z ∈ [43,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn43
  · exact hn127

private def blocked41 : Block := ⟨5,[61,127],[⟨305,82,5,⟨1,915,104⟩⟩,⟨305,253,5,⟨1,915,44⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude41 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn61 : ¬61∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked41) hm h (by decide +kernel)
  intro z hz
  change z ∈ [61,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn61
  · exact hn127

private def blocked42 : Block := ⟨5,[73,127],[⟨635,250,5,⟨5,127,49⟩⟩,⟨365,182,5,⟨10,73,529⟩⟩,⟨365,173,5,⟨73,5,4594⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude42 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn73 : ¬73∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked42) hm h (by decide +kernel)
  intro z hz
  change z ∈ [73,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn73
  · exact hn127

private def blocked43 : Block := ⟨5,[101,127],[⟨505,302,5,⟨1010,1,2729⟩⟩,⟨505,353,5,⟨1010,1,1869⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude43 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn101 : ¬101∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked43) hm h (by decide +kernel)
  intro z hz
  change z ∈ [101,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn101
  · exact hn127

private def blocked44 : Block := ⟨5,[103,127],[⟨515,307,5,⟨1030,1,7929⟩⟩,⟨635,63,5,⟨381,5,2069⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude44 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn103 : ¬103∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked44) hm h (by decide +kernel)
  intro z hz
  change z ∈ [103,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn103
  · exact hn127

private def blocked45 : Block := ⟨5,[109,127],[⟨545,32,5,⟨1,545,29⟩⟩,⟨545,283,5,⟨1,545,94⟩⟩,⟨635,250,5,⟨5,127,49⟩⟩,⟨5,4,5,⟨5,1,9⟩⟩,⟨5,1,5,⟨5,1,14⟩⟩]⟩

private theorem exclude45 {a m : ℕ} (hm : 0<m) (h : avoids a m) (hn109 : ¬109∣m) (hn127 : ¬127∣m) : False := by
  apply blocked (b := blocked45) hm h (by decide +kernel)
  intro z hz
  change z ∈ [109,127] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hn109
  · exact hn127

private def winner0 : ℕ := 256923568408041664573808687443482383705572059648196592975045111683667845077418045916246929215151719787473277261902525884243318651753760474476810819657510053658213369784619350264357712346256008154615872178629351244315661655408650768248074281675976309277167812333710528363767055124212780077034845537440273078795561878732292917646652288174056451173275203614646237505175191357160701732288276609732510005281299021061586826873542806967443151746580528615002067444361933858100053715224020382032732813000153960381279694193316964674979848863089854628926055244361369091674620774931147088305517422463383757652483233758417653761292237865226935913974901738343526993633209043526098022447803511244490779847458777652831128664201239082392731326440903782555027975219112054975318335141915313371175498383953933551024926512469968714411345674367548653517182712406517175659169547339940070620886156336285295450

private theorem choose0 {m : ℕ} (hb : base∣m)
    (h25 : 25∣m) (h41 : 41∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h67 : 67∣m) (h71 : 71∣m) (h73 : 73∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h107 : 107∣m) (h113 : 113∣m) (h127 : 127∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner0,by decide +kernel,?_⟩
  have eqn : ([base,25,41,47,53,59,67,71,73,79,83,89,97,107,113,127] : List ℕ).foldr Nat.lcm 1 = winner0 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner1 : ℕ := 269456425403555892113994477074871768276575574752986670681144873229212618008023804253624828201256681728325632250288014951767382976229553668353728420616412983104955485383869074667497112948512398796304451309294197646477401248355414220357736441757731251193127217813403724869316667569296330324695081905120286399712418555743624279483074351011815302450020335498287517383476420203851467670448680346792632444563313607454834964769813187795123305490316164157197290246525930631665909994015436010424573438024551714546220167080795841000588621978362530464483423792866801730292894959074129873100908516242085404367238513453950222237452834834262396202461482310945650261615316801746883291835501243500319598376603108270042403233186665379094815781389240552435761047181019960096065571002496548169769425134390710797416386342346552554138728390190355904908264795938542403740104647210181049675563529816104090350

private theorem choose1 {m : ℕ} (hb : base∣m)
    (h25 : 25∣m) (h43 : 43∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h67 : 67∣m) (h71 : 71∣m) (h73 : 73∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h107 : 107∣m) (h113 : 113∣m) (h127 : 127∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner1,by decide +kernel,?_⟩
  have eqn : ([base,25,43,47,53,59,67,71,73,79,83,89,97,107,113,127] : List ℕ).foldr Nat.lcm 1 = winner1 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner2 : ℕ := 176904195102216523673122189940536966227080465837766486976680376625587404999607406300468981507813507443802148058798199466378166694681520773823320808757055963521595024915809685228598302100989205395665920536803091930743594759554252359112619256084401002869966615330707205447621743270731933942357253097176683370309316743460273578254675761818914704955801436088857239478905833128442815231119697746734176478156975534173145209122900762320706336703974297127458409835937099225253987670438632335376620302912873132391844418478532656334564207167867787028333414257569587068821001899056701058172445585242459194447183798104563081488460178685722831599726499465426014257643556429641038232881046516290316226825379013697834299331197412071745044484825008051045834604745389703168210969829770291935462537681795349534365985016750554896728381903786444733155995504882207935853869837362941749447783859754617042335600

private theorem choose2 {m : ℕ} (hb : base∣m)
    (h16 : 16∣m) (h25 : 25∣m) (h41 : 41∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h61 : 61∣m) (h67 : 67∣m) (h71 : 71∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h103 : 103∣m) (h107 : 107∣m) (h113 : 113∣m) (h127 : 127∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner2,by decide +kernel,?_⟩
  have eqn : ([base,16,25,41,47,53,59,61,67,71,79,83,89,97,103,107,113,127] : List ℕ).foldr Nat.lcm 1 = winner2 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner3 : ℕ := 185533668034031963852298882132758281652791708073755096097494053534152644267880938315126004995999532197158350403129818952542955313934277884741531579915936742229965513936093084508042121715671605658869136172744706171267672552703240279069332390527542515205086938029766093518237438064426174622472241053136521583495137072409555216218318481907642251539011262239533202380315873768854659876540170807550477769774388974864518146153286165360740792152948653084895405437690128455754182190947833912712065195737891333971934390111631810302103924590690605907764312514036396194129343455108247451254028296717701106371436666304785670829360675206977603872883889683251673489723729914013771805216707321963014579353446282658704265152231432172805778362133545029145631414732969688688611504943417623249387539519931708048237496480982289281934644435678466427456287968534998566871131780648938907957431852913378849278800

private theorem choose3 {m : ℕ} (hb : base∣m)
    (h16 : 16∣m) (h25 : 25∣m) (h43 : 43∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h61 : 61∣m) (h67 : 67∣m) (h71 : 71∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h103 : 103∣m) (h107 : 107∣m) (h113 : 113∣m) (h127 : 127∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner3,by decide +kernel,?_⟩
  have eqn : ([base,16,25,43,47,53,59,61,67,71,79,83,89,97,103,107,113,127] : List ℕ).foldr Nat.lcm 1 = winner3 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner4 : ℕ := 44276404741292232865076046164453207110908847784681371457401133180651708903467804486403809325418757183016589245185528404954716670652584582392352983737164362120420725868798966956312377850845108722105682587527486300632235145071281557115710874145322942911962767571041483312345722306363380516174585119417029324104311255264468879127206937447427133461445994501233252708688654202675091108016756395231590273830912608913225709700117978044256363024814356494559540032998911596980629928029243576493596019580818476214831882144212589798945315708275932958504273959895748020695376584309535021963675778403943836605072859421905310399806252402233618019773571304736593980947800266453535642262740366706039559885478508786408301793473392304456101786596025159260038820139321181760283595771258202863527918198429587162973726105585618234338387520176651838621804077006826849254618387377829053860459246615709939476654520500

private theorem choose4 {m : ℕ} (hb : base∣m)
    (h4 : 4∣m) (h3 : 3∣m) (h125 : 125∣m) (h13 : 13∣m) (h41 : 41∣m) (h43 : 43∣m) (h47 : 47∣m) (h59 : 59∣m) (h61 : 61∣m) (h67 : 67∣m) (h71 : 71∣m) (h73 : 73∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h101 : 101∣m) (h103 : 103∣m) (h107 : 107∣m) (h109 : 109∣m) (h113 : 113∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner4,by decide +kernel,?_⟩
  have eqn : ([base,4,3,125,13,41,43,47,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ).foldr Nat.lcm 1 = winner4 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner5 : ℕ := 70049237351895174383553147663164775429199072614570527977380897270881808115934138441176175947677436737309827761039791207838805478942895010949095765315513766936785028986458067124912120181934052605122423198177814147268909333993370821705453024767227342517433632276573093001621590514545049771858298845644852363508313329224383599813193065215332479804675752494488429658522348440053129215668301162605202522777264724549282466092723965264047380307915250573482257365640069093730548841359698792661510120530847141474211634437112455502809006941451476023902284175357452092443431610997174810867904962848030547464742135801820341826559145591593485225313411317941477044484579526030966837012693714490152139520309282557601193882211635586154429692226547266889016640817433511441642703757512977664685960134828899093659924883463813922983120554309329774535988539742143970462530583015669846406099703600973934097393719000

private theorem choose5 {m : ℕ} (hb : base∣m)
    (h8 : 8∣m) (h3 : 3∣m) (h125 : 125∣m) (h13 : 13∣m) (h41 : 41∣m) (h43 : 43∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h61 : 61∣m) (h71 : 71∣m) (h73 : 73∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h101 : 101∣m) (h103 : 103∣m) (h107 : 107∣m) (h109 : 109∣m) (h113 : 113∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner5,by decide +kernel,?_⟩
  have eqn : ([base,8,3,125,13,41,43,47,53,59,61,71,73,79,83,89,97,101,103,107,109,113] : List ℕ).foldr Nat.lcm 1 = winner5 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def winner6 : ℕ := 391108241881414723641505074452669996146361488764685447873710009762423428647298939629900315707865688449979871665805500910433330590764497144465784689678285198730383078507724208114092671015798460378600196189826128988918077114796320421188779388283685995722337780210866435925720547039543194559542168554850425696254749421502808432290327947452273012242772951427560398926749778790296638120814681491212380752173061378733493769017708806057597873385860149035275936958157052439995564364258318259026764839630563206564348292273877876557350288756437407800121086645745774182809159828067559360679136042568170556678143591560163575198288562886396959174666546525173246831705569020339564839987539905903349445655060160946606665842348298689362232448264888906797009577897337105549171762646114125294496610752794686606267913932672961069989089761560424574492602680226970501749129088504156642434056678438771132043781597750

private theorem choose6 {m : ℕ} (hb : base∣m)
    (h125 : 125∣m) (h13 : 13∣m) (h41 : 41∣m) (h43 : 43∣m) (h47 : 47∣m) (h53 : 53∣m) (h59 : 59∣m) (h61 : 61∣m) (h67 : 67∣m) (h71 : 71∣m) (h73 : 73∣m) (h79 : 79∣m) (h83 : 83∣m) (h89 : 89∣m) (h97 : 97∣m) (h101 : 101∣m) (h103 : 103∣m) (h107 : 107∣m) (h109 : 109∣m) (h113 : 113∣m) : ∃ n∈periods, n∣m := by
  refine ⟨winner6,by decide +kernel,?_⟩
  have eqn : ([base,125,13,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ).foldr Nat.lcm 1 = winner6 := by decide +kernel
  rw [←eqn]
  apply fold_dvd
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Every positive period of a family-avoiding progression is divisible
by at least one of the seven explicit periods. -/
theorem necessary {a m : ℕ} (hm : 0<m) (avoid : avoids a m) : ∃ n∈periods, n∣m := by
  have hb := base_dvd hm avoid
  by_cases h53 : 53∣m
  · by_cases h67 : 67∣m
    · by_cases h127 : 127∣m
      · by_cases h73 : 73∣m
        · by_cases h47 : 47∣m
          · by_cases h59 : 59∣m
            · by_cases h71 : 71∣m
              · by_cases h79 : 79∣m
                · by_cases h83 : 83∣m
                  · by_cases h89 : 89∣m
                    · by_cases h97 : 97∣m
                      · by_cases h107 : 107∣m
                        · by_cases h113 : 113∣m
                          · by_cases h25 : 25∣m
                            · by_cases h41 : 41∣m
                              · exact choose0 hb h25 h41 h47 h53 h59 h67 h71 h73 h79 h83 h89 h97 h107 h113 h127
                              · by_cases h43 : 43∣m
                                · exact choose1 hb h25 h43 h47 h53 h59 h67 h71 h73 h79 h83 h89 h97 h107 h113 h127
                                · exact False.elim (exclude1 hm avoid h41 h43)
                            · exact False.elim (exclude0 hm avoid h25)
                          · exact False.elim (exclude36 hm avoid h113)
                        · exact False.elim (exclude35 hm avoid h107)
                      · exact False.elim (exclude34 hm avoid h97)
                    · exact False.elim (exclude33 hm avoid h89)
                  · exact False.elim (exclude32 hm avoid h83)
                · exact False.elim (exclude31 hm avoid h79)
              · exact False.elim (exclude27 hm avoid h71)
            · exact False.elim (exclude14 hm avoid h59)
          · exact False.elim (exclude2 hm avoid h47)
        · by_cases h16 : 16∣m
          · by_cases h25 : 25∣m
            · by_cases h47 : 47∣m
              · by_cases h59 : 59∣m
                · by_cases h61 : 61∣m
                  · by_cases h71 : 71∣m
                    · by_cases h79 : 79∣m
                      · by_cases h83 : 83∣m
                        · by_cases h89 : 89∣m
                          · by_cases h97 : 97∣m
                            · by_cases h103 : 103∣m
                              · by_cases h107 : 107∣m
                                · by_cases h113 : 113∣m
                                  · by_cases h41 : 41∣m
                                    · exact choose2 hb h16 h25 h41 h47 h53 h59 h61 h67 h71 h79 h83 h89 h97 h103 h107 h113 h127
                                    · by_cases h43 : 43∣m
                                      · exact choose3 hb h16 h25 h43 h47 h53 h59 h61 h67 h71 h79 h83 h89 h97 h103 h107 h113 h127
                                      · exact False.elim (exclude1 hm avoid h41 h43)
                                  · exact False.elim (exclude36 hm avoid h113)
                                · exact False.elim (exclude35 hm avoid h107)
                              · exact False.elim (exclude30 hm avoid h73 h103)
                            · exact False.elim (exclude34 hm avoid h97)
                          · exact False.elim (exclude33 hm avoid h89)
                        · exact False.elim (exclude32 hm avoid h83)
                      · exact False.elim (exclude31 hm avoid h79)
                    · exact False.elim (exclude27 hm avoid h71)
                  · exact False.elim (exclude29 hm avoid h61 h73)
                · exact False.elim (exclude14 hm avoid h59)
              · exact False.elim (exclude2 hm avoid h47)
            · exact False.elim (exclude0 hm avoid h25)
          · exact False.elim (exclude28 hm avoid h16 h73)
      · by_cases h73 : 73∣m
        · by_cases h25 : 25∣m
          · by_cases h41 : 41∣m
            · by_cases h13 : 13∣m
              · by_cases h43 : 43∣m
                · by_cases h47 : 47∣m
                  · by_cases h59 : 59∣m
                    · by_cases h61 : 61∣m
                      · by_cases h71 : 71∣m
                        · by_cases h79 : 79∣m
                          · by_cases h83 : 83∣m
                            · by_cases h89 : 89∣m
                              · by_cases h97 : 97∣m
                                · by_cases h101 : 101∣m
                                  · by_cases h103 : 103∣m
                                    · by_cases h107 : 107∣m
                                      · by_cases h109 : 109∣m
                                        · by_cases h113 : 113∣m
                                          · by_cases h125 : 125∣m
                                            · exact choose6 hb h125 h13 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
                                            · exact False.elim (exclude37 hm avoid h125 h127)
                                          · exact False.elim (exclude36 hm avoid h113)
                                        · exact False.elim (exclude45 hm avoid h109 h127)
                                      · exact False.elim (exclude35 hm avoid h107)
                                    · exact False.elim (exclude44 hm avoid h103 h127)
                                  · exact False.elim (exclude43 hm avoid h101 h127)
                                · exact False.elim (exclude34 hm avoid h97)
                              · exact False.elim (exclude33 hm avoid h89)
                            · exact False.elim (exclude32 hm avoid h83)
                          · exact False.elim (exclude31 hm avoid h79)
                        · exact False.elim (exclude27 hm avoid h71)
                      · exact False.elim (exclude41 hm avoid h61 h127)
                    · exact False.elim (exclude14 hm avoid h59)
                  · exact False.elim (exclude2 hm avoid h47)
                · exact False.elim (exclude40 hm avoid h43 h127)
              · exact False.elim (exclude38 hm avoid h13 h127)
            · exact False.elim (exclude39 hm avoid h41 h127)
          · exact False.elim (exclude0 hm avoid h25)
        · exact False.elim (exclude42 hm avoid h73 h127)
    · by_cases h127 : 127∣m
      · by_cases h73 : 73∣m
        · by_cases h25 : 25∣m
          · by_cases h41 : 41∣m
            · by_cases h3 : 3∣m
              · by_cases h8 : 8∣m
                · by_cases h13 : 13∣m
                  · by_cases h43 : 43∣m
                    · by_cases h47 : 47∣m
                      · by_cases h59 : 59∣m
                        · by_cases h61 : 61∣m
                          · by_cases h71 : 71∣m
                            · by_cases h79 : 79∣m
                              · by_cases h83 : 83∣m
                                · by_cases h89 : 89∣m
                                  · by_cases h97 : 97∣m
                                    · by_cases h101 : 101∣m
                                      · by_cases h103 : 103∣m
                                        · by_cases h107 : 107∣m
                                          · by_cases h109 : 109∣m
                                            · by_cases h113 : 113∣m
                                              · by_cases h125 : 125∣m
                                                · exact choose5 hb h8 h3 h125 h13 h41 h43 h47 h53 h59 h61 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
                                                · exact False.elim (exclude17 hm avoid h125 h67)
                                              · exact False.elim (exclude36 hm avoid h113)
                                            · exact False.elim (exclude26 hm avoid h67 h109)
                                          · exact False.elim (exclude35 hm avoid h107)
                                        · exact False.elim (exclude25 hm avoid h67 h103)
                                      · exact False.elim (exclude24 hm avoid h67 h101)
                                    · exact False.elim (exclude34 hm avoid h97)
                                  · exact False.elim (exclude33 hm avoid h89)
                                · exact False.elim (exclude32 hm avoid h83)
                              · exact False.elim (exclude31 hm avoid h79)
                            · exact False.elim (exclude27 hm avoid h71)
                          · exact False.elim (exclude22 hm avoid h61 h67)
                        · exact False.elim (exclude14 hm avoid h59)
                      · exact False.elim (exclude2 hm avoid h47)
                    · exact False.elim (exclude20 hm avoid h43 h67)
                  · exact False.elim (exclude18 hm avoid h13 h67)
                · exact False.elim (exclude15 hm avoid h8 h67)
              · exact False.elim (exclude16 hm avoid h3 h67)
            · exact False.elim (exclude19 hm avoid h41 h67)
          · exact False.elim (exclude0 hm avoid h25)
        · exact False.elim (exclude23 hm avoid h67 h73)
      · by_cases h73 : 73∣m
        · by_cases h25 : 25∣m
          · by_cases h41 : 41∣m
            · by_cases h13 : 13∣m
              · by_cases h43 : 43∣m
                · by_cases h61 : 61∣m
                  · by_cases h101 : 101∣m
                    · by_cases h103 : 103∣m
                      · by_cases h109 : 109∣m
                        · by_cases h125 : 125∣m
                          · by_cases h3 : 3∣m
                            · by_cases h8 : 8∣m
                              · by_cases h47 : 47∣m
                                · by_cases h59 : 59∣m
                                  · by_cases h71 : 71∣m
                                    · by_cases h79 : 79∣m
                                      · by_cases h83 : 83∣m
                                        · by_cases h89 : 89∣m
                                          · by_cases h97 : 97∣m
                                            · by_cases h107 : 107∣m
                                              · by_cases h113 : 113∣m
                                                · exact choose5 hb h8 h3 h125 h13 h41 h43 h47 h53 h59 h61 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
                                                · exact False.elim (exclude36 hm avoid h113)
                                              · exact False.elim (exclude35 hm avoid h107)
                                            · exact False.elim (exclude34 hm avoid h97)
                                          · exact False.elim (exclude33 hm avoid h89)
                                        · exact False.elim (exclude32 hm avoid h83)
                                      · exact False.elim (exclude31 hm avoid h79)
                                    · exact False.elim (exclude27 hm avoid h71)
                                  · exact False.elim (exclude14 hm avoid h59)
                                · exact False.elim (exclude2 hm avoid h47)
                              · exact False.elim (exclude15 hm avoid h8 h67)
                            · exact False.elim (exclude16 hm avoid h3 h67)
                          · exact False.elim (exclude17 hm avoid h125 h67)
                        · exact False.elim (exclude26 hm avoid h67 h109)
                      · exact False.elim (exclude25 hm avoid h67 h103)
                    · exact False.elim (exclude24 hm avoid h67 h101)
                  · exact False.elim (exclude22 hm avoid h61 h67)
                · exact False.elim (exclude20 hm avoid h43 h67)
              · exact False.elim (exclude18 hm avoid h13 h67)
            · exact False.elim (exclude19 hm avoid h41 h67)
          · exact False.elim (exclude0 hm avoid h25)
        · exact False.elim (exclude23 hm avoid h67 h73)
  · by_cases h67 : 67∣m
    · by_cases h127 : 127∣m
      · by_cases h73 : 73∣m
        · by_cases h25 : 25∣m
          · by_cases h41 : 41∣m
            · by_cases h3 : 3∣m
              · by_cases h4 : 4∣m
                · by_cases h13 : 13∣m
                  · by_cases h43 : 43∣m
                    · by_cases h47 : 47∣m
                      · by_cases h59 : 59∣m
                        · by_cases h61 : 61∣m
                          · by_cases h71 : 71∣m
                            · by_cases h79 : 79∣m
                              · by_cases h83 : 83∣m
                                · by_cases h89 : 89∣m
                                  · by_cases h97 : 97∣m
                                    · by_cases h101 : 101∣m
                                      · by_cases h103 : 103∣m
                                        · by_cases h107 : 107∣m
                                          · by_cases h109 : 109∣m
                                            · by_cases h113 : 113∣m
                                              · by_cases h125 : 125∣m
                                                · exact choose4 hb h4 h3 h125 h13 h41 h43 h47 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
                                                · exact False.elim (exclude5 hm avoid h125 h53)
                                              · exact False.elim (exclude36 hm avoid h113)
                                            · exact False.elim (exclude13 hm avoid h53 h109)
                                          · exact False.elim (exclude35 hm avoid h107)
                                        · exact False.elim (exclude12 hm avoid h53 h103)
                                      · exact False.elim (exclude11 hm avoid h53 h101)
                                    · exact False.elim (exclude34 hm avoid h97)
                                  · exact False.elim (exclude33 hm avoid h89)
                                · exact False.elim (exclude32 hm avoid h83)
                              · exact False.elim (exclude31 hm avoid h79)
                            · exact False.elim (exclude27 hm avoid h71)
                          · exact False.elim (exclude9 hm avoid h53 h61)
                        · exact False.elim (exclude14 hm avoid h59)
                      · exact False.elim (exclude2 hm avoid h47)
                    · exact False.elim (exclude8 hm avoid h43 h53)
                  · exact False.elim (exclude6 hm avoid h13 h53)
                · exact False.elim (exclude3 hm avoid h4 h53)
              · exact False.elim (exclude4 hm avoid h3 h53)
            · exact False.elim (exclude7 hm avoid h41 h53)
          · exact False.elim (exclude0 hm avoid h25)
        · exact False.elim (exclude10 hm avoid h53 h73)
      · by_cases h73 : 73∣m
        · by_cases h25 : 25∣m
          · by_cases h41 : 41∣m
            · by_cases h13 : 13∣m
              · by_cases h43 : 43∣m
                · by_cases h61 : 61∣m
                  · by_cases h101 : 101∣m
                    · by_cases h103 : 103∣m
                      · by_cases h109 : 109∣m
                        · by_cases h125 : 125∣m
                          · by_cases h3 : 3∣m
                            · by_cases h4 : 4∣m
                              · by_cases h47 : 47∣m
                                · by_cases h59 : 59∣m
                                  · by_cases h71 : 71∣m
                                    · by_cases h79 : 79∣m
                                      · by_cases h83 : 83∣m
                                        · by_cases h89 : 89∣m
                                          · by_cases h97 : 97∣m
                                            · by_cases h107 : 107∣m
                                              · by_cases h113 : 113∣m
                                                · exact choose4 hb h4 h3 h125 h13 h41 h43 h47 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
                                                · exact False.elim (exclude36 hm avoid h113)
                                              · exact False.elim (exclude35 hm avoid h107)
                                            · exact False.elim (exclude34 hm avoid h97)
                                          · exact False.elim (exclude33 hm avoid h89)
                                        · exact False.elim (exclude32 hm avoid h83)
                                      · exact False.elim (exclude31 hm avoid h79)
                                    · exact False.elim (exclude27 hm avoid h71)
                                  · exact False.elim (exclude14 hm avoid h59)
                                · exact False.elim (exclude2 hm avoid h47)
                              · exact False.elim (exclude3 hm avoid h4 h53)
                            · exact False.elim (exclude4 hm avoid h3 h53)
                          · exact False.elim (exclude5 hm avoid h125 h53)
                        · exact False.elim (exclude13 hm avoid h53 h109)
                      · exact False.elim (exclude12 hm avoid h53 h103)
                    · exact False.elim (exclude11 hm avoid h53 h101)
                  · exact False.elim (exclude9 hm avoid h53 h61)
                · exact False.elim (exclude8 hm avoid h43 h53)
              · exact False.elim (exclude6 hm avoid h13 h53)
            · exact False.elim (exclude7 hm avoid h41 h53)
          · exact False.elim (exclude0 hm avoid h25)
        · exact False.elim (exclude10 hm avoid h53 h73)
    · exact False.elim (exclude21 hm avoid h53 h67)

/-- The integer and prime realizability criteria agree exactly. -/
theorem prime_periods_iff (m : ℕ) (hm : 0<m) :
    (∃ b, avoids b m ∧ ∀ cutoff : ℕ, ∃ t : ℕ,
      cutoff<278460*(b+m*t)+1 ∧ (278460*(b+m*t)+1).Prime) ↔
    ∃ n ∈ periods, n ∣ m := by
  constructor
  · rintro ⟨b,avoid,_⟩
    exact necessary hm avoid
  · rintro ⟨n,hn,div⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    obtain ⟨d,hd⟩ := div
    have pos : 0<d := by
      by_contra! iz
      have zero : d=0 := by omega
      simp [zero] at hd
      omega
    rw [hd]
    exact all_seven_prime_refinements v hv d pos

theorem integer_periods_iff (m : ℕ) (hm : 0<m) :
    (∃ a, avoids a m) ↔ ∃ n∈periods, n∣m := by
  constructor
  · rintro ⟨a,ha⟩
    exact necessary hm ha
  · intro h
    obtain ⟨a,ha,_⟩ := (prime_periods_iff m hm).mpr h
    exact ⟨a,ha⟩

end SierpinskiPeriodClassification
