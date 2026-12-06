import Case8Part000
import Case8Part001
import Case8Part002
import Case8Part003
import Case8Part004
import Case8Part005

namespace Fleet687.Component.Case8
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem bounded7 : Bounded primes 8 1479 domain7 := by
  apply bounded_cut (cut := 10382)
  · have checked : domain7.all (fun n => decide (n ≤ 10382 ∨ 10382+8 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded8
  · exact bounded9

private theorem bounded6 : Bounded primes 8 1479 domain6 := by
  apply bounded_cut (cut := 12227)
  · have checked : domain6.all (fun n => decide (n ≤ 12227 ∨ 12227+8 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded7
  · exact bounded10

private theorem bounded2 : Bounded primes 8 1479 domain2 := by
  apply bounded_cut (cut := 2944)
  · have checked : domain2.all (fun n => decide (n ≤ 2944 ∨ 2944+8 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded3
  · exact bounded4

private theorem bounded1 : Bounded primes 8 1479 domain1 := by
  apply bounded_cut (cut := 4624)
  · have checked : domain1.all (fun n => decide (n ≤ 4624 ∨ 4624+8 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded2
  · exact bounded5

private theorem bounded0 : Bounded primes 8 1479 domain0 := by
  apply bounded_cut (cut := 8599)
  · have checked : domain0.all (fun n => decide (n ≤ 8599 ∨ 8599+8 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1
  · exact bounded6

theorem upper_in_normalized_period : Bounded primes 8 1479 support :=
  bounded0

private def tail : List Nat := [3,6,9,11,14,20,24,26,33,35,39,45,48,53,54,56,60,63,65,66,68,74,80,81,86,93,98,101,104,110,114,116,119,125,131,138,143,144,149,153,156,158,165,170,173,180,185,186,188,195,201,203,209,210,215,219,224,231,236,243,248,254,255,261,264,266,270,273,279,285,290,294,296,303,308,311,314,318,321,324,329,333,336,338,339,341,345,350,353,360,363,371,375,383,384,390,396,398,401,404,405,410,416,419,420,423,431,438,440,441,443,444,450,455,459,464,471,476,483,488,495,500,503,510,516,518,521,528,534,536,539,543,545,549,555,560,566,569,570,576,578,584,588,591,594,600,605,606,608,609,611,614,615,618,621,626,630,635,636,641,648,653,654,660,663,669,671,674,675,683,686,690,693,695,698,699,704,705,713,716,719,723,725,731,738,741,749,756,758,765,768,770,774,776,783,789,794,795,800,801,804,809,815,819,825,830,831,836,839,845,846,851,858,860,861,866,873,875,878,879,881,885,893,894,896,899,906,908,914,921,923,930,933,935,936,938,944,948,950,951,959,965,968,971,978,983,984,989,996,999,1001,1004,1011,1013,1020,1025,1026,1029,1034,1035,1043,1046,1053,1055,1059,1061,1068,1070,1073,1080,1083,1088,1091,1094,1098,1101,1106,1113,1119,1124,1131,1134,1139,1146,1154,1158,1164,1166,1169,1176,1178,1179,1181,1185,1193,1196,1199,1200,1208,1215,1218,1220,1223,1224,1229,1230,1238,1244,1251,1259,1260,1265,1269,1271,1278,1281,1284,1290,1293,1295,1301,1308,1311,1319,1320,1326,1334,1340,1341,1343,1346,1350,1356,1358,1365,1368,1374,1379,1385,1388,1395,1400,1403,1406,1413,1416,1419,1421,1425,1428,1430,1431,1434,1439,1440,1445,1446,1454,1455,1460,1463,1469,1473,1479]
private def omitted : List Nat := [0,0,0,1,0,2,0,1,0,1,0,7,0,5,0,1,0,4,0,12,0,1,0,21,0,2,0,1,0,1,0,27,0,1,0,1,0,4,0,1,0,23,0,42,0,1,0,23,0,1,0,1,0,2,0,2,0,1,0,2,0,47,0,1,0,2,0,44,0,1,0,4,0,15,0,1,0,1,0,50,0,1,0,32,0,2,0,1,0,79,0,1,0,1,0,2,0,94,0,1,0,4,0,78,0,1,0,85,0,75,0,1,0,37,0,2,0,1,0,1,0,7,0,1,0,2,0,105,0,1,0,37,0,1,0,1,0,41,0,15,0,1,0,5,0,1,0,1,0,83,0,25,0,1,0,2,0,115,0,1,0,1,0,62,0,1,0,8,0,5,0,1,0,105,0,1,0,1,0,10,0,10,0,1,0,2,0,4,0,1,0,7,0,1,0,1,0,5,0,15,0,1,0,1,0,2,0,1,0,4,0,10,0,1,0,2,0,1,0,1,0,4,0,10,0,1,0,7,0,4,0,1,0,7,0,2,0,1,0,7,0,5,0,1,0,1,0,2,0,1,0,2,0,5,0,1,0,17,0,1,0,1,0,32,0,2,0,1,0,19,0,5,0,1,0,2,0,4,0,1,0,5,0,5,0,1,0,1,0,4,0,1,0,12,0,2,0,1,0,1,0,1,0,1,0,2,0,5,0,1,0,1,0,2,0,1,0,5,0,1,0,1,0,4,0,2,0,1,0,1,0,4,0,1,0,2,0,5,0,1,0,5,0,1,0,1,0,8,0,2,0,1,0,5,0,2,0,1,0,2,0,4,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,12,0,1,0,1,0,4,0,2,0,1,0,2,0,12,0,1,0,1,0,4,0,1,0,4,0,4,0,1,0,1,0,2,0,1,0,5,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,8,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,4,0,2,0,1,0,7,0,1,0,1,0,1,0,2,0,1,0,5,0,1,0,1,0,2,0,5,0,1,0,5,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,4,0,1,0,1,0,2,0,2,0,1,0,2,0,1,0,1,0,2,0,2,0,1,0,5,0,2,0,1,0,1,0,5,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,1,0,8,0,4,0,1,0,2,0,1,0,1,0,4,0,1,0,1,0,2,0,5,0,1,0,5,0,7,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,4,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,4,0,2,0,1,0,5,0,1,0,1,0,1,0,1,0,1,0,2,0,5,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,1,0,4,0,1,0,2,0,4,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,5,0,1,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,2,0,4,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,4,0,1,0,1,0,4,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,4,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,4,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,5,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,1,0,2,0,4,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,4,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,2,0,5,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,2,0,2,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,5,0,1,0,1,0,2,0,1,0,2,0,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,0,4,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,1,0,1,0,4,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0]

theorem attainable : ∃ xs : List Nat, Walk 8 0 xs ∧ 1479 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 1479) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 8 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 1479 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  obtain ⟨r11, missing11⟩ := adm 11 (by decide +kernel)
  obtain ⟨r13, missing13⟩ := adm 13 (by decide +kernel)
  let translation : Nat := 14177 + 5005*(3-r3.val) + 6006*(5-r5.val) + 10725*(7-r7.val) + 1365*(11-r11.val) + 6930*(13-r13.val)
  have shift3 : (838+translation)%3 = (3-r3.val)%3 := by
    have eq : 838+translation = (3-r3.val)+3*(5005 + 1668*(3-r3.val) + 2002*(5-r5.val) + 3575*(7-r7.val) + 455*(11-r11.val) + 2310*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (838+translation)%5 = (5-r5.val)%5 := by
    have eq : 838+translation = (5-r5.val)+5*(3003 + 1001*(3-r3.val) + 1201*(5-r5.val) + 2145*(7-r7.val) + 273*(11-r11.val) + 1386*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (838+translation)%7 = (7-r7.val)%7 := by
    have eq : 838+translation = (7-r7.val)+7*(2145 + 715*(3-r3.val) + 858*(5-r5.val) + 1532*(7-r7.val) + 195*(11-r11.val) + 990*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift11 : (838+translation)%11 = (11-r11.val)%11 := by
    have eq : 838+translation = (11-r11.val)+11*(1365 + 455*(3-r3.val) + 546*(5-r5.val) + 975*(7-r7.val) + 124*(11-r11.val) + 630*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift13 : (838+translation)%13 = (13-r13.val)%13 := by
    have eq : 838+translation = (13-r13.val)+13*(1155 + 385*(3-r3.val) + 462*(5-r5.val) + 825*(7-r7.val) + 105*(11-r11.val) + 533*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 838) (period := 15015)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift11 r11.isLt (missing11 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift13 r13.isLt (missing13 n hn))
  · have checkBarrier : support.all (fun n => decide (n+8 < 838+15015)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case8
