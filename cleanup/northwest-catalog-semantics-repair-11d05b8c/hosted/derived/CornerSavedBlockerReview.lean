import CornerBlockerReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Std.Sat
open Packing35.PatternNormalizationReview
open Packing35.CornerBlockerReview

namespace Packing35.CornerSavedBlockerReview

/-- The standalone corner input uses row-major hole IDs. -/
def holeCode (p : Cell) : ℕ := 1153 + 17 * p.1 + p.2

def doublePattern (i : Fin 4) : Tile := twoHolePatterns[i.val]!

inductive BlockerKind
  | triple (i : PatternIndex)
  | double (i : Fin 4)
  deriving DecidableEq, Inhabited

/-- A computational literal set: no choice-dependent enumeration is used. -/
def literalSet : BlockerKind → Finset (ℕ × Bool)
  | .triple i => (pattern i).image (fun p => (holeCode p, false))
  | .double i =>
      (doublePattern i).image (fun p => (holeCode p, false)) ∪
      (region \ doublePattern i).image (fun p => (holeCode p, true))

theorem doublePattern_card : ∀ i : Fin 4, (doublePattern i).card = 2 := by
  decide +kernel

/-- Any literal ordering with this exact set has a true physical witness. -/
theorem row_physical (a : ℕ → Bool) (H : Tile) (inside : H ⊆ region)
    (three : H.card = 3) (missing : ∀ i : PatternIndex, H ≠ pattern i)
    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H))
    (kind : BlockerKind) (c : CNF.Clause ℕ) (row : c.toFinset = literalSet kind) :
    c.eval a = true := by
  classical
  cases kind with
  | triple i =>
    change c.toFinset = (pattern i).image (fun p => (holeCode p, false)) at row
    have size := pattern_card i
    have absent : ¬ pattern i ⊆ H := by
      intro sub
      exact (Ne.symm (missing i)) (Finset.eq_of_subset_of_card_le sub (by omega))
    simp only [Finset.subset_iff, not_forall] at absent
    obtain ⟨p, hp, hn⟩ := absent
    have literal : (holeCode p, false) ∈ c.toFinset := by
      rw [row]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨(holeCode p, false), ?_, ?_⟩
    · simpa only [List.mem_toFinset] using literal
    · simp [holes p (pattern_inside i hp), hn]
  | double i =>
    change c.toFinset =
      (doublePattern i).image (fun p => (holeCode p, false)) ∪
      (region \ doublePattern i).image (fun p => (holeCode p, true)) at row
    have two := doublePattern_card i
    have absent : ¬ H ⊆ doublePattern i := by
      intro sub
      have bound := Finset.card_le_card sub
      omega
    simp only [Finset.subset_iff, not_forall] at absent
    obtain ⟨p, hp, hn⟩ := absent
    have literal : (holeCode p, true) ∈ c.toFinset := by
      rw [row]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨inside hp, hn⟩, rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨(holeCode p, true), ?_, ?_⟩
    · simpa only [List.mem_toFinset] using literal
    · simp [holes p (inside hp), hp]

/-- Original CNF rows 55858..56519, preserving every literal and its sign. -/
def savedRows : Array (CNF.Clause ℕ) := #[
  [(1156, false), (1161, false), (1166, false)],
  [(1204, false), (1289, false), (1374, false)],
  [(1156, false), (1161, false), (1164, false)],
  [(1204, false), (1289, false), (1340, false)],
  [(1156, false), (1161, false), (1211, false)],
  [(1204, false), (1275, false), (1289, false)],
  [(1156, false), (1158, false), (1160, false)],
  [(1204, false), (1238, false), (1272, false)],
  [(1156, false), (1158, false), (1192, false)],
  [(1204, false), (1238, false), (1240, false)],
  [(1156, false), (1159, false), (1166, false)],
  [(1204, false), (1255, false), (1374, false)],
  [(1156, false), (1159, false), (1164, false)],
  [(1204, false), (1255, false), (1340, false)],
  [(1156, false), (1159, false), (1274, false)],
  [(1194, false), (1204, false), (1255, false)],
  [(1156, false), (1175, false), (1274, false)],
  [(1194, false), (1204, false), (1239, false)],
  [(1156, false), (1195, false), (1209, false)],
  [(1204, false), (1241, false), (1291, false)],
  [(1156, false), (1174, false), (1222, false)],
  [(1174, false), (1204, false), (1222, false)],
  [(1156, false), (1190, false), (1204, false)],
  [(1156, false), (1204, false), (1206, false)],
  [(1156, false), (1190, false), (1222, false)],
  [(1174, false), (1204, false), (1206, false)],
  [(1156, false), (1206, false), (1153, true), (1154, true), (1155, true), (1157, true), (1158, true), (1159, true), (1160, true), (1161, true), (1162, true), (1163, true), (1164, true), (1165, true), (1166, true), (1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true), (1189, true), (1190, true), (1191, true), (1192, true), (1193, true), (1194, true), (1195, true), (1196, true), (1197, true), (1198, true), (1199, true), (1200, true), (1201, true), (1202, true), (1203, true), (1204, true), (1205, true), (1207, true), (1208, true), (1209, true), (1210, true), (1211, true), (1212, true), (1213, true), (1214, true), (1215, true), (1216, true), (1217, true), (1218, true), (1219, true), (1220, true), (1221, true), (1222, true), (1223, true), (1224, true), (1225, true), (1226, true), (1227, true), (1228, true), (1229, true), (1230, true), (1231, true), (1232, true), (1233, true), (1234, true), (1235, true), (1236, true), (1237, true), (1238, true), (1239, true), (1240, true), (1241, true), (1242, true), (1243, true), (1244, true), (1245, true), (1246, true), (1247, true), (1248, true), (1249, true), (1250, true), (1251, true), (1252, true), (1253, true), (1254, true), (1255, true), (1256, true), (1257, true), (1258, true), (1259, true), (1260, true), (1261, true), (1262, true), (1263, true), (1264, true), (1265, true), (1266, true), (1267, true), (1268, true), (1269, true), (1270, true), (1271, true), (1272, true), (1273, true), (1274, true), (1275, true), (1276, true), (1277, true), (1278, true), (1279, true), (1280, true), (1281, true), (1282, true), (1283, true), (1284, true), (1285, true), (1286, true), (1287, true), (1288, true), (1289, true), (1290, true), (1291, true), (1292, true), (1293, true), (1294, true), (1295, true), (1296, true), (1297, true), (1298, true), (1299, true), (1300, true), (1301, true), (1302, true), (1303, true), (1304, true), (1305, true), (1306, true), (1307, true), (1308, true), (1309, true), (1310, true), (1311, true), (1312, true), (1313, true), (1314, true), (1315, true), (1316, true), (1317, true), (1318, true), (1319, true), (1320, true), (1321, true), (1322, true), (1323, true), (1324, true), (1325, true), (1326, true), (1327, true), (1328, true), (1329, true), (1330, true), (1331, true), (1332, true), (1333, true), (1334, true), (1335, true), (1336, true), (1337, true), (1338, true), (1339, true), (1340, true), (1341, true), (1342, true), (1343, true), (1344, true), (1345, true), (1346, true), (1347, true), (1348, true), (1349, true), (1350, true), (1351, true), (1352, true), (1353, true), (1354, true), (1355, true), (1356, true), (1357, true), (1358, true), (1359, true), (1360, true), (1361, true), (1362, true), (1363, true), (1364, true), (1365, true), (1366, true), (1367, true), (1368, true), (1369, true), (1370, true), (1371, true), (1372, true), (1373, true), (1374, true), (1375, true), (1376, true), (1377, true), (1378, true), (1379, true), (1380, true), (1381, true), (1382, true), (1383, true), (1384, true), (1385, true), (1386, true), (1387, true), (1388, true), (1389, true), (1390, true), (1391, true), (1392, true), (1393, true), (1394, true), (1395, true), (1396, true), (1397, true), (1398, true), (1399, true), (1400, true), (1401, true), (1402, true), (1403, true), (1404, true), (1405, true), (1406, true), (1407, true), (1408, true), (1409, true), (1410, true), (1411, true), (1412, true), (1413, true), (1414, true), (1415, true), (1416, true), (1417, true), (1418, true), (1419, true), (1420, true), (1421, true), (1422, true), (1423, true), (1424, true), (1425, true), (1426, true), (1427, true), (1428, true), (1429, true), (1430, true), (1431, true), (1432, true), (1433, true), (1434, true), (1435, true), (1436, true), (1437, true), (1438, true), (1439, true), (1440, true), (1441, true)],
  [(1190, false), (1204, false), (1153, true), (1154, true), (1155, true), (1156, true), (1157, true), (1158, true), (1159, true), (1160, true), (1161, true), (1162, true), (1163, true), (1164, true), (1165, true), (1166, true), (1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true), (1189, true), (1191, true), (1192, true), (1193, true), (1194, true), (1195, true), (1196, true), (1197, true), (1198, true), (1199, true), (1200, true), (1201, true), (1202, true), (1203, true), (1205, true), (1206, true), (1207, true), (1208, true), (1209, true), (1210, true), (1211, true), (1212, true), (1213, true), (1214, true), (1215, true), (1216, true), (1217, true), (1218, true), (1219, true), (1220, true), (1221, true), (1222, true), (1223, true), (1224, true), (1225, true), (1226, true), (1227, true), (1228, true), (1229, true), (1230, true), (1231, true), (1232, true), (1233, true), (1234, true), (1235, true), (1236, true), (1237, true), (1238, true), (1239, true), (1240, true), (1241, true), (1242, true), (1243, true), (1244, true), (1245, true), (1246, true), (1247, true), (1248, true), (1249, true), (1250, true), (1251, true), (1252, true), (1253, true), (1254, true), (1255, true), (1256, true), (1257, true), (1258, true), (1259, true), (1260, true), (1261, true), (1262, true), (1263, true), (1264, true), (1265, true), (1266, true), (1267, true), (1268, true), (1269, true), (1270, true), (1271, true), (1272, true), (1273, true), (1274, true), (1275, true), (1276, true), (1277, true), (1278, true), (1279, true), (1280, true), (1281, true), (1282, true), (1283, true), (1284, true), (1285, true), (1286, true), (1287, true), (1288, true), (1289, true), (1290, true), (1291, true), (1292, true), (1293, true), (1294, true), (1295, true), (1296, true), (1297, true), (1298, true), (1299, true), (1300, true), (1301, true), (1302, true), (1303, true), (1304, true), (1305, true), (1306, true), (1307, true), (1308, true), (1309, true), (1310, true), (1311, true), (1312, true), (1313, true), (1314, true), (1315, true), (1316, true), (1317, true), (1318, true), (1319, true), (1320, true), (1321, true), (1322, true), (1323, true), (1324, true), (1325, true), (1326, true), (1327, true), (1328, true), (1329, true), (1330, true), (1331, true), (1332, true), (1333, true), (1334, true), (1335, true), (1336, true), (1337, true), (1338, true), (1339, true), (1340, true), (1341, true), (1342, true), (1343, true), (1344, true), (1345, true), (1346, true), (1347, true), (1348, true), (1349, true), (1350, true), (1351, true), (1352, true), (1353, true), (1354, true), (1355, true), (1356, true), (1357, true), (1358, true), (1359, true), (1360, true), (1361, true), (1362, true), (1363, true), (1364, true), (1365, true), (1366, true), (1367, true), (1368, true), (1369, true), (1370, true), (1371, true), (1372, true), (1373, true), (1374, true), (1375, true), (1376, true), (1377, true), (1378, true), (1379, true), (1380, true), (1381, true), (1382, true), (1383, true), (1384, true), (1385, true), (1386, true), (1387, true), (1388, true), (1389, true), (1390, true), (1391, true), (1392, true), (1393, true), (1394, true), (1395, true), (1396, true), (1397, true), (1398, true), (1399, true), (1400, true), (1401, true), (1402, true), (1403, true), (1404, true), (1405, true), (1406, true), (1407, true), (1408, true), (1409, true), (1410, true), (1411, true), (1412, true), (1413, true), (1414, true), (1415, true), (1416, true), (1417, true), (1418, true), (1419, true), (1420, true), (1421, true), (1422, true), (1423, true), (1424, true), (1425, true), (1426, true), (1427, true), (1428, true), (1429, true), (1430, true), (1431, true), (1432, true), (1433, true), (1434, true), (1435, true), (1436, true), (1437, true), (1438, true), (1439, true), (1440, true), (1441, true)],
  [(1156, false), (1185, false), (1206, false)],
  [(1190, false), (1204, false), (1409, false)],
  [(1156, false), (1186, false), (1206, false)],
  [(1190, false), (1204, false), (1426, false)],
  [(1156, false), (1202, false), (1206, false)],
  [(1190, false), (1204, false), (1410, false)],
  [(1156, false), (1203, false), (1206, false)],
  [(1190, false), (1204, false), (1427, false)],
  [(1156, false), (1206, false), (1220, false)],
  [(1190, false), (1204, false), (1428, false)],
  [(1156, false), (1206, false), (1236, false)],
  [(1190, false), (1204, false), (1412, false)],
  [(1156, false), (1206, false), (1253, false)],
  [(1190, false), (1204, false), (1413, false)],
  [(1156, false), (1206, false), (1254, false)],
  [(1190, false), (1204, false), (1430, false)],
  [(1156, false), (1206, false), (1270, false)],
  [(1190, false), (1204, false), (1414, false)],
  [(1156, false), (1206, false), (1287, false)],
  [(1190, false), (1204, false), (1415, false)],
  [(1156, false), (1206, false), (1288, false)],
  [(1190, false), (1204, false), (1432, false)],
  [(1156, false), (1206, false), (1305, false)],
  [(1190, false), (1204, false), (1433, false)],
  [(1156, false), (1206, false), (1322, false)],
  [(1190, false), (1204, false), (1434, false)],
  [(1156, false), (1206, false), (1338, false)],
  [(1190, false), (1204, false), (1418, false)],
  [(1156, false), (1206, false), (1339, false)],
  [(1190, false), (1204, false), (1435, false)],
  [(1156, false), (1206, false), (1355, false)],
  [(1190, false), (1204, false), (1419, false)],
  [(1156, false), (1206, false), (1356, false)],
  [(1190, false), (1204, false), (1436, false)],
  [(1156, false), (1206, false), (1372, false)],
  [(1190, false), (1204, false), (1420, false)],
  [(1156, false), (1206, false), (1373, false)],
  [(1190, false), (1204, false), (1437, false)],
  [(1156, false), (1206, false), (1389, false)],
  [(1190, false), (1204, false), (1421, false)],
  [(1156, false), (1206, false), (1390, false)],
  [(1190, false), (1204, false), (1438, false)],
  [(1156, false), (1206, false), (1406, false)],
  [(1190, false), (1204, false), (1422, false)],
  [(1156, false), (1206, false), (1407, false)],
  [(1190, false), (1204, false), (1439, false)],
  [(1156, false), (1206, false), (1408, false)],
  [(1168, false), (1190, false), (1204, false)],
  [(1156, false), (1206, false), (1410, false)],
  [(1190, false), (1202, false), (1204, false)],
  [(1156, false), (1206, false), (1413, false)],
  [(1190, false), (1204, false), (1253, false)],
  [(1156, false), (1206, false), (1414, false)],
  [(1190, false), (1204, false), (1270, false)],
  [(1156, false), (1206, false), (1416, false)],
  [(1190, false), (1204, false), (1304, false)],
  [(1156, false), (1206, false), (1417, false)],
  [(1190, false), (1204, false), (1321, false)],
  [(1156, false), (1206, false), (1418, false)],
  [(1190, false), (1204, false), (1338, false)],
  [(1156, false), (1206, false), (1419, false)],
  [(1190, false), (1204, false), (1355, false)],
  [(1156, false), (1206, false), (1420, false)],
  [(1190, false), (1204, false), (1372, false)],
  [(1156, false), (1206, false), (1421, false)],
  [(1190, false), (1204, false), (1389, false)],
  [(1156, false), (1206, false), (1422, false)],
  [(1190, false), (1204, false), (1406, false)],
  [(1156, false), (1206, false), (1423, false)],
  [(1190, false), (1204, false), (1423, false)],
  [(1156, false), (1206, false), (1424, false)],
  [(1190, false), (1204, false), (1440, false)],
  [(1156, false), (1206, false), (1426, false)],
  [(1186, false), (1190, false), (1204, false)],
  [(1156, false), (1206, false), (1430, false)],
  [(1190, false), (1204, false), (1254, false)],
  [(1156, false), (1206, false), (1431, false)],
  [(1190, false), (1204, false), (1271, false)],
  [(1156, false), (1206, false), (1432, false)],
  [(1190, false), (1204, false), (1288, false)],
  [(1156, false), (1206, false), (1434, false)],
  [(1190, false), (1204, false), (1322, false)],
  [(1156, false), (1206, false), (1435, false)],
  [(1190, false), (1204, false), (1339, false)],
  [(1156, false), (1206, false), (1436, false)],
  [(1190, false), (1204, false), (1356, false)],
  [(1156, false), (1206, false), (1437, false)],
  [(1190, false), (1204, false), (1373, false)],
  [(1156, false), (1206, false), (1438, false)],
  [(1190, false), (1204, false), (1390, false)],
  [(1156, false), (1206, false), (1439, false)],
  [(1190, false), (1204, false), (1407, false)],
  [(1156, false), (1206, false), (1440, false)],
  [(1190, false), (1204, false), (1424, false)],
  [(1156, false), (1206, false), (1441, false)],
  [(1190, false), (1204, false), (1441, false)],
  [(1156, false), (1206, false), (1235, false)],
  [(1190, false), (1204, false), (1395, false)],
  [(1156, false), (1206, false), (1252, false)],
  [(1190, false), (1204, false), (1396, false)],
  [(1156, false), (1206, false), (1268, false)],
  [(1190, false), (1204, false), (1380, false)],
  [(1156, false), (1206, false), (1285, false)],
  [(1190, false), (1204, false), (1381, false)],
  [(1156, false), (1206, false), (1286, false)],
  [(1190, false), (1204, false), (1398, false)],
  [(1156, false), (1206, false), (1302, false)],
  [(1190, false), (1204, false), (1382, false)],
  [(1156, false), (1206, false), (1336, false)],
  [(1190, false), (1204, false), (1384, false)],
  [(1156, false), (1206, false), (1337, false)],
  [(1190, false), (1204, false), (1401, false)],
  [(1156, false), (1206, false), (1353, false)],
  [(1190, false), (1204, false), (1385, false)],
  [(1156, false), (1206, false), (1354, false)],
  [(1190, false), (1204, false), (1402, false)],
  [(1156, false), (1206, false), (1371, false)],
  [(1190, false), (1204, false), (1403, false)],
  [(1156, false), (1206, false), (1384, false)],
  [(1190, false), (1204, false), (1336, false)],
  [(1156, false), (1206, false), (1385, false)],
  [(1190, false), (1204, false), (1353, false)],
  [(1156, false), (1206, false), (1386, false)],
  [(1190, false), (1204, false), (1370, false)],
  [(1156, false), (1206, false), (1387, false)],
  [(1190, false), (1204, false), (1387, false)],
  [(1156, false), (1206, false), (1388, false)],
  [(1190, false), (1204, false), (1404, false)],
  [(1156, false), (1206, false), (1393, false)],
  [(1190, false), (1201, false), (1204, false)],
  [(1156, false), (1206, false), (1399, false)],
  [(1190, false), (1204, false), (1303, false)],
  [(1156, false), (1206, false), (1400, false)],
  [(1190, false), (1204, false), (1320, false)],
  [(1156, false), (1206, false), (1401, false)],
  [(1190, false), (1204, false), (1337, false)],
  [(1156, false), (1206, false), (1402, false)],
  [(1190, false), (1204, false), (1354, false)],
  [(1156, false), (1206, false), (1403, false)],
  [(1190, false), (1204, false), (1371, false)],
  [(1156, false), (1206, false), (1404, false)],
  [(1190, false), (1204, false), (1388, false)],
  [(1156, false), (1206, false), (1405, false)],
  [(1190, false), (1204, false), (1405, false)],
  [(1156, false), (1164, false), (1206, false)],
  [(1190, false), (1204, false), (1340, false)],
  [(1156, false), (1182, false), (1206, false)],
  [(1190, false), (1204, false), (1358, false)],
  [(1156, false), (1206, false), (1250, false)],
  [(1190, false), (1204, false), (1362, false)],
  [(1156, false), (1206, false), (1267, false)],
  [(1190, false), (1204, false), (1363, false)],
  [(1156, false), (1206, false), (1284, false)],
  [(1190, false), (1204, false), (1364, false)],
  [(1156, false), (1206, false), (1318, false)],
  [(1190, false), (1204, false), (1366, false)],
  [(1156, false), (1206, false), (1335, false)],
  [(1190, false), (1204, false), (1367, false)],
  [(1156, false), (1206, false), (1347, false)],
  [(1190, false), (1204, false), (1283, false)],
  [(1156, false), (1206, false), (1350, false)],
  [(1190, false), (1204, false), (1334, false)],
  [(1156, false), (1206, false), (1351, false)],
  [(1190, false), (1204, false), (1351, false)],
  [(1156, false), (1206, false), (1362, false)],
  [(1190, false), (1204, false), (1250, false)],
  [(1156, false), (1206, false), (1363, false)],
  [(1190, false), (1204, false), (1267, false)],
  [(1156, false), (1206, false), (1364, false)],
  [(1190, false), (1204, false), (1284, false)],
  [(1156, false), (1206, false), (1367, false)],
  [(1190, false), (1204, false), (1335, false)],
  [(1156, false), (1206, false), (1368, false)],
  [(1190, false), (1204, false), (1352, false)],
  [(1156, false), (1206, false), (1369, false)],
  [(1190, false), (1204, false), (1369, false)],
  [(1156, false), (1197, false), (1206, false)],
  [(1190, false), (1204, false), (1325, false)],
  [(1156, false), (1206, false), (1281, false)],
  [(1190, false), (1204, false), (1313, false)],
  [(1156, false), (1206, false), (1299, false)],
  [(1190, false), (1204, false), (1331, false)],
  [(1156, false), (1206, false), (1330, false)],
  [(1190, false), (1204, false), (1282, false)],
  [(1156, false), (1206, false), (1245, false)],
  [(1190, false), (1204, false), (1277, false)],
  [(1156, false), (1206, false), (1246, false)],
  [(1190, false), (1204, false), (1294, false)],
  [(1156, false), (1206, false), (1262, false)],
  [(1190, false), (1204, false), (1278, false)],
  [(1156, false), (1206, false), (1272, false)],
  [(1160, false), (1190, false), (1204, false)],
  [(1156, false), (1206, false), (1274, false)],
  [(1190, false), (1194, false), (1204, false)],
  [(1156, false), (1176, false), (1206, false)],
  [(1190, false), (1204, false), (1256, false)],
  [(1174, false), (1206, false), (1207, false)],
  [(1190, false), (1207, false), (1222, false)],
  [(1153, false), (1154, false), (1155, false)],
  [(1153, false), (1170, false), (1187, false)],
  [(1153, false), (1154, false), (1187, false)],
  [(1153, false), (1155, false), (1170, false)],
  [(1153, false), (1155, false), (1154, true), (1156, true), (1157, true), (1158, true), (1159, true), (1160, true), (1161, true), (1162, true), (1163, true), (1164, true), (1165, true), (1166, true), (1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true), (1189, true), (1190, true), (1191, true), (1192, true), (1193, true), (1194, true), (1195, true), (1196, true), (1197, true), (1198, true), (1199, true), (1200, true), (1201, true), (1202, true), (1203, true), (1204, true), (1205, true), (1206, true), (1207, true), (1208, true), (1209, true), (1210, true), (1211, true), (1212, true), (1213, true), (1214, true), (1215, true), (1216, true), (1217, true), (1218, true), (1219, true), (1220, true), (1221, true), (1222, true), (1223, true), (1224, true), (1225, true), (1226, true), (1227, true), (1228, true), (1229, true), (1230, true), (1231, true), (1232, true), (1233, true), (1234, true), (1235, true), (1236, true), (1237, true), (1238, true), (1239, true), (1240, true), (1241, true), (1242, true), (1243, true), (1244, true), (1245, true), (1246, true), (1247, true), (1248, true), (1249, true), (1250, true), (1251, true), (1252, true), (1253, true), (1254, true), (1255, true), (1256, true), (1257, true), (1258, true), (1259, true), (1260, true), (1261, true), (1262, true), (1263, true), (1264, true), (1265, true), (1266, true), (1267, true), (1268, true), (1269, true), (1270, true), (1271, true), (1272, true), (1273, true), (1274, true), (1275, true), (1276, true), (1277, true), (1278, true), (1279, true), (1280, true), (1281, true), (1282, true), (1283, true), (1284, true), (1285, true), (1286, true), (1287, true), (1288, true), (1289, true), (1290, true), (1291, true), (1292, true), (1293, true), (1294, true), (1295, true), (1296, true), (1297, true), (1298, true), (1299, true), (1300, true), (1301, true), (1302, true), (1303, true), (1304, true), (1305, true), (1306, true), (1307, true), (1308, true), (1309, true), (1310, true), (1311, true), (1312, true), (1313, true), (1314, true), (1315, true), (1316, true), (1317, true), (1318, true), (1319, true), (1320, true), (1321, true), (1322, true), (1323, true), (1324, true), (1325, true), (1326, true), (1327, true), (1328, true), (1329, true), (1330, true), (1331, true), (1332, true), (1333, true), (1334, true), (1335, true), (1336, true), (1337, true), (1338, true), (1339, true), (1340, true), (1341, true), (1342, true), (1343, true), (1344, true), (1345, true), (1346, true), (1347, true), (1348, true), (1349, true), (1350, true), (1351, true), (1352, true), (1353, true), (1354, true), (1355, true), (1356, true), (1357, true), (1358, true), (1359, true), (1360, true), (1361, true), (1362, true), (1363, true), (1364, true), (1365, true), (1366, true), (1367, true), (1368, true), (1369, true), (1370, true), (1371, true), (1372, true), (1373, true), (1374, true), (1375, true), (1376, true), (1377, true), (1378, true), (1379, true), (1380, true), (1381, true), (1382, true), (1383, true), (1384, true), (1385, true), (1386, true), (1387, true), (1388, true), (1389, true), (1390, true), (1391, true), (1392, true), (1393, true), (1394, true), (1395, true), (1396, true), (1397, true), (1398, true), (1399, true), (1400, true), (1401, true), (1402, true), (1403, true), (1404, true), (1405, true), (1406, true), (1407, true), (1408, true), (1409, true), (1410, true), (1411, true), (1412, true), (1413, true), (1414, true), (1415, true), (1416, true), (1417, true), (1418, true), (1419, true), (1420, true), (1421, true), (1422, true), (1423, true), (1424, true), (1425, true), (1426, true), (1427, true), (1428, true), (1429, true), (1430, true), (1431, true), (1432, true), (1433, true), (1434, true), (1435, true), (1436, true), (1437, true), (1438, true), (1439, true), (1440, true), (1441, true)],
  [(1153, false), (1187, false), (1154, true), (1155, true), (1156, true), (1157, true), (1158, true), (1159, true), (1160, true), (1161, true), (1162, true), (1163, true), (1164, true), (1165, true), (1166, true), (1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1188, true), (1189, true), (1190, true), (1191, true), (1192, true), (1193, true), (1194, true), (1195, true), (1196, true), (1197, true), (1198, true), (1199, true), (1200, true), (1201, true), (1202, true), (1203, true), (1204, true), (1205, true), (1206, true), (1207, true), (1208, true), (1209, true), (1210, true), (1211, true), (1212, true), (1213, true), (1214, true), (1215, true), (1216, true), (1217, true), (1218, true), (1219, true), (1220, true), (1221, true), (1222, true), (1223, true), (1224, true), (1225, true), (1226, true), (1227, true), (1228, true), (1229, true), (1230, true), (1231, true), (1232, true), (1233, true), (1234, true), (1235, true), (1236, true), (1237, true), (1238, true), (1239, true), (1240, true), (1241, true), (1242, true), (1243, true), (1244, true), (1245, true), (1246, true), (1247, true), (1248, true), (1249, true), (1250, true), (1251, true), (1252, true), (1253, true), (1254, true), (1255, true), (1256, true), (1257, true), (1258, true), (1259, true), (1260, true), (1261, true), (1262, true), (1263, true), (1264, true), (1265, true), (1266, true), (1267, true), (1268, true), (1269, true), (1270, true), (1271, true), (1272, true), (1273, true), (1274, true), (1275, true), (1276, true), (1277, true), (1278, true), (1279, true), (1280, true), (1281, true), (1282, true), (1283, true), (1284, true), (1285, true), (1286, true), (1287, true), (1288, true), (1289, true), (1290, true), (1291, true), (1292, true), (1293, true), (1294, true), (1295, true), (1296, true), (1297, true), (1298, true), (1299, true), (1300, true), (1301, true), (1302, true), (1303, true), (1304, true), (1305, true), (1306, true), (1307, true), (1308, true), (1309, true), (1310, true), (1311, true), (1312, true), (1313, true), (1314, true), (1315, true), (1316, true), (1317, true), (1318, true), (1319, true), (1320, true), (1321, true), (1322, true), (1323, true), (1324, true), (1325, true), (1326, true), (1327, true), (1328, true), (1329, true), (1330, true), (1331, true), (1332, true), (1333, true), (1334, true), (1335, true), (1336, true), (1337, true), (1338, true), (1339, true), (1340, true), (1341, true), (1342, true), (1343, true), (1344, true), (1345, true), (1346, true), (1347, true), (1348, true), (1349, true), (1350, true), (1351, true), (1352, true), (1353, true), (1354, true), (1355, true), (1356, true), (1357, true), (1358, true), (1359, true), (1360, true), (1361, true), (1362, true), (1363, true), (1364, true), (1365, true), (1366, true), (1367, true), (1368, true), (1369, true), (1370, true), (1371, true), (1372, true), (1373, true), (1374, true), (1375, true), (1376, true), (1377, true), (1378, true), (1379, true), (1380, true), (1381, true), (1382, true), (1383, true), (1384, true), (1385, true), (1386, true), (1387, true), (1388, true), (1389, true), (1390, true), (1391, true), (1392, true), (1393, true), (1394, true), (1395, true), (1396, true), (1397, true), (1398, true), (1399, true), (1400, true), (1401, true), (1402, true), (1403, true), (1404, true), (1405, true), (1406, true), (1407, true), (1408, true), (1409, true), (1410, true), (1411, true), (1412, true), (1413, true), (1414, true), (1415, true), (1416, true), (1417, true), (1418, true), (1419, true), (1420, true), (1421, true), (1422, true), (1423, true), (1424, true), (1425, true), (1426, true), (1427, true), (1428, true), (1429, true), (1430, true), (1431, true), (1432, true), (1433, true), (1434, true), (1435, true), (1436, true), (1437, true), (1438, true), (1439, true), (1440, true), (1441, true)],
  [(1153, false), (1155, false), (1168, false)],
  [(1153, false), (1187, false), (1408, false)],
  [(1153, false), (1155, false), (1169, false)],
  [(1153, false), (1187, false), (1425, false)],
  [(1153, false), (1155, false), (1186, false)],
  [(1153, false), (1187, false), (1426, false)],
  [(1153, false), (1155, false), (1202, false)],
  [(1153, false), (1187, false), (1410, false)],
  [(1153, false), (1155, false), (1203, false)],
  [(1153, false), (1187, false), (1427, false)],
  [(1153, false), (1155, false), (1253, false)],
  [(1153, false), (1187, false), (1413, false)],
  [(1153, false), (1155, false), (1254, false)],
  [(1153, false), (1187, false), (1430, false)],
  [(1153, false), (1155, false), (1270, false)],
  [(1153, false), (1187, false), (1414, false)],
  [(1153, false), (1155, false), (1271, false)],
  [(1153, false), (1187, false), (1431, false)],
  [(1153, false), (1155, false), (1287, false)],
  [(1153, false), (1187, false), (1415, false)],
  [(1153, false), (1155, false), (1288, false)],
  [(1153, false), (1187, false), (1432, false)],
  [(1153, false), (1155, false), (1304, false)],
  [(1153, false), (1187, false), (1416, false)],
  [(1153, false), (1155, false), (1305, false)],
  [(1153, false), (1187, false), (1433, false)],
  [(1153, false), (1155, false), (1321, false)],
  [(1153, false), (1187, false), (1417, false)],
  [(1153, false), (1155, false), (1322, false)],
  [(1153, false), (1187, false), (1434, false)],
  [(1153, false), (1155, false), (1338, false)],
  [(1153, false), (1187, false), (1418, false)],
  [(1153, false), (1155, false), (1339, false)],
  [(1153, false), (1187, false), (1435, false)],
  [(1153, false), (1155, false), (1355, false)],
  [(1153, false), (1187, false), (1419, false)],
  [(1153, false), (1155, false), (1356, false)],
  [(1153, false), (1187, false), (1436, false)],
  [(1153, false), (1155, false), (1372, false)],
  [(1153, false), (1187, false), (1420, false)],
  [(1153, false), (1155, false), (1373, false)],
  [(1153, false), (1187, false), (1437, false)],
  [(1153, false), (1155, false), (1389, false)],
  [(1153, false), (1187, false), (1421, false)],
  [(1153, false), (1155, false), (1390, false)],
  [(1153, false), (1187, false), (1438, false)],
  [(1153, false), (1155, false), (1406, false)],
  [(1153, false), (1187, false), (1422, false)],
  [(1153, false), (1155, false), (1407, false)],
  [(1153, false), (1187, false), (1439, false)],
  [(1153, false), (1155, false), (1411, false)],
  [(1153, false), (1187, false), (1219, false)],
  [(1153, false), (1155, false), (1413, false)],
  [(1153, false), (1187, false), (1253, false)],
  [(1153, false), (1155, false), (1414, false)],
  [(1153, false), (1187, false), (1270, false)],
  [(1153, false), (1155, false), (1415, false)],
  [(1153, false), (1187, false), (1287, false)],
  [(1153, false), (1155, false), (1416, false)],
  [(1153, false), (1187, false), (1304, false)],
  [(1153, false), (1155, false), (1417, false)],
  [(1153, false), (1187, false), (1321, false)],
  [(1153, false), (1155, false), (1418, false)],
  [(1153, false), (1187, false), (1338, false)],
  [(1153, false), (1155, false), (1419, false)],
  [(1153, false), (1187, false), (1355, false)],
  [(1153, false), (1155, false), (1420, false)],
  [(1153, false), (1187, false), (1372, false)],
  [(1153, false), (1155, false), (1421, false)],
  [(1153, false), (1187, false), (1389, false)],
  [(1153, false), (1155, false), (1422, false)],
  [(1153, false), (1187, false), (1406, false)],
  [(1153, false), (1155, false), (1423, false)],
  [(1153, false), (1187, false), (1423, false)],
  [(1153, false), (1155, false), (1424, false)],
  [(1153, false), (1187, false), (1440, false)],
  [(1153, false), (1155, false), (1429, false)],
  [(1153, false), (1187, false), (1237, false)],
  [(1153, false), (1155, false), (1430, false)],
  [(1153, false), (1187, false), (1254, false)],
  [(1153, false), (1155, false), (1431, false)],
  [(1153, false), (1187, false), (1271, false)],
  [(1153, false), (1155, false), (1432, false)],
  [(1153, false), (1187, false), (1288, false)],
  [(1153, false), (1155, false), (1433, false)],
  [(1153, false), (1187, false), (1305, false)],
  [(1153, false), (1155, false), (1434, false)],
  [(1153, false), (1187, false), (1322, false)],
  [(1153, false), (1155, false), (1435, false)],
  [(1153, false), (1187, false), (1339, false)],
  [(1153, false), (1155, false), (1436, false)],
  [(1153, false), (1187, false), (1356, false)],
  [(1153, false), (1155, false), (1437, false)],
  [(1153, false), (1187, false), (1373, false)],
  [(1153, false), (1155, false), (1438, false)],
  [(1153, false), (1187, false), (1390, false)],
  [(1153, false), (1155, false), (1439, false)],
  [(1153, false), (1187, false), (1407, false)],
  [(1153, false), (1155, false), (1440, false)],
  [(1153, false), (1187, false), (1424, false)],
  [(1153, false), (1155, false), (1441, false)],
  [(1153, false), (1187, false), (1441, false)],
  [(1153, false), (1155, false), (1166, false)],
  [(1153, false), (1187, false), (1374, false)],
  [(1153, false), (1155, false), (1183, false)],
  [(1153, false), (1187, false), (1375, false)],
  [(1153, false), (1155, false), (1184, false)],
  [(1153, false), (1187, false), (1392, false)],
  [(1153, false), (1155, false), (1200, false)],
  [(1153, false), (1187, false), (1376, false)],
  [(1153, false), (1155, false), (1201, false)],
  [(1153, false), (1187, false), (1393, false)],
  [(1153, false), (1155, false), (1251, false)],
  [(1153, false), (1187, false), (1379, false)],
  [(1153, false), (1155, false), (1268, false)],
  [(1153, false), (1187, false), (1380, false)],
  [(1153, false), (1155, false), (1269, false)],
  [(1153, false), (1187, false), (1397, false)],
  [(1153, false), (1155, false), (1285, false)],
  [(1153, false), (1187, false), (1381, false)],
  [(1153, false), (1155, false), (1286, false)],
  [(1153, false), (1187, false), (1398, false)],
  [(1153, false), (1155, false), (1302, false)],
  [(1153, false), (1187, false), (1382, false)],
  [(1153, false), (1155, false), (1303, false)],
  [(1153, false), (1187, false), (1399, false)],
  [(1153, false), (1155, false), (1319, false)],
  [(1153, false), (1187, false), (1383, false)],
  [(1153, false), (1155, false), (1320, false)],
  [(1153, false), (1187, false), (1400, false)],
  [(1153, false), (1155, false), (1336, false)],
  [(1153, false), (1187, false), (1384, false)],
  [(1153, false), (1155, false), (1337, false)],
  [(1153, false), (1187, false), (1401, false)],
  [(1153, false), (1155, false), (1353, false)],
  [(1153, false), (1187, false), (1385, false)],
  [(1153, false), (1155, false), (1354, false)],
  [(1153, false), (1187, false), (1402, false)],
  [(1153, false), (1155, false), (1370, false)],
  [(1153, false), (1187, false), (1386, false)],
  [(1153, false), (1155, false), (1371, false)],
  [(1153, false), (1187, false), (1403, false)],
  [(1153, false), (1155, false), (1374, false)],
  [(1153, false), (1166, false), (1187, false)],
  [(1153, false), (1155, false), (1379, false)],
  [(1153, false), (1187, false), (1251, false)],
  [(1153, false), (1155, false), (1380, false)],
  [(1153, false), (1187, false), (1268, false)],
  [(1153, false), (1155, false), (1381, false)],
  [(1153, false), (1187, false), (1285, false)],
  [(1153, false), (1155, false), (1383, false)],
  [(1153, false), (1187, false), (1319, false)],
  [(1153, false), (1155, false), (1384, false)],
  [(1153, false), (1187, false), (1336, false)],
  [(1153, false), (1155, false), (1385, false)],
  [(1153, false), (1187, false), (1353, false)],
  [(1153, false), (1155, false), (1386, false)],
  [(1153, false), (1187, false), (1370, false)],
  [(1153, false), (1155, false), (1387, false)],
  [(1153, false), (1187, false), (1387, false)],
  [(1153, false), (1155, false), (1388, false)],
  [(1153, false), (1187, false), (1404, false)],
  [(1153, false), (1155, false), (1391, false)],
  [(1153, false), (1167, false), (1187, false)],
  [(1153, false), (1155, false), (1392, false)],
  [(1153, false), (1184, false), (1187, false)],
  [(1153, false), (1155, false), (1393, false)],
  [(1153, false), (1187, false), (1201, false)],
  [(1153, false), (1155, false), (1396, false)],
  [(1153, false), (1187, false), (1252, false)],
  [(1153, false), (1155, false), (1397, false)],
  [(1153, false), (1187, false), (1269, false)],
  [(1153, false), (1155, false), (1398, false)],
  [(1153, false), (1187, false), (1286, false)],
  [(1153, false), (1155, false), (1399, false)],
  [(1153, false), (1187, false), (1303, false)],
  [(1153, false), (1155, false), (1400, false)],
  [(1153, false), (1187, false), (1320, false)],
  [(1153, false), (1155, false), (1401, false)],
  [(1153, false), (1187, false), (1337, false)],
  [(1153, false), (1155, false), (1402, false)],
  [(1153, false), (1187, false), (1354, false)],
  [(1153, false), (1155, false), (1403, false)],
  [(1153, false), (1187, false), (1371, false)],
  [(1153, false), (1155, false), (1404, false)],
  [(1153, false), (1187, false), (1388, false)],
  [(1153, false), (1155, false), (1405, false)],
  [(1153, false), (1187, false), (1405, false)],
  [(1153, false), (1155, false), (1233, false)],
  [(1153, false), (1187, false), (1361, false)],
  [(1153, false), (1155, false), (1250, false)],
  [(1153, false), (1187, false), (1362, false)],
  [(1153, false), (1155, false), (1283, false)],
  [(1153, false), (1187, false), (1347, false)],
  [(1153, false), (1155, false), (1284, false)],
  [(1153, false), (1187, false), (1364, false)],
  [(1153, false), (1155, false), (1300, false)],
  [(1153, false), (1187, false), (1348, false)],
  [(1153, false), (1155, false), (1301, false)],
  [(1153, false), (1187, false), (1365, false)],
  [(1153, false), (1155, false), (1317, false)],
  [(1153, false), (1187, false), (1349, false)],
  [(1153, false), (1155, false), (1334, false)],
  [(1153, false), (1187, false), (1350, false)],
  [(1153, false), (1155, false), (1335, false)],
  [(1153, false), (1187, false), (1367, false)],
  [(1153, false), (1155, false), (1340, false)],
  [(1153, false), (1164, false), (1187, false)],
  [(1153, false), (1155, false), (1341, false)],
  [(1153, false), (1181, false), (1187, false)],
  [(1153, false), (1155, false), (1342, false)],
  [(1153, false), (1187, false), (1198, false)],
  [(1153, false), (1155, false), (1346, false)],
  [(1153, false), (1187, false), (1266, false)],
  [(1153, false), (1155, false), (1348, false)],
  [(1153, false), (1187, false), (1300, false)],
  [(1153, false), (1155, false), (1349, false)],
  [(1153, false), (1187, false), (1317, false)],
  [(1153, false), (1155, false), (1350, false)],
  [(1153, false), (1187, false), (1334, false)],
  [(1153, false), (1155, false), (1351, false)],
  [(1153, false), (1187, false), (1351, false)],
  [(1153, false), (1155, false), (1352, false)],
  [(1153, false), (1187, false), (1368, false)],
  [(1153, false), (1155, false), (1359, false)],
  [(1153, false), (1187, false), (1199, false)],
  [(1153, false), (1155, false), (1362, false)],
  [(1153, false), (1187, false), (1250, false)],
  [(1153, false), (1155, false), (1363, false)],
  [(1153, false), (1187, false), (1267, false)],
  [(1153, false), (1155, false), (1364, false)],
  [(1153, false), (1187, false), (1284, false)],
  [(1153, false), (1155, false), (1365, false)],
  [(1153, false), (1187, false), (1301, false)],
  [(1153, false), (1155, false), (1366, false)],
  [(1153, false), (1187, false), (1318, false)],
  [(1153, false), (1155, false), (1367, false)],
  [(1153, false), (1187, false), (1335, false)],
  [(1153, false), (1155, false), (1368, false)],
  [(1153, false), (1187, false), (1352, false)],
  [(1153, false), (1155, false), (1369, false)],
  [(1153, false), (1187, false), (1369, false)],
  [(1153, false), (1155, false), (1162, false)],
  [(1153, false), (1187, false), (1306, false)],
  [(1153, false), (1155, false), (1247, false)],
  [(1153, false), (1187, false), (1311, false)],
  [(1153, false), (1155, false), (1264, false)],
  [(1153, false), (1187, false), (1312, false)],
  [(1153, false), (1155, false), (1265, false)],
  [(1153, false), (1187, false), (1329, false)],
  [(1153, false), (1155, false), (1282, false)],
  [(1153, false), (1187, false), (1330, false)],
  [(1153, false), (1155, false), (1314, false)],
  [(1153, false), (1187, false), (1298, false)],
  [(1153, false), (1155, false), (1315, false)],
  [(1153, false), (1187, false), (1315, false)],
  [(1153, false), (1155, false), (1316, false)],
  [(1153, false), (1187, false), (1332, false)],
  [(1153, false), (1155, false), (1327, false)],
  [(1153, false), (1187, false), (1231, false)],
  [(1153, false), (1155, false), (1330, false)],
  [(1153, false), (1187, false), (1282, false)],
  [(1153, false), (1155, false), (1331, false)],
  [(1153, false), (1187, false), (1299, false)],
  [(1153, false), (1155, false), (1332, false)],
  [(1153, false), (1187, false), (1316, false)],
  [(1153, false), (1155, false), (1333, false)],
  [(1153, false), (1187, false), (1333, false)],
  [(1153, false), (1155, false), (1194, false)],
  [(1153, false), (1187, false), (1274, false)],
  [(1153, false), (1155, false), (1195, false)],
  [(1153, false), (1187, false), (1291, false)],
  [(1153, false), (1155, false), (1245, false)],
  [(1153, false), (1187, false), (1277, false)],
  [(1153, false), (1155, false), (1272, false)],
  [(1153, false), (1160, false), (1187, false)],
  [(1153, false), (1155, false), (1274, false)],
  [(1153, false), (1187, false), (1194, false)],
  [(1153, false), (1155, false), (1294, false)],
  [(1153, false), (1187, false), (1246, false)],
  [(1153, false), (1155, false), (1295, false)],
  [(1153, false), (1187, false), (1263, false)],
  [(1153, false), (1155, false), (1296, false)],
  [(1153, false), (1187, false), (1280, false)],
  [(1153, false), (1155, false), (1176, false)],
  [(1153, false), (1187, false), (1256, false)],
  [(1153, false), (1155, false), (1210, false)],
  [(1153, false), (1187, false), (1258, false)],
  [(1153, false), (1155, false), (1226, false)],
  [(1153, false), (1187, false), (1242, false)],
  [(1153, false), (1155, false), (1227, false)],
  [(1153, false), (1187, false), (1259, false)],
  [(1153, false), (1155, false), (1156, false)],
  [(1153, false), (1187, false), (1204, false)],
  [(1153, false), (1155, false), (1225, false)],
  [(1153, false), (1187, false), (1225, false)],
  [(1153, false), (1172, false), (1245, false)],
  [(1153, false), (1188, false), (1277, false)],
  [(1153, false), (1172, false), (1277, false)],
  [(1153, false), (1188, false), (1245, false)],
  [(1153, false), (1172, false), (1226, false)],
  [(1153, false), (1188, false), (1242, false)],
  [(1153, false), (1172, false), (1227, false)],
  [(1153, false), (1188, false), (1259, false)],
  [(1153, false), (1172, false), (1173, false)],
  [(1153, false), (1188, false), (1205, false)],
  [(1153, false), (1172, false), (1189, false)],
  [(1153, false), (1188, false), (1189, false)],
  [(1153, false), (1160, false), (1189, false)],
  [(1153, false), (1189, false), (1272, false)],
  [(1153, false), (1189, false), (1192, false)],
  [(1153, false), (1189, false), (1240, false)],
  [(1153, false), (1189, false), (1190, false)],
  [(1153, false), (1189, false), (1206, false)],
  [(1154, false), (1161, false), (1166, false)],
  [(1170, false), (1289, false), (1374, false)],
  [(1154, false), (1161, false), (1164, false)],
  [(1170, false), (1289, false), (1340, false)],
  [(1154, false), (1161, false), (1211, false)],
  [(1170, false), (1275, false), (1289, false)],
  [(1154, false), (1158, false), (1160, false)],
  [(1170, false), (1238, false), (1272, false)],
  [(1154, false), (1158, false), (1192, false)],
  [(1170, false), (1238, false), (1240, false)],
  [(1154, false), (1159, false), (1166, false)],
  [(1170, false), (1255, false), (1374, false)],
  [(1154, false), (1159, false), (1164, false)],
  [(1170, false), (1255, false), (1340, false)],
  [(1154, false), (1195, false), (1209, false)],
  [(1170, false), (1241, false), (1291, false)],
  [(1154, false), (1240, false), (1241, false)],
  [(1170, false), (1192, false), (1209, false)],
  [(1154, false), (1240, false), (1257, false)],
  [(1170, false), (1192, false), (1193, false)],
  [(1154, false), (1241, false), (1255, false)],
  [(1159, false), (1170, false), (1209, false)],
  [(1154, false), (1196, false), (1255, false)],
  [(1159, false), (1170, false), (1308, false)],
  [(1154, false), (1255, false), (1306, false)],
  [(1159, false), (1162, false), (1170, false)],
  [(1154, false), (1255, false), (1307, false)],
  [(1159, false), (1170, false), (1179, false)],
  [(1154, false), (1194, false), (1255, false)],
  [(1159, false), (1170, false), (1274, false)],
  [(1154, false), (1255, false), (1290, false)],
  [(1159, false), (1170, false), (1178, false)],
  [(1154, false), (1255, false), (1292, false)],
  [(1159, false), (1170, false), (1212, false)],
  [(1154, false), (1204, false), (1206, false)],
  [(1156, false), (1170, false), (1190, false)],
  [(1154, false), (1222, false), (1274, false)],
  [(1170, false), (1174, false), (1194, false)],
  [(1154, false), (1222, false), (1258, false)],
  [(1170, false), (1174, false), (1210, false)],
  [(1154, false), (1196, false), (1223, false)],
  [(1170, false), (1191, false), (1308, false)],
  [(1154, false), (1194, false), (1223, false)],
  [(1170, false), (1191, false), (1274, false)],
  [(1154, false), (1223, false), (1245, false)],
  [(1170, false), (1191, false), (1277, false)],
  [(1154, false), (1223, false), (1277, false)],
  [(1170, false), (1191, false), (1245, false)],
  [(1154, false), (1193, false), (1223, false)],
  [(1170, false), (1191, false), (1257, false)],
  [(1154, false), (1225, false), (1273, false)],
  [(1170, false), (1177, false), (1225, false)],
  [(1154, false), (1225, false), (1240, false)],
  [(1170, false), (1192, false), (1225, false)],
  [(1154, false), (1155, false), (1174, false)],
  [(1170, false), (1187, false), (1222, false)],
  [(1154, false), (1155, false), (1171, false)],
  [(1170, false), (1171, false), (1187, false)],
  [(1171, false), (1174, false), (1191, false)],
  [(1171, false), (1222, false), (1223, false)],
  [(1171, false), (1190, false), (1207, false)],
  [(1171, false), (1206, false), (1207, false)],
  [(1171, false), (1191, false), (1274, false)],
  [(1171, false), (1194, false), (1223, false)],
  [(1171, false), (1191, false), (1277, false)],
  [(1171, false), (1223, false), (1245, false)],
  [(1171, false), (1191, false), (1291, false)],
  [(1171, false), (1195, false), (1223, false)],
  [(1171, false), (1191, false), (1225, false)],
  [(1171, false), (1223, false), (1225, false)],
  [(1171, false), (1172, false), (1273, false)],
  [(1171, false), (1177, false), (1188, false)],
  [(1171, false), (1172, false), (1240, false)],
  [(1171, false), (1188, false), (1192, false)],
  [(1171, false), (1172, false), (1173, false)],
  [(1171, false), (1188, false), (1205, false)],
  [(1156, false), (1171, false), (1188, false)],
  [(1171, false), (1172, false), (1204, false)],
  [(1171, false), (1172, false), (1189, false)],
  [(1171, false), (1188, false), (1189, false)],
  [(1156, false), (1164, false), (1172, false)],
  [(1188, false), (1204, false), (1340, false)],
  [(1156, false), (1172, false), (1181, false)],
  [(1188, false), (1204, false), (1341, false)],
  [(1156, false), (1172, false), (1198, false)],
  [(1188, false), (1204, false), (1342, false)],
  [(1156, false), (1172, false), (1196, false)],
  [(1188, false), (1204, false), (1308, false)],
  [(1156, false), (1172, false), (1195, false)],
  [(1188, false), (1204, false), (1291, false)],
  [(1156, false), (1172, false), (1245, false)],
  [(1188, false), (1204, false), (1277, false)],
  [(1156, false), (1172, false), (1277, false)],
  [(1188, false), (1204, false), (1245, false)],
  [(1156, false), (1172, false), (1226, false)],
  [(1188, false), (1204, false), (1242, false)],
  [(1156, false), (1172, false), (1227, false)],
  [(1188, false), (1204, false), (1259, false)],
  [(1172, false), (1173, false), (1174, false)],
  [(1188, false), (1205, false), (1222, false)],
  [(1172, false), (1189, false), (1222, false)],
  [(1174, false), (1188, false), (1189, false)],
  [(1174, false), (1189, false), (1206, false)],
  [(1189, false), (1190, false), (1222, false)],
  [(1189, false), (1190, false), (1194, false)],
  [(1189, false), (1206, false), (1274, false)],
  [(1189, false), (1190, false), (1195, false)],
  [(1189, false), (1206, false), (1291, false)],
  [(1189, false), (1190, false), (1245, false)],
  [(1189, false), (1206, false), (1277, false)],
  [(1189, false), (1190, false), (1262, false)],
  [(1189, false), (1206, false), (1278, false)],
  [(1189, false), (1190, false), (1274, false)],
  [(1189, false), (1194, false), (1206, false)],
  [(1189, false), (1190, false), (1225, false)],
  [(1189, false), (1206, false), (1225, false)]
]

def savedKinds : Array BlockerKind := #[
  .triple 0,
  .triple 1,
  .triple 2,
  .triple 3,
  .triple 4,
  .triple 5,
  .triple 6,
  .triple 7,
  .triple 8,
  .triple 9,
  .triple 10,
  .triple 11,
  .triple 12,
  .triple 13,
  .triple 14,
  .triple 15,
  .triple 16,
  .triple 17,
  .triple 18,
  .triple 19,
  .triple 20,
  .triple 21,
  .triple 22,
  .triple 23,
  .triple 24,
  .triple 25,
  .double 0,
  .double 1,
  .triple 26,
  .triple 27,
  .triple 28,
  .triple 29,
  .triple 30,
  .triple 31,
  .triple 32,
  .triple 33,
  .triple 34,
  .triple 35,
  .triple 36,
  .triple 37,
  .triple 38,
  .triple 39,
  .triple 40,
  .triple 41,
  .triple 42,
  .triple 43,
  .triple 44,
  .triple 45,
  .triple 46,
  .triple 47,
  .triple 48,
  .triple 49,
  .triple 50,
  .triple 51,
  .triple 52,
  .triple 53,
  .triple 54,
  .triple 55,
  .triple 56,
  .triple 57,
  .triple 58,
  .triple 59,
  .triple 60,
  .triple 61,
  .triple 62,
  .triple 63,
  .triple 64,
  .triple 65,
  .triple 66,
  .triple 67,
  .triple 68,
  .triple 69,
  .triple 70,
  .triple 71,
  .triple 72,
  .triple 73,
  .triple 74,
  .triple 75,
  .triple 76,
  .triple 77,
  .triple 78,
  .triple 79,
  .triple 80,
  .triple 81,
  .triple 82,
  .triple 83,
  .triple 84,
  .triple 85,
  .triple 86,
  .triple 87,
  .triple 88,
  .triple 89,
  .triple 90,
  .triple 91,
  .triple 92,
  .triple 93,
  .triple 94,
  .triple 95,
  .triple 96,
  .triple 97,
  .triple 98,
  .triple 99,
  .triple 100,
  .triple 101,
  .triple 102,
  .triple 103,
  .triple 104,
  .triple 105,
  .triple 106,
  .triple 107,
  .triple 108,
  .triple 109,
  .triple 110,
  .triple 111,
  .triple 112,
  .triple 113,
  .triple 114,
  .triple 115,
  .triple 116,
  .triple 117,
  .triple 118,
  .triple 119,
  .triple 120,
  .triple 121,
  .triple 122,
  .triple 123,
  .triple 124,
  .triple 125,
  .triple 126,
  .triple 127,
  .triple 128,
  .triple 129,
  .triple 130,
  .triple 131,
  .triple 132,
  .triple 133,
  .triple 134,
  .triple 135,
  .triple 136,
  .triple 137,
  .triple 138,
  .triple 139,
  .triple 140,
  .triple 141,
  .triple 142,
  .triple 143,
  .triple 144,
  .triple 145,
  .triple 146,
  .triple 147,
  .triple 148,
  .triple 149,
  .triple 150,
  .triple 151,
  .triple 152,
  .triple 153,
  .triple 154,
  .triple 155,
  .triple 156,
  .triple 157,
  .triple 158,
  .triple 159,
  .triple 160,
  .triple 161,
  .triple 162,
  .triple 163,
  .triple 164,
  .triple 165,
  .triple 166,
  .triple 167,
  .triple 168,
  .triple 169,
  .triple 170,
  .triple 171,
  .triple 172,
  .triple 173,
  .triple 174,
  .triple 175,
  .triple 176,
  .triple 177,
  .triple 178,
  .triple 179,
  .triple 180,
  .triple 181,
  .triple 182,
  .triple 183,
  .triple 184,
  .triple 185,
  .triple 186,
  .triple 187,
  .triple 188,
  .triple 189,
  .triple 190,
  .triple 191,
  .triple 192,
  .triple 193,
  .triple 194,
  .triple 195,
  .triple 196,
  .triple 197,
  .triple 198,
  .triple 199,
  .triple 200,
  .triple 201,
  .triple 202,
  .triple 203,
  .triple 204,
  .triple 205,
  .triple 206,
  .triple 207,
  .triple 208,
  .triple 209,
  .triple 210,
  .triple 211,
  .triple 212,
  .triple 213,
  .triple 214,
  .triple 215,
  .triple 216,
  .triple 217,
  .triple 218,
  .triple 219,
  .triple 220,
  .triple 221,
  .triple 222,
  .triple 223,
  .triple 224,
  .triple 225,
  .triple 226,
  .triple 227,
  .double 2,
  .double 3,
  .triple 228,
  .triple 229,
  .triple 230,
  .triple 231,
  .triple 232,
  .triple 233,
  .triple 234,
  .triple 235,
  .triple 236,
  .triple 237,
  .triple 238,
  .triple 239,
  .triple 240,
  .triple 241,
  .triple 242,
  .triple 243,
  .triple 244,
  .triple 245,
  .triple 246,
  .triple 247,
  .triple 248,
  .triple 249,
  .triple 250,
  .triple 251,
  .triple 252,
  .triple 253,
  .triple 254,
  .triple 255,
  .triple 256,
  .triple 257,
  .triple 258,
  .triple 259,
  .triple 260,
  .triple 261,
  .triple 262,
  .triple 263,
  .triple 264,
  .triple 265,
  .triple 266,
  .triple 267,
  .triple 268,
  .triple 269,
  .triple 270,
  .triple 271,
  .triple 272,
  .triple 273,
  .triple 274,
  .triple 275,
  .triple 276,
  .triple 277,
  .triple 278,
  .triple 279,
  .triple 280,
  .triple 281,
  .triple 282,
  .triple 283,
  .triple 284,
  .triple 285,
  .triple 286,
  .triple 287,
  .triple 288,
  .triple 289,
  .triple 290,
  .triple 291,
  .triple 292,
  .triple 293,
  .triple 294,
  .triple 295,
  .triple 296,
  .triple 297,
  .triple 298,
  .triple 299,
  .triple 300,
  .triple 301,
  .triple 302,
  .triple 303,
  .triple 304,
  .triple 305,
  .triple 306,
  .triple 307,
  .triple 308,
  .triple 309,
  .triple 310,
  .triple 311,
  .triple 312,
  .triple 313,
  .triple 314,
  .triple 315,
  .triple 316,
  .triple 317,
  .triple 318,
  .triple 319,
  .triple 320,
  .triple 321,
  .triple 322,
  .triple 323,
  .triple 324,
  .triple 325,
  .triple 326,
  .triple 327,
  .triple 328,
  .triple 329,
  .triple 330,
  .triple 331,
  .triple 332,
  .triple 333,
  .triple 334,
  .triple 335,
  .triple 336,
  .triple 337,
  .triple 338,
  .triple 339,
  .triple 340,
  .triple 341,
  .triple 342,
  .triple 343,
  .triple 344,
  .triple 345,
  .triple 346,
  .triple 347,
  .triple 348,
  .triple 349,
  .triple 350,
  .triple 351,
  .triple 352,
  .triple 353,
  .triple 354,
  .triple 355,
  .triple 356,
  .triple 357,
  .triple 358,
  .triple 359,
  .triple 360,
  .triple 361,
  .triple 362,
  .triple 363,
  .triple 364,
  .triple 365,
  .triple 366,
  .triple 367,
  .triple 368,
  .triple 369,
  .triple 370,
  .triple 371,
  .triple 372,
  .triple 373,
  .triple 374,
  .triple 375,
  .triple 376,
  .triple 377,
  .triple 378,
  .triple 379,
  .triple 380,
  .triple 381,
  .triple 382,
  .triple 383,
  .triple 384,
  .triple 385,
  .triple 386,
  .triple 387,
  .triple 388,
  .triple 389,
  .triple 390,
  .triple 391,
  .triple 392,
  .triple 393,
  .triple 394,
  .triple 395,
  .triple 396,
  .triple 397,
  .triple 398,
  .triple 399,
  .triple 400,
  .triple 401,
  .triple 402,
  .triple 403,
  .triple 404,
  .triple 405,
  .triple 406,
  .triple 407,
  .triple 408,
  .triple 409,
  .triple 410,
  .triple 411,
  .triple 412,
  .triple 413,
  .triple 414,
  .triple 415,
  .triple 416,
  .triple 417,
  .triple 418,
  .triple 419,
  .triple 420,
  .triple 421,
  .triple 422,
  .triple 423,
  .triple 424,
  .triple 425,
  .triple 426,
  .triple 427,
  .triple 428,
  .triple 429,
  .triple 430,
  .triple 431,
  .triple 432,
  .triple 433,
  .triple 434,
  .triple 435,
  .triple 436,
  .triple 437,
  .triple 438,
  .triple 439,
  .triple 440,
  .triple 441,
  .triple 442,
  .triple 443,
  .triple 444,
  .triple 445,
  .triple 446,
  .triple 447,
  .triple 448,
  .triple 449,
  .triple 450,
  .triple 451,
  .triple 452,
  .triple 453,
  .triple 454,
  .triple 455,
  .triple 456,
  .triple 457,
  .triple 458,
  .triple 459,
  .triple 460,
  .triple 461,
  .triple 462,
  .triple 463,
  .triple 464,
  .triple 465,
  .triple 466,
  .triple 467,
  .triple 468,
  .triple 469,
  .triple 470,
  .triple 471,
  .triple 472,
  .triple 473,
  .triple 474,
  .triple 475,
  .triple 476,
  .triple 477,
  .triple 478,
  .triple 479,
  .triple 480,
  .triple 481,
  .triple 482,
  .triple 483,
  .triple 484,
  .triple 485,
  .triple 486,
  .triple 487,
  .triple 488,
  .triple 489,
  .triple 490,
  .triple 491,
  .triple 492,
  .triple 493,
  .triple 494,
  .triple 495,
  .triple 496,
  .triple 497,
  .triple 498,
  .triple 499,
  .triple 500,
  .triple 501,
  .triple 502,
  .triple 503,
  .triple 504,
  .triple 505,
  .triple 506,
  .triple 507,
  .triple 508,
  .triple 509,
  .triple 510,
  .triple 511,
  .triple 512,
  .triple 513,
  .triple 514,
  .triple 515,
  .triple 516,
  .triple 517,
  .triple 518,
  .triple 519,
  .triple 520,
  .triple 521,
  .triple 522,
  .triple 523,
  .triple 524,
  .triple 525,
  .triple 526,
  .triple 527,
  .triple 528,
  .triple 529,
  .triple 530,
  .triple 531,
  .triple 532,
  .triple 533,
  .triple 534,
  .triple 535,
  .triple 536,
  .triple 537,
  .triple 538,
  .triple 539,
  .triple 540,
  .triple 541,
  .triple 542,
  .triple 543,
  .triple 544,
  .triple 545,
  .triple 546,
  .triple 547,
  .triple 548,
  .triple 549,
  .triple 550,
  .triple 551,
  .triple 552,
  .triple 553,
  .triple 554,
  .triple 555,
  .triple 556,
  .triple 557,
  .triple 558,
  .triple 559,
  .triple 560,
  .triple 561,
  .triple 562,
  .triple 563,
  .triple 564,
  .triple 565,
  .triple 566,
  .triple 567,
  .triple 568,
  .triple 569,
  .triple 570,
  .triple 571,
  .triple 572,
  .triple 573,
  .triple 574,
  .triple 575,
  .triple 576,
  .triple 577,
  .triple 578,
  .triple 579,
  .triple 580,
  .triple 581,
  .triple 582,
  .triple 583,
  .triple 584,
  .triple 585,
  .triple 586,
  .triple 587,
  .triple 588,
  .triple 589,
  .triple 590,
  .triple 591,
  .triple 592,
  .triple 593,
  .triple 594,
  .triple 595,
  .triple 596,
  .triple 597,
  .triple 598,
  .triple 599,
  .triple 600,
  .triple 601,
  .triple 602,
  .triple 603,
  .triple 604,
  .triple 605,
  .triple 606,
  .triple 607,
  .triple 608,
  .triple 609,
  .triple 610,
  .triple 611,
  .triple 612,
  .triple 613,
  .triple 614,
  .triple 615,
  .triple 616,
  .triple 617,
  .triple 618,
  .triple 619,
  .triple 620,
  .triple 621,
  .triple 622,
  .triple 623,
  .triple 624,
  .triple 625,
  .triple 626,
  .triple 627,
  .triple 628,
  .triple 629,
  .triple 630,
  .triple 631,
  .triple 632,
  .triple 633,
  .triple 634,
  .triple 635,
  .triple 636,
  .triple 637,
  .triple 638,
  .triple 639,
  .triple 640,
  .triple 641,
  .triple 642,
  .triple 643,
  .triple 644,
  .triple 645,
  .triple 646,
  .triple 647,
  .triple 648,
  .triple 649,
  .triple 650,
  .triple 651,
  .triple 652,
  .triple 653,
  .triple 654,
  .triple 655,
  .triple 656,
  .triple 657
]

def savedBlockerFormula : CNF ℕ := ⟨savedRows⟩

theorem savedRows_size : savedRows.size = 662 := by decide +kernel

theorem savedKinds_size : savedKinds.size = 662 := by decide +kernel

private def rawGrid : List Cell :=
  (List.range 17).flatMap fun r => (List.range 17).map fun c => (r,c)

private def doublePoints (i : Fin 4) : List Cell :=
  (#[
    [(0,3),(3,2)], [(2,3),(3,0)], [(0,0),(0,2)], [(0,0),(2,0)]
  ] : Array (List Cell))[i.val]!

private def canonicalBlocker : BlockerKind → CNF.Clause ℕ
  | .triple i =>
    let t := row i
    [(holeCode (decode t.2.1), false), (holeCode (decode t.2.2.1), false),
      (holeCode (decode t.2.2.2), false)]
  | .double i =>
    let d := doublePoints i
    (d.map fun p => (holeCode p, false)) ++
      ((rawGrid.filter fun p => decide (p ∉ d)).map fun p => (holeCode p, true))

private theorem rawGrid_mem (p : Cell) : p ∈ rawGrid ↔ p ∈ region := by
  rcases p with ⟨r,c⟩
  have grid : (r,c) ∈ rawGrid ↔ r < 17 ∧ c < 17 := by
    constructor
    · intro h
      obtain ⟨u, hu, hh⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hh
      change (u,v) = (r,c) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨List.mem_range.mp hu, List.mem_range.mp hv⟩
    · rintro ⟨hr,hc⟩
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩
  rw [grid]
  change (r < 17 ∧ c < 17) ↔
    (r,c) ∈ (board 35).filter (fun p => p.1 < 17 ∧ p.2 < 17)
  constructor
  · rintro ⟨hr,hc⟩
    exact Finset.mem_filter.mpr ⟨mem_board.mpr
      ⟨show r < 35 by omega, show c < 35 by omega⟩, hr, hc⟩
  · exact fun h => (Finset.mem_filter.mp h).2

private theorem doublePoints_spec : ∀ i : Fin 4,
    (doublePoints i).toFinset = doublePattern i := by decide +kernel

private theorem canonicalBlocker_spec (kind : BlockerKind) :
    (canonicalBlocker kind).toFinset = literalSet kind := by
  cases kind with
  | triple i =>
    ext lit
    simp [canonicalBlocker, literalSet, pattern, Finset.image_insert, Finset.image_singleton, eq_comm]
  | double i =>
    have hd (p : Cell) : p ∈ doublePoints i ↔ p ∈ doublePattern i := by
      rw [← doublePoints_spec i, List.mem_toFinset]
    ext lit
    simp only [canonicalBlocker, literalSet, List.mem_toFinset, List.mem_append,
      List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_union,
      Finset.mem_image, Finset.mem_sdiff, rawGrid_mem, hd]

private def orderedRow (n : ℕ) : Prop :=
  savedRows[n]! = canonicalBlocker (savedKinds[n]!)

private def orderedBlock (start count : ℕ) : Prop :=
  ∀ j : Fin count, orderedRow (start + j.val)

private theorem appendBlock (start a b : ℕ)
    (left : orderedBlock start a) (right : orderedBlock (start + a) b) :
    orderedBlock start (a + b) := by
  intro j
  by_cases h : j.val < a
  · exact left ⟨j.val,h⟩
  · have under : j.val - a < b := by
      have bound := j.isLt
      omega
    have shift : (start + a) + (j.val - a) = start + j.val := by omega
    have result : orderedRow ((start + a) + (j.val - a)) :=
      right ⟨j.val - a,under⟩
    simpa only [shift] using result

private def checked0 : orderedBlock 0 26 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked26 : orderedBlock 26 1 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked27 : orderedBlock 27 1 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked28 : orderedBlock 28 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked60 : orderedBlock 60 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked92 : orderedBlock 92 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked124 : orderedBlock 124 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked156 : orderedBlock 156 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked188 : orderedBlock 188 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked220 : orderedBlock 220 10 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked230 : orderedBlock 230 1 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked231 : orderedBlock 231 1 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked232 : orderedBlock 232 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked264 : orderedBlock 264 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked296 : orderedBlock 296 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked328 : orderedBlock 328 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked360 : orderedBlock 360 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked392 : orderedBlock 392 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked424 : orderedBlock 424 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked456 : orderedBlock 456 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked488 : orderedBlock 488 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked520 : orderedBlock 520 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked552 : orderedBlock 552 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked584 : orderedBlock 584 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked616 : orderedBlock 616 32 := by
  unfold orderedBlock orderedRow
  decide +kernel

private def checked648 : orderedBlock 648 14 := by
  unfold orderedBlock orderedRow
  decide +kernel

private theorem allOrdered : orderedBlock 0 662 := by
  have through27 : orderedBlock 0 27 :=
    appendBlock 0 26 1 checked0 checked26
  have through28 : orderedBlock 0 28 :=
    appendBlock 0 27 1 through27 checked27
  have through60 : orderedBlock 0 60 :=
    appendBlock 0 28 32 through28 checked28
  have through92 : orderedBlock 0 92 :=
    appendBlock 0 60 32 through60 checked60
  have through124 : orderedBlock 0 124 :=
    appendBlock 0 92 32 through92 checked92
  have through156 : orderedBlock 0 156 :=
    appendBlock 0 124 32 through124 checked124
  have through188 : orderedBlock 0 188 :=
    appendBlock 0 156 32 through156 checked156
  have through220 : orderedBlock 0 220 :=
    appendBlock 0 188 32 through188 checked188
  have through230 : orderedBlock 0 230 :=
    appendBlock 0 220 10 through220 checked220
  have through231 : orderedBlock 0 231 :=
    appendBlock 0 230 1 through230 checked230
  have through232 : orderedBlock 0 232 :=
    appendBlock 0 231 1 through231 checked231
  have through264 : orderedBlock 0 264 :=
    appendBlock 0 232 32 through232 checked232
  have through296 : orderedBlock 0 296 :=
    appendBlock 0 264 32 through264 checked264
  have through328 : orderedBlock 0 328 :=
    appendBlock 0 296 32 through296 checked296
  have through360 : orderedBlock 0 360 :=
    appendBlock 0 328 32 through328 checked328
  have through392 : orderedBlock 0 392 :=
    appendBlock 0 360 32 through360 checked360
  have through424 : orderedBlock 0 424 :=
    appendBlock 0 392 32 through392 checked392
  have through456 : orderedBlock 0 456 :=
    appendBlock 0 424 32 through424 checked424
  have through488 : orderedBlock 0 488 :=
    appendBlock 0 456 32 through456 checked456
  have through520 : orderedBlock 0 520 :=
    appendBlock 0 488 32 through488 checked488
  have through552 : orderedBlock 0 552 :=
    appendBlock 0 520 32 through520 checked520
  have through584 : orderedBlock 0 584 :=
    appendBlock 0 552 32 through552 checked552
  have through616 : orderedBlock 0 616 :=
    appendBlock 0 584 32 through584 checked584
  have through648 : orderedBlock 0 648 :=
    appendBlock 0 616 32 through616 checked616
  have through662 : orderedBlock 0 662 :=
    appendBlock 0 648 14 through648 checked648
  exact through662

/-- This checks every saved row against its original catalog-pattern label. -/
theorem saved_rows_match : ∀ i : Fin 662,
    (savedRows[i.val]!).toFinset = literalSet (savedKinds[i.val]!) := by
  intro i
  have matched : savedRows[i.val]! = canonicalBlocker (savedKinds[i.val]!) := by
    simpa only [orderedRow,Nat.zero_add] using allOrdered i
  rw [matched]
  exact canonicalBlocker_spec _

theorem saved_blockers_physical (a : ℕ → Bool) (H : Tile) (inside : H ⊆ region)
    (three : H.card = 3) (missing : ∀ i : PatternIndex, H ≠ pattern i)
    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H)) :
    savedBlockerFormula.eval a = true := by
  change savedRows.all (fun c => c.eval a) = true
  apply Array.all_eq_true.mpr
  intro index bounded
  have small : index < 662 := by simpa only [savedRows_size] using bounded
  have row : (savedRows[index]'bounded).toFinset = literalSet (savedKinds[index]!) := by
    simpa only [getElem!_pos savedRows index bounded] using saved_rows_match ⟨index, small⟩
  exact row_physical a H inside three missing holes (savedKinds[index]!)
    (savedRows[index]'bounded) row

#print axioms doublePattern_card
#print axioms row_physical
#print axioms savedRows_size
#print axioms savedKinds_size
#print axioms saved_rows_match
#print axioms saved_blockers_physical

end Packing35.CornerSavedBlockerReview
