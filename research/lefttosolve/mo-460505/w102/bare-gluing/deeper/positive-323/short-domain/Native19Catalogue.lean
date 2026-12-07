namespace Native19Catalogue

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The only three signed directions read by the two geometric exclusions. -/
structure NativeRow where
  originalId : Nat
  sum112 : Nat
  sum1040 : Option Nat
  sum1409 : Option Nat
  deriving DecidableEq

private def rows0 : List NativeRow :=
  [
    ⟨53, 128, none, none⟩,
    ⟨54, 128, none, none⟩,
    ⟨97, 270, none, none⟩,
    ⟨98, 270, none, none⟩,
    ⟨99, 540, none, none⟩,
    ⟨100, 540, none, none⟩,
    ⟨125, 305, none, none⟩,
    ⟨126, 305, none, none⟩,
    ⟨127, 517, none, none⟩,
    ⟨128, 517, none, none⟩,
    ⟨147, 648, none, none⟩,
    ⟨148, 648, none, none⟩,
    ⟨150, 326, none, none⟩,
    ⟨210, 403, none, none⟩,
    ⟨281, 480, none, none⟩,
    ⟨291, 1476, none, none⟩,
    ⟨292, 1476, none, none⟩,
    ⟨299, 1477, none, none⟩,
    ⟨306, 745, none, none⟩,
    ⟨308, 1481, none, none⟩,
    ⟨326, 768, none, none⟩,
    ⟨328, 1536, none, none⟩,
    ⟨354, 778, none, none⟩,
    ⟨370, 794, none, none⟩]

private def rows1 : List NativeRow :=
  [
    ⟨372, 1504, none, none⟩,
    ⟨409, 825, none, none⟩,
    ⟨411, 1641, none, none⟩,
    ⟨413, 826, none, none⟩,
    ⟨417, 827, none, none⟩,
    ⟨418, 827, none, none⟩,
    ⟨425, 832, none, none⟩,
    ⟨426, 832, none, none⟩,
    ⟨427, 1637, none, none⟩,
    ⟨428, 1637, none, none⟩,
    ⟨449, 850, none, none⟩,
    ⟨450, 850, none, none⟩,
    ⟨451, 1700, none, none⟩,
    ⟨452, 1700, none, none⟩,
    ⟨453, 851, none, none⟩,
    ⟨455, 1699, none, none⟩,
    ⟨459, 1683, none, none⟩,
    ⟨460, 1683, none, none⟩,
    ⟨461, 856, none, none⟩,
    ⟨462, 856, none, none⟩,
    ⟨469, 873, none, none⟩,
    ⟨470, 873, none, none⟩,
    ⟨473, 874, none, none⟩,
    ⟨475, 1667, none, none⟩]

private def rows2 : List NativeRow :=
  [
    ⟨477, 875, none, none⟩,
    ⟨479, 1666, none, none⟩,
    ⟨501, 890, none, none⟩,
    ⟨502, 890, none, none⟩,
    ⟨503, 1660, none, none⟩,
    ⟨504, 1660, none, none⟩,
    ⟨515, 1558, none, none⟩,
    ⟨516, 1558, none, none⟩,
    ⟨529, 909, none, none⟩,
    ⟨530, 909, none, none⟩,
    ⟨597, 962, none, none⟩,
    ⟨598, 962, none, none⟩,
    ⟨613, 973, none, none⟩,
    ⟨614, 973, none, none⟩,
    ⟨641, 984, none, none⟩,
    ⟨642, 984, none, none⟩,
    ⟨643, 1968, none, none⟩,
    ⟨644, 1968, none, none⟩,
    ⟨669, 993, none, none⟩,
    ⟨670, 993, none, none⟩,
    ⟨671, 1959, none, none⟩,
    ⟨672, 1959, none, none⟩,
    ⟨675, 1961, none, none⟩,
    ⟨676, 1961, none, none⟩]

private def rows3 : List NativeRow :=
  [
    ⟨693, 1005, none, none⟩,
    ⟨694, 1005, none, none⟩,
    ⟨705, 1010, none, none⟩,
    ⟨706, 1010, none, none⟩,
    ⟨707, 2017, none, none⟩,
    ⟨708, 2017, none, none⟩,
    ⟨737, 1019, none, none⟩,
    ⟨738, 1019, none, none⟩,
    ⟨739, 2008, none, none⟩,
    ⟨740, 2008, none, none⟩,
    ⟨765, 1031, none, none⟩,
    ⟨766, 1031, none, none⟩,
    ⟨771, 1989, none, none⟩,
    ⟨772, 1989, none, none⟩,
    ⟨901, 1085, none, none⟩,
    ⟨902, 1085, none, none⟩,
    ⟨935, 2175, none, none⟩,
    ⟨936, 2175, none, none⟩,
    ⟨971, 2137, none, none⟩,
    ⟨972, 2137, none, none⟩,
    ⟨1041, 1143, none, none⟩,
    ⟨1043, 2043, none, none⟩,
    ⟨1061, 1150, none, none⟩,
    ⟨1062, 1150, none, none⟩]

private def rows4 : List NativeRow :=
  [
    ⟨1063, 2048, none, none⟩,
    ⟨1064, 2048, none, none⟩,
    ⟨1097, 1167, none, none⟩,
    ⟨1098, 1167, none, none⟩,
    ⟨1099, 2082, none, none⟩,
    ⟨1100, 2082, none, none⟩,
    ⟨1101, 1168, none, none⟩,
    ⟨1102, 1168, none, none⟩,
    ⟨1103, 2084, none, none⟩,
    ⟨1104, 2084, none, none⟩,
    ⟨1117, 1173, none, none⟩,
    ⟨1118, 1173, none, none⟩,
    ⟨1145, 1182, none, none⟩,
    ⟨1146, 1182, none, none⟩,
    ⟨1147, 2094, none, none⟩,
    ⟨1148, 2094, none, none⟩,
    ⟨1151, 2096, none, none⟩,
    ⟨1152, 2096, none, none⟩,
    ⟨1224, 2066, none, none⟩,
    ⟨1245, 1224, none, none⟩,
    ⟨1246, 1224, none, none⟩,
    ⟨1252, 1720, none, none⟩,
    ⟨1273, 1245, none, none⟩,
    ⟨1274, 1245, none, none⟩]

private def rows5 : List NativeRow :=
  [
    ⟨1289, 1259, none, none⟩,
    ⟨1290, 1259, none, none⟩,
    ⟨1291, 1777, none, none⟩,
    ⟨1292, 1777, none, none⟩,
    ⟨1301, 1265, none, none⟩,
    ⟨1302, 1265, none, none⟩,
    ⟨1303, 1771, none, none⟩,
    ⟨1304, 1771, none, none⟩,
    ⟨1317, 1275, none, (some 1275)⟩,
    ⟨1318, 1275, none, (some 1275)⟩,
    ⟨1319, 1731, none, (some 1731)⟩,
    ⟨1320, 1731, none, (some 1731)⟩,
    ⟨1323, 1732, none, none⟩,
    ⟨1324, 1732, none, none⟩,
    ⟨1329, 1282, none, none⟩,
    ⟨1330, 1282, none, none⟩,
    ⟨1331, 1754, none, none⟩,
    ⟨1332, 1754, none, none⟩,
    ⟨1345, 1296, none, none⟩,
    ⟨1346, 1296, none, none⟩,
    ⟨1349, 1297, none, (some 1297)⟩,
    ⟨1350, 1297, none, (some 1297)⟩,
    ⟨1365, 1312, none, none⟩,
    ⟨1366, 1312, none, none⟩]

private def rows6 : List NativeRow :=
  [
    ⟨1367, 1886, none, none⟩,
    ⟨1368, 1886, none, none⟩,
    ⟨1369, 1313, none, none⟩,
    ⟨1370, 1313, none, none⟩,
    ⟨1397, 1329, none, (some 0)⟩,
    ⟨1398, 1329, none, (some 0)⟩,
    ⟨1399, 1920, none, (some 0)⟩,
    ⟨1400, 1920, none, (some 0)⟩,
    ⟨1403, 1921, none, none⟩,
    ⟨1404, 1921, none, none⟩,
    ⟨1405, 1335, none, none⟩,
    ⟨1406, 1335, none, none⟩,
    ⟨1407, 1941, none, none⟩,
    ⟨1408, 1941, none, none⟩,
    ⟨1409, 1336, none, none⟩,
    ⟨1410, 1336, none, none⟩,
    ⟨1411, 1943, none, none⟩,
    ⟨1412, 1943, none, none⟩,
    ⟨1413, 1341, none, none⟩,
    ⟨1414, 1341, none, none⟩,
    ⟨1417, 1342, none, none⟩,
    ⟨1418, 1342, none, none⟩,
    ⟨1425, 1354, none, none⟩,
    ⟨1426, 1354, none, none⟩]

private def rows7 : List NativeRow :=
  [
    ⟨1427, 1898, none, none⟩,
    ⟨1429, 1355, none, (some 0)⟩,
    ⟨1430, 1355, none, (some 0)⟩,
    ⟨1431, 1897, none, (some 0)⟩,
    ⟨1432, 1897, none, (some 0)⟩,
    ⟨1445, 1359, none, none⟩,
    ⟨1446, 1359, none, none⟩,
    ⟨1453, 1374, none, none⟩,
    ⟨1454, 1374, none, none⟩,
    ⟨1455, 1902, none, none⟩,
    ⟨1456, 1902, none, none⟩,
    ⟨1461, 1376, none, none⟩,
    ⟨1462, 1376, none, none⟩,
    ⟨1463, 1903, none, none⟩,
    ⟨1464, 1903, none, none⟩,
    ⟨1473, 1379, none, none⟩,
    ⟨1474, 1379, none, none⟩,
    ⟨1475, 1783, none, none⟩,
    ⟨1476, 1783, none, none⟩,
    ⟨1489, 1390, none, none⟩,
    ⟨1491, 1808, none, none⟩,
    ⟨1499, 1793, none, none⟩,
    ⟨1500, 1793, none, none⟩,
    ⟨1505, 1408, none, none⟩]

private def rows8 : List NativeRow :=
  [
    ⟨1506, 1408, none, none⟩,
    ⟨1509, 1409, none, (some 35)⟩,
    ⟨1510, 1409, none, (some 58)⟩,
    ⟨1517, 1411, none, none⟩,
    ⟨1518, 1411, none, none⟩,
    ⟨1519, 1841, none, none⟩,
    ⟨1520, 1841, none, none⟩,
    ⟨1525, 1413, none, none⟩,
    ⟨1527, 1854, none, none⟩,
    ⟨1553, 1434, none, none⟩,
    ⟨1554, 1434, none, none⟩,
    ⟨1555, 1815, none, none⟩,
    ⟨1556, 1815, none, none⟩,
    ⟨1569, 1448, none, none⟩,
    ⟨1595, 72, none, none⟩,
    ⟨1599, 74, none, none⟩,
    ⟨1627, 237, none, none⟩,
    ⟨1676, 500, none, none⟩,
    ⟨1717, 315, none, none⟩,
    ⟨1719, 522, none, none⟩,
    ⟨1731, 648, none, none⟩,
    ⟨1732, 648, none, none⟩,
    ⟨1733, 326, none, none⟩,
    ⟨1784, 683, none, none⟩]

private def rows9 : List NativeRow :=
  [
    ⟨1793, 403, none, none⟩,
    ⟨1875, 1476, none, none⟩,
    ⟨1876, 1476, none, none⟩,
    ⟨1883, 1477, none, none⟩,
    ⟨1884, 1477, none, none⟩,
    ⟨1909, 768, none, none⟩,
    ⟨1911, 1536, none, none⟩,
    ⟨1921, 771, none, none⟩,
    ⟨1923, 1533, none, none⟩,
    ⟨1925, 772, none, none⟩,
    ⟨1927, 1535, none, none⟩,
    ⟨1929, 773, none, none⟩,
    ⟨1931, 1534, none, none⟩,
    ⟨1937, 778, none, none⟩,
    ⟨1938, 778, none, none⟩,
    ⟨1969, 801, none, none⟩,
    ⟨1971, 1494, none, none⟩,
    ⟨2025, 848, none, none⟩,
    ⟨2033, 850, none, none⟩,
    ⟨2035, 1700, none, none⟩,
    ⟨2037, 851, none, none⟩,
    ⟨2039, 1699, none, none⟩,
    ⟨2085, 890, none, none⟩,
    ⟨2087, 1660, none, none⟩]

private def rows10 : List NativeRow :=
  [
    ⟨2099, 1558, none, none⟩,
    ⟨2100, 1558, none, none⟩,
    ⟨2113, 909, none, none⟩,
    ⟨2114, 909, none, none⟩,
    ⟨2117, 910, none, none⟩,
    ⟨2118, 910, none, none⟩,
    ⟨2125, 927, none, none⟩,
    ⟨2127, 1611, none, none⟩,
    ⟨2129, 928, none, none⟩,
    ⟨2131, 1613, none, none⟩,
    ⟨2133, 929, none, none⟩,
    ⟨2135, 1612, none, none⟩,
    ⟨2143, 1616, none, none⟩,
    ⟨2181, 962, none, none⟩,
    ⟨2182, 962, none, none⟩,
    ⟨2189, 967, none, none⟩,
    ⟨2191, 1583, none, none⟩,
    ⟨2195, 1582, none, none⟩,
    ⟨2197, 973, none, none⟩,
    ⟨2198, 973, none, none⟩,
    ⟨2213, 980, none, none⟩,
    ⟨2215, 1948, none, none⟩,
    ⟨2226, 984, none, none⟩,
    ⟨2228, 1968, none, none⟩]

private def rows11 : List NativeRow :=
  [
    ⟨2231, 1970, none, none⟩,
    ⟨2232, 1970, none, none⟩,
    ⟨2289, 1010, none, none⟩,
    ⟨2291, 2017, none, none⟩,
    ⟨2295, 2022, none, none⟩,
    ⟨2297, 1012, none, none⟩,
    ⟨2299, 2024, none, none⟩,
    ⟨2366, 1039, none, none⟩,
    ⟨2397, 1052, none, none⟩,
    ⟨2399, 1984, none, none⟩,
    ⟨2405, 1057, none, none⟩,
    ⟨2407, 2114, none, none⟩,
    ⟨2413, 1059, none, none⟩,
    ⟨2414, 1059, none, none⟩,
    ⟨2415, 2109, none, none⟩,
    ⟨2416, 2109, none, none⟩,
    ⟨2426, 1064, none, none⟩,
    ⟨2428, 2125, none, none⟩,
    ⟨2485, 1085, none, none⟩,
    ⟨2486, 1085, none, none⟩,
    ⟨2489, 1089, none, none⟩,
    ⟨2491, 2178, none, none⟩,
    ⟨2509, 1096, none, none⟩,
    ⟨2511, 2183, none, none⟩]

private def rows12 : List NativeRow :=
  [
    ⟨2519, 2175, none, none⟩,
    ⟨2565, 1119, none, none⟩,
    ⟨2567, 2157, none, none⟩,
    ⟨2593, 1128, none, none⟩,
    ⟨2595, 2148, none, none⟩,
    ⟨2597, 1129, none, none⟩,
    ⟨2599, 2150, none, none⟩,
    ⟨2607, 2025, none, none⟩,
    ⟨2621, 1139, none, none⟩,
    ⟨2622, 1139, none, none⟩,
    ⟨2623, 2032, none, none⟩,
    ⟨2624, 2032, none, none⟩,
    ⟨2646, 1150, none, none⟩,
    ⟨2648, 2048, none, none⟩,
    ⟨2701, 1173, none, none⟩,
    ⟨2717, 1178, none, none⟩,
    ⟨2719, 2101, none, none⟩,
    ⟨2729, 1182, none, none⟩,
    ⟨2730, 1182, none, none⟩,
    ⟨2731, 2094, none, none⟩,
    ⟨2732, 2094, none, none⟩,
    ⟨2789, 1206, none, none⟩,
    ⟨2791, 2061, none, none⟩,
    ⟨2797, 1208, none, none⟩]

private def rows13 : List NativeRow :=
  [
    ⟨2799, 2062, none, none⟩,
    ⟨2807, 2066, none, none⟩,
    ⟨2811, 1709, none, none⟩,
    ⟨2813, 1220, none, (some 0)⟩,
    ⟨2815, 1708, none, (some 0)⟩,
    ⟨2821, 1222, none, none⟩,
    ⟨2829, 1224, none, none⟩,
    ⟨2830, 1224, none, none⟩,
    ⟨2835, 1720, none, none⟩,
    ⟨2836, 1720, none, none⟩,
    ⟨2857, 1245, none, none⟩,
    ⟨2858, 1245, none, none⟩,
    ⟨2873, 1259, none, none⟩,
    ⟨2874, 1259, none, none⟩,
    ⟨2875, 1777, none, none⟩,
    ⟨2876, 1777, none, none⟩,
    ⟨2885, 1265, none, none⟩,
    ⟨2886, 1265, none, none⟩,
    ⟨2887, 1771, none, none⟩,
    ⟨2888, 1771, none, none⟩,
    ⟨2901, 1275, none, (some 1275)⟩,
    ⟨2902, 1275, none, (some 1275)⟩,
    ⟨2903, 1731, none, (some 1731)⟩,
    ⟨2904, 1731, none, (some 1731)⟩]

private def rows14 : List NativeRow :=
  [
    ⟨2907, 1732, none, none⟩,
    ⟨2908, 1732, none, none⟩,
    ⟨2913, 1282, none, none⟩,
    ⟨2914, 1282, none, none⟩,
    ⟨2915, 1754, none, none⟩,
    ⟨2916, 1754, none, none⟩,
    ⟨2929, 1296, none, none⟩,
    ⟨2933, 1297, none, (some 1297)⟩,
    ⟨2939, 1869, none, none⟩,
    ⟨2953, 1313, none, none⟩,
    ⟨2954, 1313, none, none⟩,
    ⟨2993, 1336, none, none⟩,
    ⟨2994, 1336, none, none⟩,
    ⟨2995, 1943, none, none⟩,
    ⟨2996, 1943, none, none⟩,
    ⟨3029, 1359, none, none⟩,
    ⟨3030, 1359, none, none⟩,
    ⟨3031, 1908, none, none⟩,
    ⟨3032, 1908, none, none⟩,
    ⟨3057, 1379, none, none⟩,
    ⟨3059, 1783, none, none⟩,
    ⟨3061, 1383, none, (some 0)⟩,
    ⟨3063, 1785, none, (some 0)⟩,
    ⟨3065, 1385, none, none⟩]

private def rows15 : List NativeRow :=
  [
    ⟨3067, 1786, none, none⟩,
    ⟨3073, 1390, none, none⟩,
    ⟨3074, 1390, none, none⟩,
    ⟨3075, 1808, none, none⟩,
    ⟨3076, 1808, none, none⟩,
    ⟨3083, 1793, none, none⟩,
    ⟨3084, 1793, none, none⟩,
    ⟨3089, 1408, none, none⟩,
    ⟨3090, 1408, none, none⟩,
    ⟨3093, 1409, none, (some 89)⟩,
    ⟨3094, 1409, none, (some 166)⟩,
    ⟨3109, 1413, none, none⟩,
    ⟨3110, 1413, none, none⟩,
    ⟨3111, 1854, none, none⟩,
    ⟨3112, 1854, none, none⟩,
    ⟨3153, 1448, none, none⟩,
    ⟨3154, 1448, none, none⟩,
    ⟨3173, 14, none, none⟩,
    ⟨3175, 25, none, none⟩,
    ⟨3291, 518, none, none⟩,
    ⟨3315, 648, none, none⟩,
    ⟨3316, 648, none, none⟩,
    ⟨3317, 326, none, none⟩,
    ⟨3318, 326, none, none⟩]

private def rows16 : List NativeRow :=
  [
    ⟨3459, 1476, none, none⟩,
    ⟨3460, 1476, none, none⟩,
    ⟨3467, 1477, none, none⟩,
    ⟨3468, 1477, none, none⟩,
    ⟨3489, 755, none, none⟩,
    ⟨3491, 1471, none, none⟩,
    ⟨3493, 768, none, none⟩,
    ⟨3495, 1536, none, none⟩,
    ⟨3521, 778, none, none⟩,
    ⟨3522, 778, none, none⟩,
    ⟨3545, 796, none, none⟩,
    ⟨3617, 850, none, none⟩,
    ⟨3619, 1700, none, none⟩,
    ⟨3671, 1660, none, none⟩,
    ⟨3683, 1558, none, none⟩,
    ⟨3685, 903, none, none⟩,
    ⟨3687, 1563, none, none⟩,
    ⟨3689, 904, none, none⟩,
    ⟨3691, 1565, none, none⟩,
    ⟨3697, 909, none, none⟩,
    ⟨3698, 909, none, none⟩,
    ⟨3741, 944, none, none⟩,
    ⟨3743, 1606, none, none⟩,
    ⟨3765, 962, none, none⟩]

private def rows17 : List NativeRow :=
  [
    ⟨3766, 962, none, none⟩,
    ⟨3781, 973, none, none⟩,
    ⟨3809, 984, none, none⟩,
    ⟨3810, 984, none, none⟩,
    ⟨3811, 1968, none, none⟩,
    ⟨3812, 1968, none, none⟩,
    ⟨3873, 1010, none, none⟩,
    ⟨3874, 1010, none, none⟩,
    ⟨3875, 2017, none, none⟩,
    ⟨3876, 2017, none, none⟩,
    ⟨3964, 1993, none, none⟩,
    ⟨4009, 1064, none, none⟩,
    ⟨4010, 1064, none, none⟩,
    ⟨4011, 2125, none, none⟩,
    ⟨4012, 2125, none, none⟩,
    ⟨4034, 1071, none, none⟩,
    ⟨4069, 1085, none, none⟩,
    ⟨4070, 1085, none, none⟩,
    ⟨4094, 1096, none, none⟩,
    ⟨4096, 2183, none, none⟩,
    ⟨4103, 2175, none, none⟩,
    ⟨4104, 2175, none, none⟩,
    ⟨4113, 1105, none, none⟩,
    ⟨4115, 2174, none, none⟩]

private def rows18 : List NativeRow :=
  [
    ⟨4117, 1106, none, none⟩,
    ⟨4119, 2173, none, none⟩,
    ⟨4121, 1108, none, none⟩,
    ⟨4123, 2135, none, none⟩,
    ⟨4149, 1119, none, none⟩,
    ⟨4150, 1119, none, none⟩,
    ⟨4151, 2157, none, none⟩,
    ⟨4152, 2157, none, none⟩,
    ⟨4167, 2155, none, none⟩,
    ⟨4225, 1148, (some 135), none⟩,
    ⟨4227, 2050, (some 135), none⟩,
    ⟨4230, 1150, none, none⟩,
    ⟨4232, 2048, none, none⟩,
    ⟨4249, 1159, none, none⟩,
    ⟨4251, 2039, none, none⟩,
    ⟨4257, 1162, none, none⟩,
    ⟨4259, 2081, none, none⟩,
    ⟨4285, 1173, none, none⟩,
    ⟨4286, 1173, none, none⟩,
    ⟨4313, 1182, none, none⟩,
    ⟨4315, 2094, none, none⟩,
    ⟨4316, 2094, none, none⟩,
    ⟨4391, 2066, none, none⟩,
    ⟨4413, 1224, none, none⟩]

private def rows19 : List NativeRow :=
  [
    ⟨4414, 1224, none, none⟩,
    ⟨4419, 1720, none, none⟩,
    ⟨4420, 1720, none, none⟩,
    ⟨4421, 1239, none, none⟩,
    ⟨4433, 1242, none, none⟩,
    ⟨4435, 1755, none, none⟩,
    ⟨4437, 1243, none, (some 0)⟩,
    ⟨4439, 1757, none, (some 0)⟩,
    ⟨4441, 1245, none, none⟩,
    ⟨4442, 1245, none, none⟩,
    ⟨4457, 1259, none, none⟩,
    ⟨4458, 1259, none, none⟩,
    ⟨4459, 1777, none, none⟩,
    ⟨4460, 1777, none, none⟩,
    ⟨4469, 1265, none, none⟩,
    ⟨4470, 1265, none, none⟩,
    ⟨4471, 1771, none, none⟩,
    ⟨4472, 1771, none, none⟩,
    ⟨4485, 1275, none, (some 1275)⟩,
    ⟨4486, 1275, none, (some 1275)⟩,
    ⟨4487, 1731, none, (some 1731)⟩,
    ⟨4488, 1731, none, (some 1731)⟩,
    ⟨4491, 1732, none, none⟩,
    ⟨4492, 1732, none, none⟩]

private def rows20 : List NativeRow :=
  [
    ⟨4497, 1282, none, none⟩,
    ⟨4498, 1282, none, none⟩,
    ⟨4499, 1754, none, none⟩,
    ⟨4500, 1754, none, none⟩,
    ⟨4513, 1296, none, none⟩,
    ⟨4517, 1297, none, (some 1297)⟩,
    ⟨4537, 1313, none, none⟩,
    ⟨4538, 1313, none, none⟩,
    ⟨4577, 1336, none, none⟩,
    ⟨4578, 1336, none, none⟩,
    ⟨4579, 1943, none, none⟩,
    ⟨4580, 1943, none, none⟩,
    ⟨4613, 1359, none, none⟩,
    ⟨4614, 1359, none, none⟩,
    ⟨4621, 1374, none, none⟩,
    ⟨4623, 1902, none, none⟩,
    ⟨4657, 1390, none, none⟩,
    ⟨4658, 1390, none, none⟩,
    ⟨4659, 1808, none, none⟩,
    ⟨4660, 1808, none, none⟩,
    ⟨4668, 1793, none, none⟩,
    ⟨4674, 1408, none, none⟩,
    ⟨4677, 1409, none, (some 135)⟩,
    ⟨4678, 1409, none, (some 189)⟩]

private def rows21 : List NativeRow :=
  [
    ⟨4693, 1413, none, none⟩,
    ⟨4694, 1413, none, none⟩,
    ⟨4695, 1854, none, none⟩,
    ⟨4696, 1854, none, none⟩,
    ⟨4701, 1428, none, none⟩,
    ⟨4703, 1848, none, none⟩,
    ⟨4715, 1809, none, none⟩,
    ⟨4717, 1432, none, (some 0)⟩,
    ⟨4719, 1811, none, (some 0)⟩,
    ⟨4737, 1448, none, none⟩,
    ⟨4738, 1448, none, none⟩]

/-- Projection of the 515 rows of mark 19 in the signed 59,984-row native bank. -/
def rows : List NativeRow :=
  [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, rows21].flatten

theorem number_of_rows : rows.length = 515 := by decide

theorem only_1708 : (rows.filter fun r => r.sum112 == 1708) = [⟨2815,1708,none,some 0⟩] := by decide
theorem only_1148 : (rows.filter fun r => r.sum112 == 1148) = [⟨4225,1148,some 135,none⟩] := by decide

/-- A signed assignment agrees with a compulsory native row on every entry that
either of the two marked incidence proofs reads. -/
def Realizes (D : Nat → Nat) : Prop :=
  ∃ r ∈ rows, D 112 = r.sum112 ∧
    (∀ t, r.sum1040 = some t → D 1040 = t) ∧
    (∀ t, r.sum1409 = some t → D 1409 = t)

theorem excluded_native_totals (D : Nat → Nat) (model : Realizes D)
    (shortLineConflict : ¬ (D 112 = 1708 ∧ D 1409 = 0))
    (longLineConflict : ¬ (D 112 = 1148 ∧ D 1040 = 135)) :
    D 112 ≠ 1708 ∧ D 112 ≠ 1148 := by
  obtain ⟨r,mem,at112,at1040,at1409⟩ := model
  constructor
  · intro signed
    have v : r.sum112 = 1708 := at112.symm.trans signed
    have keep : r ∈ rows.filter (fun r => r.sum112 == 1708) :=
      List.mem_filter.mpr ⟨mem, by simp [v]⟩
    rw [only_1708] at keep
    have eq : r = ⟨2815,1708,none,some 0⟩ := by simpa using keep
    exact shortLineConflict ⟨signed, at1409 0 (by rw [eq])⟩
  · intro signed
    have v : r.sum112 = 1148 := at112.symm.trans signed
    have keep : r ∈ rows.filter (fun r => r.sum112 == 1148) :=
      List.mem_filter.mpr ⟨mem, by simp [v]⟩
    rw [only_1148] at keep
    have eq : r = ⟨4225,1148,some 135,none⟩ := by simpa using keep
    exact longLineConflict ⟨signed, at1040 135 (by rw [eq])⟩

end Native19Catalogue

#print axioms Native19Catalogue.number_of_rows
#print axioms Native19Catalogue.only_1708
#print axioms Native19Catalogue.only_1148
#print axioms Native19Catalogue.excluded_native_totals
