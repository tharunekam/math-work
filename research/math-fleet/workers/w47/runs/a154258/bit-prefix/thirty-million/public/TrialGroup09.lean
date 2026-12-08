module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial9 : List Nat := [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]
theorem trial_eq9 : divisorPage 9 = trial9 := by decide +kernel
def trial10 : List Nat := [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]
theorem trial_eq10 : divisorPage 10 = trial10 := by decide +kernel
def trial11 : List Nat := [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
theorem trial_eq11 : divisorPage 11 = trial11 := by decide +kernel
end A154258.SegmentedPrimeCover
