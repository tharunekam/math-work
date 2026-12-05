prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace DisjointFourPlanes

def discriminant (n : Nat) : Nat := 12*n^3 + 34*n^2 + 30*n + 9

/-- Check a supplied square-root bracket for each consecutive cubic value.
Every positive result lies strictly between two consecutive integer squares. -/
def checked : Nat → List Nat → Bool
  | _, [] => true
  | n, b :: bs =>
    decide (b*b < discriminant n) && decide (discriminant n < (b+1)*(b+1)) &&
      checked (n+1) bs

theorem nonsquare005 : checked 5 [50, 63, 77, 92, 108, 125, 142, 161, 180, 200, 220, 241, 263, 285, 308, 331, 356, 380, 405, 431] = true := rfl
theorem nonsquare025 : checked 25 [457, 484, 511, 539, 567, 596, 625, 654, 685, 715, 746, 777, 809, 841, 874, 907, 940, 974, 1009, 1043] = true := rfl
theorem nonsquare045 : checked 45 [1078, 1114, 1149, 1186, 1222, 1259, 1296, 1334, 1372, 1410, 1449, 1488, 1527, 1567, 1607, 1648, 1688, 1729, 1771, 1812] = true := rfl
theorem nonsquare065 : checked 65 [1855, 1897, 1940, 1983, 2026, 2069, 2113, 2158, 2202, 2247, 2292, 2338, 2383, 2429, 2476, 2522, 2569, 2616, 2664, 2711] = true := rfl
theorem nonsquare085 : checked 85 [2760, 2808, 2856, 2905, 2954, 3004, 3054, 3103, 3154, 3204, 3255, 3306, 3357, 3409, 3461, 3513, 3565, 3618, 3671, 3724] = true := rfl
theorem nonsquare105 : checked 105 [3777, 3831, 3884, 3939, 3993, 4048, 4102, 4158, 4213, 4268, 4324, 4380, 4437, 4493, 4550, 4607, 4664, 4722, 4780, 4837] = true := rfl
theorem nonsquare125 : checked 125 [4896, 4954, 5013, 5072, 5131, 5190, 5250, 5309, 5370, 5430, 5490, 5551, 5612, 5673, 5734, 5796, 5858, 5920, 5982, 6044] = true := rfl
theorem nonsquare145 : checked 145 [6107, 6170, 6233, 6296, 6360, 6424, 6488, 6552, 6616, 6681, 6745, 6810, 6876, 6941, 7007, 7072, 7139, 7205, 7271, 7338] = true := rfl
theorem nonsquare165 : checked 165 [7405, 7472, 7539, 7606, 7674, 7742, 7810, 7878, 7947, 8015, 8084, 8153, 8222, 8292, 8361, 8431, 8501, 8571, 8642, 8712] = true := rfl
theorem nonsquare185 : checked 185 [8783, 8854, 8925, 8996, 9068, 9140, 9211, 9284, 9356, 9428, 9501, 9574, 9647, 9720, 9793, 9867, 9941, 10015, 10089, 10163] = true := rfl
theorem nonsquare205 : checked 205 [10237, 10312, 10387, 10462, 10537, 10613, 10688, 10764, 10840, 10916, 10992, 11069, 11145, 11222, 11299, 11376, 11453, 11531, 11609, 11686] = true := rfl
theorem nonsquare225 : checked 225 [11765, 11843, 11921, 12000, 12078, 12157, 12236, 12315, 12395, 12474, 12554, 12634, 12714, 12794, 12875, 12955, 13036, 13117, 13198, 13279] = true := rfl
theorem nonsquare245 : checked 245 [13361, 13442, 13524, 13606, 13688, 13770, 13853, 13935, 14018, 14101, 14184, 14267, 14350, 14434, 14518, 14601, 14686, 14770, 14854, 14939] = true := rfl
theorem nonsquare265 : checked 265 [15023, 15108, 15193, 15278, 15363, 15449, 15534, 15620, 15706, 15792, 15878, 15965, 16051, 16138, 16225, 16312, 16399, 16487, 16574, 16662] = true := rfl
theorem nonsquare285 : checked 285 [16749, 16837, 16925, 17014, 17102, 17191, 17279, 17368, 17457, 17546, 17636, 17725, 17815, 17905, 17994, 18085, 18175, 18265, 18356, 18446] = true := rfl
theorem nonsquare305 : checked 305 [18537, 18628, 18719, 18810, 18902, 18993, 19085, 19177, 19269, 19361, 19453, 19546, 19638, 19731, 19824, 19917, 20010, 20103, 20197, 20291] = true := rfl
theorem nonsquare325 : checked 325 [20384, 20478, 20572, 20666, 20761, 20855, 20950, 21044, 21139, 21234, 21330, 21425, 21520, 21616, 21712, 21807, 21904, 22000, 22096, 22192] = true := rfl
theorem nonsquare345 : checked 345 [22289, 22386, 22483, 22580, 22677, 22774, 22871, 22969, 23067, 23164, 23262, 23360, 23459, 23557, 23656, 23754, 23853, 23952, 24051, 24150] = true := rfl
theorem nonsquare365 : checked 365 [24250, 24349, 24449, 24548, 24648, 24748, 24848, 24949, 25049, 25150, 25250, 25351, 25452, 25553, 25654, 25756, 25857, 25959, 26061, 26162] = true := rfl
theorem nonsquare385 : checked 385 [26265, 26367, 26469, 26571, 26674, 26777, 26879, 26982, 27085, 27189, 27292, 27395, 27499, 27603, 27707, 27811, 27915, 28019, 28123, 28228] = true := rfl
theorem nonsquare405 : checked 405 [28332, 28437, 28542, 28647, 28752, 28857, 28963, 29068, 29174, 29280, 29386, 29492, 29598, 29704, 29811, 29917, 30024, 30131, 30238, 30345] = true := rfl
theorem nonsquare425 : checked 425 [30452, 30559, 30667, 30774, 30882, 30990, 31097, 31206, 31314, 31422, 31530, 31639, 31748, 31856, 31965, 32074, 32184, 32293, 32402, 32512] = true := rfl
theorem nonsquare445 : checked 445 [32622, 32731, 32841, 32951, 33061, 33172, 33282, 33393, 33503, 33614, 33725, 33836, 33947, 34058, 34170, 34281, 34393, 34505, 34616, 34728] = true := rfl
theorem nonsquare465 : checked 465 [34841, 34953, 35065, 35178, 35290, 35403, 35516, 35629, 35742, 35855, 35968, 36082, 36195, 36309, 36423, 36536, 36651, 36765, 36879, 36993] = true := rfl
theorem nonsquare485 : checked 485 [37108, 37222, 37337, 37452, 37567, 37682, 37797, 37912] = true := rfl

end DisjointFourPlanes

#print axioms DisjointFourPlanes.nonsquare005
#print axioms DisjointFourPlanes.nonsquare025
#print axioms DisjointFourPlanes.nonsquare045
#print axioms DisjointFourPlanes.nonsquare065
#print axioms DisjointFourPlanes.nonsquare085
#print axioms DisjointFourPlanes.nonsquare105
#print axioms DisjointFourPlanes.nonsquare125
#print axioms DisjointFourPlanes.nonsquare145
#print axioms DisjointFourPlanes.nonsquare165
#print axioms DisjointFourPlanes.nonsquare185
#print axioms DisjointFourPlanes.nonsquare205
#print axioms DisjointFourPlanes.nonsquare225
#print axioms DisjointFourPlanes.nonsquare245
#print axioms DisjointFourPlanes.nonsquare265
#print axioms DisjointFourPlanes.nonsquare285
#print axioms DisjointFourPlanes.nonsquare305
#print axioms DisjointFourPlanes.nonsquare325
#print axioms DisjointFourPlanes.nonsquare345
#print axioms DisjointFourPlanes.nonsquare365
#print axioms DisjointFourPlanes.nonsquare385
#print axioms DisjointFourPlanes.nonsquare405
#print axioms DisjointFourPlanes.nonsquare425
#print axioms DisjointFourPlanes.nonsquare445
#print axioms DisjointFourPlanes.nonsquare465
#print axioms DisjointFourPlanes.nonsquare485
