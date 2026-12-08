import Rank12RequiredPair

namespace OMA.Erdos142P21.SuffixTwelve
open FourTermInterval
open Erdos142Interval90.PhysicalDecision
open SuffixThirteen (Cut Avoid)

structure SingletonRow where
  suffixMask : Nat
  bad : Nat
  tree : Cut

def complement22 (bad : Nat) : Nat := (2^22 - 1) ^^^ ((2^22 - 1) &&& bad)

def singletonCheck (r : SingletonRow) : Bool :=
  cutCheck 9 (r.suffixMask <<< 22) (complement22 r.bad) r.tree

theorem complement22_bits {i bad : Nat} (h : (complement22 bad).testBit i = true) :
    i < 22 ∧ bad.testBit i = false := by
  have logic (a b : Bool) : Bool.xor a (a && b) = true → a = true ∧ b = false := by
    cases a <;> cases b <;> decide
  have spec := logic (decide (i < 22)) (bad.testBit i) (by
    simpa only [complement22, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one] using h)
  exact ⟨of_decide_eq_true spec.1, spec.2⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows00 : List SingletonRow := [
  ⟨374967, 392703, (.split 14 (.split 15 (.split 13 (.split 18 (.split 0 (.split 1 (.split 5 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 10 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 6 .leaf .leaf)) (.split 4 (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf (.split 10 .leaf .leaf)))) (.split 6 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf))))) (.split 2 (.split 3 .leaf (.split 4 .leaf .leaf)) (.split 3 (.split 8 .leaf .leaf) (.split 8 .leaf .leaf)))) (.split 5 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 10 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 10 .leaf .leaf)) (.split 6 .leaf (.split 11 .leaf .leaf)))) (.split 3 (.split 2 .leaf (.split 8 .leaf .leaf)) (.split 4 .leaf .leaf)))) (.split 16 (.split 1 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf .leaf))) (.split 4 (.split 3 .leaf (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf .leaf)))) (.split 3 .leaf .leaf))) (.split 2 (.split 3 .leaf (.split 5 .leaf .leaf)) (.split 4 .leaf .leaf))) (.split 1 (.split 4 .leaf .leaf) (.split 2 .leaf .leaf)))) (.split 12 (.split 0 (.split 5 (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf .leaf))) (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf .leaf)))) (.split 16 (.split 1 .leaf (.split 2 .leaf .leaf)) .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 8 .leaf .leaf)))) (.split 18 (.split 0 (.split 1 (.split 5 (.split 4 .leaf (.split 10 .leaf .leaf)) (.split 4 .leaf (.split 7 .leaf .leaf))) (.split 5 (.split 4 .leaf (.split 10 .leaf .leaf)) (.split 4 .leaf (.split 7 .leaf .leaf)))) (.split 16 (.split 1 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 4 .leaf (.split 7 .leaf .leaf))) (.split 10 .leaf .leaf))) (.split 12 (.split 0 .leaf .leaf) .leaf))) (.split 13 (.split 18 (.split 0 (.split 1 (.split 5 .leaf .leaf) (.split 5 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) .leaf)) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 18 (.split 0 (.split 1 .leaf .leaf) (.split 5 .leaf .leaf)) (.split 0 .leaf .leaf)))) (.split 15 (.split 0 (.split 3 (.split 5 (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf (.split 10 .leaf .leaf)))) (.split 8 .leaf .leaf)) (.split 5 (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf (.split 10 .leaf .leaf)))) (.split 8 .leaf .leaf))) (.split 16 (.split 3 (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf .leaf))) (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf .leaf)))) (.split 3 .leaf .leaf))) (.split 13 (.split 0 (.split 5 .leaf .leaf) (.split 5 .leaf .leaf)) .leaf)))⟩,
  ⟨377783, 7935, (.split 0 (.split 1 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 6 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 7 .leaf .leaf)) (.split 6 .leaf (.split 9 .leaf .leaf))))) (.split 2 (.split 3 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 5 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 4 .leaf .leaf))) (.split 3 (.split 4 (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf (.split 9 .leaf .leaf)))) (.split 7 (.split 5 .leaf (.split 6 .leaf (.split 9 .leaf (.split 10 .leaf (.split 11 .leaf .leaf))))) (.split 5 .leaf .leaf))) (.split 5 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 6 .leaf (.split 9 .leaf .leaf)))))) (.split 1 (.split 2 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 4 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 3 .leaf .leaf))) (.split 2 (.split 3 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 5 (.split 6 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf (.split 9 .leaf .leaf)))) (.split 7 .leaf .leaf)))))⟩,
  ⟨379799, 7711, (.split 0 .leaf .leaf)⟩,
  ⟨443319, 155519, (.split 17 (.split 14 (.split 0 (.split 1 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 6 .leaf .leaf)) (.split 4 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 6 .leaf .leaf)))) (.split 2 (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 6 .leaf (.split 8 .leaf .leaf)))) (.split 4 (.split 5 .leaf (.split 6 .leaf (.split 9 .leaf .leaf))) (.split 5 (.split 6 .leaf (.split 8 .leaf .leaf)) (.split 8 .leaf (.split 9 .leaf (.split 10 .leaf .leaf)))))) (.split 3 (.split 4 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 6 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 5 .leaf (.split 9 .leaf (.split 10 .leaf (.split 11 .leaf .leaf)))))) (.split 5 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 8 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 6 .leaf (.split 12 .leaf .leaf))))))) (.split 1 (.split 2 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 4 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 3 .leaf .leaf))) (.split 2 (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 6 .leaf (.split 8 .leaf .leaf)))) (.split 6 (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf (.split 9 .leaf (.split 10 .leaf .leaf))))) (.split 4 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 5 .leaf (.split 8 .leaf .leaf)))))) (.split 0 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf .leaf)))) (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 8 .leaf (.split 10 .leaf .leaf))))) (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf .leaf)))) (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 8 .leaf (.split 9 .leaf (.split 10 .leaf .leaf)))))))) (.split 14 (.split 0 (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf .leaf))) (.split 1 (.split 2 .leaf (.split 4 .leaf .leaf)) (.split 2 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 4 .leaf .leaf)))) (.split 0 .leaf (.split 2 .leaf (.split 3 .leaf (.split 4 .leaf .leaf))))))⟩,
  ⟨450999, 30590, (.split 14 (.split 2 (.split 1 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 9 .leaf .leaf))) (.split 4 (.split 5 .leaf (.split 9 .leaf .leaf)) (.split 5 (.split 6 .leaf (.split 8 .leaf .leaf)) (.split 9 .leaf .leaf))))) (.split 1 (.split 3 .leaf (.split 4 .leaf .leaf)) (.split 3 (.split 4 .leaf (.split 6 .leaf .leaf)) (.split 5 .leaf (.split 6 .leaf (.split 9 .leaf .leaf)))))) (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf (.split 10 .leaf .leaf))))) (.split 3 .leaf (.split 4 .leaf .leaf))))⟩,
  ⟨451479, 17429, .leaf⟩,
  ⟨452375, 131115, .leaf⟩,
  ⟨476087, 68797, (.split 5 .leaf .leaf)⟩,
  ⟨476983, 2212, .leaf⟩,
  ⟨476987, 72639, (.split 16 (.split 2 (.split 0 (.split 1 .leaf (.split 3 .leaf (.split 5 .leaf .leaf))) (.split 1 (.split 3 .leaf (.split 4 .leaf (.split 8 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 8 .leaf .leaf)) (.split 5 (.split 4 .leaf (.split 8 .leaf .leaf)) (.split 4 .leaf (.split 8 .leaf .leaf)))))) (.split 0 (.split 1 .leaf (.split 3 .leaf .leaf)) (.split 1 (.split 3 .leaf (.split 4 .leaf .leaf)) (.split 4 .leaf (.split 5 .leaf (.split 8 .leaf .leaf)))))) (.split 2 (.split 0 .leaf (.split 1 .leaf (.split 3 .leaf (.split 4 .leaf (.split 8 .leaf .leaf))))) (.split 0 .leaf (.split 1 .leaf .leaf))))⟩,
  ⟨478775, 7438, .leaf⟩,
  ⟨478779, 85951, (.split 14 (.split 0 (.split 5 (.split 1 (.split 2 .leaf (.split 9 .leaf .leaf)) (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 10 .leaf .leaf))) (.split 3 (.split 9 .leaf .leaf) (.split 9 .leaf .leaf)))) (.split 1 (.split 2 .leaf (.split 3 .leaf .leaf)) (.split 3 (.split 2 .leaf (.split 8 .leaf .leaf)) (.split 2 .leaf .leaf)))) (.split 5 (.split 1 (.split 2 .leaf (.split 9 .leaf .leaf)) (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 10 .leaf .leaf))) (.split 9 .leaf .leaf))) (.split 1 (.split 2 .leaf (.split 3 .leaf .leaf)) (.split 3 (.split 2 .leaf (.split 4 .leaf (.split 7 .leaf .leaf))) .leaf)))) (.split 0 .leaf .leaf))⟩,
  ⟨478877, 1423, .leaf⟩,
  ⟨483767, 596140, .leaf⟩,
  ⟨484247, 527494, .leaf⟩,
  ⟨484663, 526502, .leaf⟩,
  ⟨485143, 527491, .leaf⟩,
  ⟨485559, 7214, .leaf⟩,
  ⟨485613, 67453, (.split 16 (.split 0 .leaf (.split 2 .leaf (.split 4 .leaf .leaf))) .leaf)⟩,
  ⟨486455, 2086, .leaf⟩]

theorem ok_rows00 : rows00.all singletonCheck = true := by decide +kernel

def rows01 : List SingletonRow := [
  ⟨486459, 51759, (.split 14 .leaf .leaf)⟩,
  ⟨486935, 1039, .leaf⟩,
  ⟨486939, 16431, .leaf⟩,
  ⟨486941, 47, .leaf⟩,
  ⟨644007, 5713, .leaf⟩,
  ⟨711771, 1054687, (.split 12 (.split 0 (.split 1 (.split 2 .leaf (.split 3 .leaf (.split 4 .leaf (.split 6 .leaf .leaf)))) (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 7 .leaf .leaf))) (.split 3 (.split 4 .leaf (.split 6 .leaf .leaf)) (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf .leaf)))))) (.split 1 (.split 2 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 4 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 3 .leaf (.split 7 .leaf (.split 8 .leaf (.split 9 .leaf .leaf)))))) (.split 2 (.split 3 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 6 (.split 4 .leaf (.split 7 .leaf .leaf)) (.split 4 .leaf (.split 10 .leaf .leaf)))) (.split 4 (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf .leaf))) (.split 7 .leaf .leaf))))) (.split 0 .leaf (.split 4 .leaf .leaf)))⟩,
  ⟨742247, 15055, (.split 12 (.split 0 .leaf (.split 1 .leaf (.split 2 .leaf .leaf))) .leaf)⟩,
  ⟨747757, 1059287, (.split 11 (.split 2 .leaf .leaf) .leaf)⟩,
  ⟨749927, 6292, .leaf⟩,
  ⟨749933, 10446, .leaf⟩,
  ⟨749934, 18662, .leaf⟩,
  ⟨750407, 1055431, (.split 12 .leaf .leaf)⟩,
  ⟨754615, 13696, .leaf⟩,
  ⟨755566, 3073, .leaf⟩,
  ⟨756539, 1054488, .leaf⟩,
  ⟨760619, 12675, .leaf⟩,
  ⟨847127, 135431, .leaf⟩,
  ⟨871837, 4615, .leaf⟩,
  ⟨878829, 1396359, (.split 18 (.split 11 (.split 16 .leaf .leaf) .leaf) .leaf)⟩,
  ⟨885687, 1064, .leaf⟩]

theorem ok_rows01 : rows01.all singletonCheck = true := by decide +kernel

def rows02 : List SingletonRow := [
  ⟨886638, 32768, .leaf⟩,
  ⟨893877, 512, .leaf⟩,
  ⟨899131, 106582, .leaf⟩,
  ⟨901559, 135786, .leaf⟩,
  ⟨901595, 131199, .leaf⟩,
  ⟨901991, 2656, .leaf⟩,
  ⟨901998, 3808, .leaf⟩,
  ⟨902055, 512, .leaf⟩,
  ⟨902557, 2230245, (.split 17 (.split 0 .leaf (.split 2 .leaf (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf .leaf))))) .leaf)⟩,
  ⟨904471, 135687, .leaf⟩,
  ⟨904475, 517, .leaf⟩,
  ⟨904477, 2097669, .leaf⟩,
  ⟨941111, 22, .leaf⟩,
  ⟨941241, 1100, .leaf⟩,
  ⟨943415, 279, .leaf⟩,
  ⟨944365, 52, .leaf⟩,
  ⟨945207, 278, .leaf⟩,
  ⟨945325, 1049884, .leaf⟩,
  ⟨947255, 87, .leaf⟩,
  ⟨947259, 84, .leaf⟩]

theorem ok_rows02 : rows02.all singletonCheck = true := by decide +kernel

def rows03 : List SingletonRow := [
  ⟨951223, 154479, (.split 17 (.split 14 (.split 0 (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf (.split 5 .leaf (.split 8 .leaf .leaf))))) (.split 1 (.split 2 .leaf (.split 3 .leaf (.split 6 .leaf .leaf))) (.split 2 (.split 3 .leaf (.split 6 .leaf .leaf)) (.split 5 .leaf (.split 8 .leaf .leaf))))) (.split 0 .leaf (.split 2 .leaf (.split 3 .leaf (.split 5 .leaf (.split 8 .leaf .leaf)))))) (.split 14 .leaf .leaf))⟩,
  ⟨952174, 142338, .leaf⟩,
  ⟨953147, 8174, (.split 1 (.split 2 (.split 3 .leaf (.split 5 .leaf (.split 7 .leaf .leaf))) (.split 3 (.split 5 .leaf (.split 8 .leaf .leaf)) (.split 5 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 7 (.split 8 .leaf .leaf) (.split 8 .leaf .leaf))))) (.split 2 (.split 3 (.split 5 .leaf (.split 6 .leaf (.split 7 .leaf .leaf))) (.split 5 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 6 .leaf (.split 9 .leaf .leaf)))) (.split 3 (.split 5 (.split 6 .leaf (.split 7 .leaf (.split 8 .leaf .leaf))) (.split 8 (.split 6 .leaf (.split 7 .leaf (.split 9 .leaf .leaf))) (.split 6 .leaf .leaf))) (.split 5 (.split 6 (.split 7 .leaf (.split 8 .leaf (.split 9 .leaf .leaf))) (.split 9 (.split 7 .leaf (.split 8 .leaf (.split 10 .leaf .leaf))) (.split 7 .leaf .leaf))) (.split 8 (.split 6 .leaf (.split 9 .leaf .leaf)) (.split 6 .leaf (.split 12 .leaf .leaf)))))))⟩,
  ⟨953974, 131345, .leaf⟩,
  ⟨957558, 134487, (.split 6 .leaf .leaf)⟩,
  ⟨967095, 21064, .leaf⟩,
  ⟨967131, 18503, .leaf⟩,
  ⟨967534, 272, .leaf⟩,
  ⟨968093, 132965, .leaf⟩,
  ⟨969326, 1052928, .leaf⟩,
  ⟨971226, 2113, .leaf⟩,
  ⟨972859, 262730, .leaf⟩,
  ⟨972910, 4104, .leaf⟩,
  ⟨972918, 1032, .leaf⟩,
  ⟨973847, 4887, .leaf⟩,
  ⟨973853, 350, .leaf⟩,
  ⟨1161399, 16424, .leaf⟩,
  ⟨1168055, 16743, .leaf⟩,
  ⟨1169591, 131083, .leaf⟩,
  ⟨1169975, 3, .leaf⟩]

theorem ok_rows03 : rows03.all singletonCheck = true := by decide +kernel

def rows04 : List SingletonRow := [
  ⟨1169979, 131162, .leaf⟩,
  ⟨1170071, 3, .leaf⟩,
  ⟨1237467, 31355, (.split 14 (.split 13 (.split 0 .leaf (.split 1 .leaf (.split 3 .leaf (.split 6 .leaf .leaf)))) .leaf) .leaf)⟩,
  ⟨1237915, 30843, (.split 13 (.split 14 .leaf .leaf) .leaf)⟩,
  ⟨1238475, 8779, .leaf⟩,
  ⟨1238811, 155651, .leaf⟩,
  ⟨1256763, 73776, .leaf⟩,
  ⟨1263419, 8192, .leaf⟩,
  ⟨1270235, 2106, .leaf⟩,
  ⟨1270683, 524459, .leaf⟩,
  ⟨1280827, 842, .leaf⟩,
  ⟨1286583, 329, .leaf⟩,
  ⟨1286619, 136, .leaf⟩,
  ⟨1287067, 2097321, .leaf⟩,
  ⟨1287069, 33056, .leaf⟩,
  ⟨1287963, 129, .leaf⟩,
  ⟨1288014, 8352, .leaf⟩,
  ⟨1355207, 3754, .leaf⟩,
  ⟨1358007, 29871, (.split 1 (.split 13 .leaf .leaf) .leaf)⟩,
  ⟨1366199, 8199, .leaf⟩]

theorem ok_rows04 : rows04.all singletonCheck = true := by decide +kernel

def rows05 : List SingletonRow := [
  ⟨1370295, 271111, .leaf⟩,
  ⟨1370579, 1833, .leaf⟩,
  ⟨1390775, 16546, .leaf⟩,
  ⟨1409975, 40, .leaf⟩,
  ⟨1411899, 131842, .leaf⟩,
  ⟨1418165, 2675, .leaf⟩,
  ⟨1419447, 1162, .leaf⟩,
  ⟨1421495, 16424, .leaf⟩,
  ⟨1423511, 16417, .leaf⟩,
  ⟨1423527, 16422, .leaf⟩,
  ⟨1453293, 261, .leaf⟩,
  ⟨1463867, 3, .leaf⟩,
  ⟨1471543, 540676, .leaf⟩,
  ⟨1475511, 20754, .leaf⟩,
  ⟨1477435, 2835, .leaf⟩,
  ⟨1483191, 538092, (.split 2 (.split 3 .leaf (.split 5 .leaf (.split 12 .leaf .leaf))) (.split 3 .leaf (.split 5 .leaf (.split 12 .leaf .leaf))))⟩,
  ⟨1495514, 260, .leaf⟩,
  ⟨1499319, 1316, .leaf⟩,
  ⟨1499373, 25604, .leaf⟩,
  ⟨1499571, 2106734, (.split 13 .leaf .leaf)⟩]

theorem ok_rows05 : rows05.all singletonCheck = true := by decide +kernel

def rows06 : List SingletonRow := [
  ⟨1499862, 24631, .leaf⟩,
  ⟨1500814, 2109450, .leaf⟩,
  ⟨1508279, 6656, .leaf⟩,
  ⟨1509230, 10752, .leaf⟩,
  ⟨1510203, 66306, .leaf⟩,
  ⟨1510295, 67616, .leaf⟩,
  ⟨1510299, 65568, .leaf⟩,
  ⟨1510301, 65568, .leaf⟩,
  ⟨1510637, 1837, .leaf⟩,
  ⟨1510813, 132357, .leaf⟩,
  ⟨1510841, 0, .leaf⟩,
  ⟨1510861, 134957, (.split 0 .leaf .leaf)⟩,
  ⟨1511069, 2058, .leaf⟩,
  ⟨1511132, 4096, .leaf⟩,
  ⟨1514039, 298, .leaf⟩,
  ⟨1514043, 42, .leaf⟩,
  ⟨1514139, 35, .leaf⟩,
  ⟨1516439, 526464, .leaf⟩,
  ⟨1517751, 2082, .leaf⟩,
  ⟨1517805, 135573, .leaf⟩]

theorem ok_rows06 : rows06.all singletonCheck = true := by decide +kernel

def rows07 : List SingletonRow := [
  ⟨1518701, 261, .leaf⟩,
  ⟨1519133, 2099226, .leaf⟩,
  ⟨1520283, 524331, .leaf⟩,
  ⟨1520758, 46, .leaf⟩,
  ⟨1521719, 42, .leaf⟩,
  ⟨1521723, 42, .leaf⟩,
  ⟨1521819, 35, .leaf⟩,
  ⟨1521843, 34, .leaf⟩,
  ⟨1521849, 162, .leaf⟩,
  ⟨1522199, 43, .leaf⟩,
  ⟨1522203, 43, .leaf⟩,
  ⟨1522205, 171, .leaf⟩,
  ⟨1620331, 4315, .leaf⟩,
  ⟨1633611, 131, .leaf⟩,
  ⟨1645805, 263682, .leaf⟩,
  ⟨1652973, 268310, .leaf⟩,
  ⟨1659623, 146, .leaf⟩,
  ⟨1661111, 16391, .leaf⟩,
  ⟨1661165, 265746, .leaf⟩,
  ⟨1665261, 264192, .leaf⟩]

theorem ok_rows07 : rows07.all singletonCheck = true := by decide +kernel

def rows08 : List SingletonRow := [
  ⟨1665497, 2107, .leaf⟩,
  ⟨1667309, 264318, .leaf⟩,
  ⟨1667813, 264224, .leaf⟩,
  ⟨1674043, 6386, .leaf⟩,
  ⟨1688295, 341, .leaf⟩,
  ⟨1689035, 2097281, .leaf⟩,
  ⟨1694251, 3, .leaf⟩,
  ⟨1718635, 114, .leaf⟩,
  ⟨1719111, 531459, .leaf⟩,
  ⟨1729851, 107302, .leaf⟩,
  ⟨1733691, 107110, .leaf⟩,
  ⟨1737655, 2, .leaf⟩,
  ⟨1739579, 12640, .leaf⟩,
  ⟨1739635, 154883, .leaf⟩,
  ⟨1743415, 218371, .leaf⟩,
  ⟨1757403, 9280, .leaf⟩,
  ⟨1776749, 775, .leaf⟩,
  ⟨1787243, 1542, .leaf⟩,
  ⟨1790691, 3072, .leaf⟩,
  ⟨1802935, 278540, .leaf⟩]

theorem ok_rows08 : rows08.all singletonCheck = true := by decide +kernel

def rows09 : List SingletonRow := [
  ⟨1803123, 4352, .leaf⟩,
  ⟨1803187, 135168, .leaf⟩,
  ⟨1803677, 24, .leaf⟩,
  ⟨1804110, 1025, .leaf⟩,
  ⟨1804855, 67859, .leaf⟩,
  ⟨1805113, 66, .leaf⟩,
  ⟨1853915, 15500, .leaf⟩,
  ⟨1858727, 586, .leaf⟩,
  ⟨1858733, 270939, .leaf⟩,
  ⟨1861869, 264192, .leaf⟩,
  ⟨1864877, 8192, .leaf⟩,
  ⟨1870651, 4578, .leaf⟩,
  ⟨1876917, 514, .leaf⟩,
  ⟨1884635, 16384, .leaf⟩,
  ⟨1892589, 1188874, .leaf⟩,
  ⟨1894507, 1116224, .leaf⟩,
  ⟨1901495, 33284, .leaf⟩,
  ⟨1902446, 300551, .leaf⟩,
  ⟨1903419, 34946, .leaf⟩,
  ⟨1903515, 39040, .leaf⟩]

theorem ok_rows09 : rows09.all singletonCheck = true := by decide +kernel

def rows10 : List SingletonRow := [
  ⟨1903853, 1671, .leaf⟩,
  ⟨1904077, 2, .leaf⟩,
  ⟨1911021, 1312774, .leaf⟩,
  ⟨1915053, 264198, .leaf⟩,
  ⟨1915116, 264192, .leaf⟩,
  ⟨1915437, 264194, .leaf⟩,
  ⟨1933751, 524328, .leaf⟩,
  ⟨1934190, 32768, .leaf⟩,
  ⟨1934797, 0, .leaf⟩,
  ⟨1935927, 2323, .leaf⟩,
  ⟨1935931, 33282, .leaf⟩,
  ⟨1936171, 1, .leaf⟩,
  ⟨1943611, 41478, .leaf⟩,
  ⟨2218551, 266275, .leaf⟩,
  ⟨2284087, 263437, .leaf⟩,
  ⟨2311991, 918, .leaf⟩,
  ⟨2311995, 640, .leaf⟩,
  ⟨2313783, 22, .leaf⟩,
  ⟨2316855, 4311, .leaf⟩,
  ⟨2319671, 32896, .leaf⟩]

theorem ok_rows10 : rows10.all singletonCheck = true := by decide +kernel

def rows11 : List SingletonRow := [
  ⟨2319675, 32896, .leaf⟩,
  ⟨2327479, 13664, .leaf⟩,
  ⟨2329495, 529713, .leaf⟩,
  ⟨2339181, 1160, .leaf⟩,
  ⟨2339275, 16, .leaf⟩,
  ⟨2339931, 134, .leaf⟩,
  ⟨2403783, 1537, .leaf⟩,
  ⟨2439351, 262146, .leaf⟩,
  ⟨2444855, 130, .leaf⟩,
  ⟨2452535, 262150, .leaf⟩,
  ⟨2452539, 262150, .leaf⟩,
  ⟨2453015, 264339, .leaf⟩,
  ⟨2453019, 264210, .leaf⟩,
  ⟨2453021, 264218, .leaf⟩,
  ⟨2460567, 4113, .leaf⟩,
  ⟨2474855, 2656, .leaf⟩,
  ⟨2477341, 78, .leaf⟩,
  ⟨2477591, 36866, .leaf⟩,
  ⟨2501869, 905, .leaf⟩,
  ⟨2508599, 0, .leaf⟩]

theorem ok_rows11 : rows11.all singletonCheck = true := by decide +kernel

def rows12 : List SingletonRow := [
  ⟨2508603, 65565, .leaf⟩,
  ⟨2513463, 328903, .leaf⟩,
  ⟨2524087, 150838, (.split 17 .leaf .leaf)⟩,
  ⟨2526663, 148997, .leaf⟩,
  ⟨2526919, 257, .leaf⟩,
  ⟨2559291, 2324, .leaf⟩,
  ⟨2559417, 2324, .leaf⟩,
  ⟨2561591, 128, .leaf⟩,
  ⟨2574134, 18, .leaf⟩,
  ⟨2574138, 0, .leaf⟩,
  ⟨2681179, 16384, .leaf⟩,
  ⟨2682141, 32787, .leaf⟩,
  ⟨2708327, 4609, .leaf⟩,
  ⟨2710414, 7509, .leaf⟩,
  ⟨2716014, 320, .leaf⟩,
  ⟨2716487, 2049, .leaf⟩,
  ⟨2720695, 4352, .leaf⟩,
  ⟨2724775, 266242, .leaf⟩,
  ⟨2736999, 2624, .leaf⟩,
  ⟨2739485, 4, .leaf⟩]

theorem ok_rows12 : rows12.all singletonCheck = true := by decide +kernel

def rows13 : List SingletonRow := [
  ⟨2740587, 566, .leaf⟩,
  ⟨2740590, 541198, .leaf⟩,
  ⟨2742331, 263235, .leaf⟩,
  ⟨2778423, 66572, .leaf⟩,
  ⟨2781550, 324, .leaf⟩,
  ⟨2782263, 65607, .leaf⟩,
  ⟨2782267, 71, .leaf⟩,
  ⟨2782299, 1048900, .leaf⟩,
  ⟨2782315, 68, .leaf⟩,
  ⟨2782323, 68, .leaf⟩,
  ⟨2818999, 4096, .leaf⟩,
  ⟨2821561, 5169, .leaf⟩,
  ⟨2836269, 0, .leaf⟩,
  ⟨2836330, 5158, .leaf⟩,
  ⟨2839339, 266246, .leaf⟩,
  ⟨2839397, 2054, .leaf⟩,
  ⟨2847054, 76, .leaf⟩,
  ⟨2895085, 4190, .leaf⟩,
  ⟨2917303, 4097, .leaf⟩,
  ⟨2919283, 131072, .leaf⟩]

theorem ok_rows13 : rows13.all singletonCheck = true := by decide +kernel

def rows14 : List SingletonRow := [
  ⟨2925493, 32802, .leaf⟩,
  ⟨2926963, 18697, .leaf⟩,
  ⟨2933607, 1100352, .leaf⟩,
  ⟨2935399, 1081856, .leaf⟩,
  ⟨2943079, 1081344, .leaf⟩,
  ⟨2943083, 1081344, .leaf⟩,
  ⟨2943085, 3178496, .leaf⟩,
  ⟨2943086, 1081352, .leaf⟩,
  ⟨2954870, 4131, .leaf⟩,
  ⟨2954909, 53, .leaf⟩,
  ⟨2954933, 53, .leaf⟩,
  ⟨2966375, 2624, .leaf⟩,
  ⟨2966382, 1059793, (.split 0 .leaf (.split 4 .leaf (.split 6 .leaf (.split 13 .leaf .leaf))))⟩,
  ⟨2967341, 673, .leaf⟩,
  ⟨2982583, 1068, .leaf⟩,
  ⟨2982759, 2624, .leaf⟩,
  ⟨2983373, 4, .leaf⟩,
  ⟨2998631, 2624, .leaf⟩,
  ⟨2998635, 2656, .leaf⟩,
  ⟨2998637, 1051600, .leaf⟩]

theorem ok_rows14 : rows14.all singletonCheck = true := by decide +kernel

def rows15 : List SingletonRow := [
  ⟨2998638, 2624, .leaf⟩,
  ⟨2998643, 4611, .leaf⟩,
  ⟨2998887, 2624, .leaf⟩,
  ⟨2999079, 2627, .leaf⟩,
  ⟨2999111, 2624, .leaf⟩,
  ⟨2999139, 2099808, .leaf⟩,
  ⟨2999141, 2624, .leaf⟩,
  ⟨2999142, 2624, .leaf⟩,
  ⟨3017179, 18753, .leaf⟩,
  ⟨3017629, 104308, (.split 15 (.split 2 .leaf (.split 4 .leaf (.split 6 .leaf .leaf))) .leaf)⟩,
  ⟨3018183, 7169, .leaf⟩,
  ⟨3018187, 2373, .leaf⟩,
  ⟨3021682, 0, .leaf⟩,
  ⟨3032375, 41217, .leaf⟩,
  ⟨3032379, 106755, .leaf⟩,
  ⟨3036215, 8197, .leaf⟩,
  ⟨3231287, 278838, .leaf⟩,
  ⟨3239453, 264194, .leaf⟩,
  ⟨3252663, 0, .leaf⟩,
  ⟨3252699, 9248, .leaf⟩]

theorem ok_rows15 : rows15.all singletonCheck = true := by decide +kernel

def rows16 : List SingletonRow := [
  ⟨3298871, 16773, .leaf⟩,
  ⟨3298875, 16393, .leaf⟩,
  ⟨3298931, 388, .leaf⟩,
  ⟨3310519, 30098, .leaf⟩,
  ⟨3318235, 8208, .leaf⟩,
  ⟨3319243, 8194, .leaf⟩,
  ⟨3343287, 4352, .leaf⟩,
  ⟨3348086, 388, .leaf⟩,
  ⟨3375579, 1152, .leaf⟩,
  ⟨3376587, 1156, .leaf⟩,
  ⟨3376590, 552, .leaf⟩,
  ⟨3436061, 280578, .leaf⟩,
  ⟨3438222, 1050630, .leaf⟩,
  ⟨3449271, 16552, .leaf⟩,
  ⟨3457907, 4416, .leaf⟩,
  ⟨3474359, 65568, .leaf⟩,
  ⟨3476921, 32768, .leaf⟩,
  ⟨3477149, 264194, .leaf⟩,
  ⟨3485213, 264194, .leaf⟩,
  ⟨3574107, 34, .leaf⟩]

theorem ok_rows16 : rows16.all singletonCheck = true := by decide +kernel

def rows17 : List SingletonRow := [
  ⟨3605870, 557080, .leaf⟩,
  ⟨3605965, 640, .leaf⟩,
  ⟨3607354, 48, .leaf⟩,
  ⟨3609710, 135719, .leaf⟩,
  ⟨3610265, 17507, .leaf⟩,
  ⟨3684813, 10240, .leaf⟩,
  ⟨3703735, 25128, .leaf⟩,
  ⟨3713371, 20896, .leaf⟩,
  ⟨3717481, 1032, .leaf⟩,
  ⟨3729753, 24, .leaf⟩,
  ⟨3729754, 16384, .leaf⟩,
  ⟨3736503, 45525, (.split 15 .leaf .leaf)⟩,
  ⟨3785067, 3622, .leaf⟩,
  ⟨3785571, 3106, .leaf⟩,
  ⟨3807021, 26369, .leaf⟩,
  ⟨3867571, 135200, .leaf⟩,
  ⟨3871854, 4647, .leaf⟩,
  ⟨4307127, 270375, .leaf⟩,
  ⟨4313783, 266325, .leaf⟩,
  ⟨4315319, 143413, .leaf⟩]

theorem ok_rows17 : rows17.all singletonCheck = true := by decide +kernel

def rows18 : List SingletonRow := [
  ⟨4315703, 4183, .leaf⟩,
  ⟨4315707, 1196055, .leaf⟩,
  ⟨4315799, 69685, .leaf⟩,
  ⟨4383645, 21219, .leaf⟩,
  ⟨4408247, 6176, .leaf⟩,
  ⟨4414011, 1249538, .leaf⟩,
  ⟨4415927, 526368, .leaf⟩,
  ⟨4416407, 2080, .leaf⟩,
  ⟨4416413, 8321, .leaf⟩,
  ⟨4419943, 10244, .leaf⟩,
  ⟨4430395, 24, .leaf⟩,
  ⟨4539319, 68260, .leaf⟩,
  ⟨4541335, 66589, .leaf⟩,
  ⟨4541339, 197661, .leaf⟩,
  ⟨4541341, 66589, .leaf⟩,
  ⟨4546999, 8704, .leaf⟩,
  ⟨4547479, 516, .leaf⟩,
  ⟨4547509, 526848, .leaf⟩,
  ⟨4548845, 349, .leaf⟩,
  ⟨4573755, 131090, .leaf⟩]

theorem ok_rows18 : rows18.all singletonCheck = true := by decide +kernel

def rows19 : List SingletonRow := [
  ⟨4599015, 1830, .leaf⟩,
  ⟨4599021, 1060, .leaf⟩,
  ⟨4614375, 66054, .leaf⟩,
  ⟨4623982, 1280, .leaf⟩,
  ⟨4623990, 1281, .leaf⟩,
  ⟨4624071, 1193, .leaf⟩,
  ⟨4639342, 65792, .leaf⟩,
  ⟨4639350, 65793, .leaf⟩,
  ⟨4639431, 16569, .leaf⟩,
  ⟨4645533, 16992, .leaf⟩,
  ⟨4656023, 16, .leaf⟩,
  ⟨4656365, 812, .leaf⟩,
  ⟨4656589, 797, .leaf⟩,
  ⟨4658987, 2563, .leaf⟩,
  ⟨4658989, 69, .leaf⟩,
  ⟨4663533, 1180012, .leaf⟩,
  ⟨4671725, 75708, (.split 16 (.split 2 .leaf (.split 3 .leaf (.split 4 .leaf .leaf))) .leaf)⟩,
  ⟨4677815, 64, .leaf⟩,
  ⟨4678069, 2048, .leaf⟩,
  ⟨4789991, 264738, .leaf⟩]

theorem ok_rows19 : rows19.all singletonCheck = true := by decide +kernel

def rows20 : List SingletonRow := [
  ⟨4918171, 2, .leaf⟩,
  ⟨4921131, 8197, .leaf⟩,
  ⟨4922155, 8197, .leaf⟩,
  ⟨4922667, 8197, .leaf⟩,
  ⟨4935303, 1114118, .leaf⟩,
  ⟨4935307, 1052703, .leaf⟩,
  ⟨4999643, 1794, .leaf⟩,
  ⟨5003738, 786, .leaf⟩,
  ⟨5052987, 262146, .leaf⟩,
  ⟨5053083, 1040, .leaf⟩,
  ⟨5053859, 4614, .leaf⟩,
  ⟨5114779, 4699, .leaf⟩,
  ⟨5115335, 173060, .leaf⟩,
  ⟨5115591, 1024, .leaf⟩,
  ⟨5269979, 4, .leaf⟩,
  ⟨5270987, 772, .leaf⟩,
  ⟨5331611, 589873, .leaf⟩,
  ⟨5335513, 25, .leaf⟩,
  ⟨5384667, 32824, .leaf⟩,
  ⟨5440439, 6658, .leaf⟩]

theorem ok_rows20 : rows20.all singletonCheck = true := by decide +kernel

def rows21 : List SingletonRow := [
  ⟨5441390, 8704, .leaf⟩,
  ⟨5464247, 526368, .leaf⟩,
  ⟨5478970, 8, .leaf⟩,
  ⟨5484651, 1066, .leaf⟩,
  ⟨5523931, 69684, .leaf⟩,
  ⟨5563037, 4216, .leaf⟩,
  ⟨5637047, 133188, .leaf⟩,
  ⟨5637863, 1056, .leaf⟩,
  ⟨5638619, 37940, .leaf⟩,
  ⟨5639063, 8, .leaf⟩,
  ⟨5639900, 131080, .leaf⟩,
  ⟨5653223, 66592, .leaf⟩,
  ⟨5672538, 0, .leaf⟩,
  ⟨5672597, 9, .leaf⟩,
  ⟨5833655, 14336, .leaf⟩,
  ⟨5903931, 65570, .leaf⟩,
  ⟨5964699, 32, .leaf⟩,
  ⟨6030263, 32768, .leaf⟩,
  ⟨6031079, 86, .leaf⟩,
  ⟨6031207, 6, .leaf⟩]

theorem ok_rows21 : rows21.all singletonCheck = true := by decide +kernel

def rows22 : List SingletonRow := [
  ⟨6036366, 14338, .leaf⟩,
  ⟨6048155, 8, .leaf⟩,
  ⟨6362855, 8192, .leaf⟩,
  ⟨6394551, 340016, .leaf⟩,
  ⟨6440759, 16472, .leaf⟩,
  ⟨6620903, 33280, .leaf⟩,
  ⟨6621038, 49412, .leaf⟩,
  ⟨6622109, 281, .leaf⟩,
  ⟨6915814, 8832, .leaf⟩,
  ⟨7013299, 135200, .leaf⟩,
  ⟨7078839, 99616, .leaf⟩,
  ⟨7079790, 393552, .leaf⟩,
  ⟨7081197, 24580, .leaf⟩,
  ⟨7081421, 58446, .leaf⟩,
  ⟨7407470, 50256, .leaf⟩,
  ⟨7408541, 524289, .leaf⟩,
  ⟨7473006, 90664, .leaf⟩,
  ⟨7611847, 51328, .leaf⟩]

theorem ok_rows22 : rows22.all singletonCheck = true := by decide +kernel

def singletonRows := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22

theorem all_singleton_checks : singletonRows.all singletonCheck = true := by
  simp only [singletonRows, List.all_append, ok_rows00, ok_rows01, ok_rows02, ok_rows03, ok_rows04, ok_rows05, ok_rows06, ok_rows07, ok_rows08, ok_rows09, ok_rows10, ok_rows11, ok_rows12, ok_rows13, ok_rows14, ok_rows15, ok_rows16, ok_rows17, ok_rows18, ok_rows19, ok_rows20, ok_rows21, ok_rows22]

theorem some_good_singleton {s : Nat → Bool} (free : Free s 90) (nine : 9 ≤ count s 0 22)
    {r : SingletonRow} (inTable : r ∈ singletonRows) (held : Known s (r.suffixMask <<< 22)) :
    ∃ i, i < 22 ∧ s i = true ∧ r.bad.testBit i = false := by
  apply Classical.byContradiction
  intro none
  have off : Avoid s (complement22 r.bad) := by
    intro i bit
    obtain ⟨small, good⟩ := complement22_bits bit
    cases hit : s i with
    | false => rfl
    | true => exact False.elim (none ⟨i, small, hit, good⟩)
  exact cut_sound free nine r.tree _ _ held off (List.all_eq_true.mp all_singleton_checks r inTable)

#print axioms all_singleton_checks
#print axioms some_good_singleton
end OMA.Erdos142P21.SuffixTwelve
