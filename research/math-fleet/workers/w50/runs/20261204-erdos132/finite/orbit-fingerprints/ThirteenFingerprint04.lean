import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint04
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value100 : fingerprint (representative 100)=1496688 := by
  rw [lookup100] <;> decide

private theorem value101 : fingerprint (representative 101)=2235216 := by
  rw [lookup101] <;> decide

private theorem value102 : fingerprint (representative 102)=3453048 := by
  rw [lookup102] <;> decide

private theorem value103 : fingerprint (representative 103)=2075496 := by
  rw [lookup103] <;> decide

private theorem value104 : fingerprint (representative 104)=1981992 := by
  rw [lookup104] <;> decide

private theorem value105 : fingerprint (representative 105)=1796256 := by
  rw [lookup105] <;> decide

private theorem value106 : fingerprint (representative 106)=1902672 := by
  rw [lookup106] <;> decide

private theorem value107 : fingerprint (representative 107)=1896024 := by
  rw [lookup107] <;> decide

private theorem value108 : fingerprint (representative 108)=1495896 := by
  rw [lookup108] <;> decide

private theorem value109 : fingerprint (representative 109)=1999392 := by
  rw [lookup109] <;> decide

private theorem value110 : fingerprint (representative 110)=1923840 := by
  rw [lookup110] <;> decide

private theorem value111 : fingerprint (representative 111)=1962912 := by
  rw [lookup111] <;> decide

private theorem value112 : fingerprint (representative 112)=2371032 := by
  rw [lookup112] <;> decide

private theorem value113 : fingerprint (representative 113)=1508664 := by
  rw [lookup113] <;> decide

private theorem value114 : fingerprint (representative 114)=1534224 := by
  rw [lookup114] <;> decide

private theorem value115 : fingerprint (representative 115)=1305240 := by
  rw [lookup115] <;> decide

private theorem value116 : fingerprint (representative 116)=1352712 := by
  rw [lookup116] <;> decide

private theorem value117 : fingerprint (representative 117)=1364760 := by
  rw [lookup117] <;> decide

private theorem value118 : fingerprint (representative 118)=1231080 := by
  rw [lookup118] <;> decide

private theorem value119 : fingerprint (representative 119)=1293072 := by
  rw [lookup119] <;> decide

private theorem value120 : fingerprint (representative 120)=1443072 := by
  rw [lookup120] <;> decide

private theorem value121 : fingerprint (representative 121)=1407672 := by
  rw [lookup121] <;> decide

private theorem value122 : fingerprint (representative 122)=1257192 := by
  rw [lookup122] <;> decide

private theorem value123 : fingerprint (representative 123)=1222800 := by
  rw [lookup123] <;> decide

private theorem value124 : fingerprint (representative 124)=1310688 := by
  rw [lookup124] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (100,1496688),
  (101,2235216),
  (102,3453048),
  (103,2075496),
  (104,1981992),
  (105,1796256),
  (106,1902672),
  (107,1896024),
  (108,1495896),
  (109,1999392),
  (110,1923840),
  (111,1962912),
  (112,2371032),
  (113,1508664),
  (114,1534224),
  (115,1305240),
  (116,1352712),
  (117,1364760),
  (118,1231080),
  (119,1293072),
  (120,1443072),
  (121,1407672),
  (122,1257192),
  (123,1222800),
  (124,1310688)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value100
  · exact value101
  · exact value102
  · exact value103
  · exact value104
  · exact value105
  · exact value106
  · exact value107
  · exact value108
  · exact value109
  · exact value110
  · exact value111
  · exact value112
  · exact value113
  · exact value114
  · exact value115
  · exact value116
  · exact value117
  · exact value118
  · exact value119
  · exact value120
  · exact value121
  · exact value122
  · exact value123
  · exact value124

end Erdos132.ThirteenFingerprint.ThirteenFingerprint04
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint04.certified
