import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint03
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value75 : fingerprint (representative 75)=2721048 := by
  rw [lookup75] <;> decide

private theorem value76 : fingerprint (representative 76)=2751504 := by
  rw [lookup76] <;> decide

private theorem value77 : fingerprint (representative 77)=2198736 := by
  rw [lookup77] <;> decide

private theorem value78 : fingerprint (representative 78)=2680608 := by
  rw [lookup78] <;> decide

private theorem value79 : fingerprint (representative 79)=1942920 := by
  rw [lookup79] <;> decide

private theorem value80 : fingerprint (representative 80)=2342208 := by
  rw [lookup80] <;> decide

private theorem value81 : fingerprint (representative 81)=1850880 := by
  rw [lookup81] <;> decide

private theorem value82 : fingerprint (representative 82)=2405400 := by
  rw [lookup82] <;> decide

private theorem value83 : fingerprint (representative 83)=2166432 := by
  rw [lookup83] <;> decide

private theorem value84 : fingerprint (representative 84)=1562520 := by
  rw [lookup84] <;> decide

private theorem value85 : fingerprint (representative 85)=1631832 := by
  rw [lookup85] <;> decide

private theorem value86 : fingerprint (representative 86)=1580760 := by
  rw [lookup86] <;> decide

private theorem value87 : fingerprint (representative 87)=1659240 := by
  rw [lookup87] <;> decide

private theorem value88 : fingerprint (representative 88)=1670856 := by
  rw [lookup88] <;> decide

private theorem value89 : fingerprint (representative 89)=2040864 := by
  rw [lookup89] <;> decide

private theorem value90 : fingerprint (representative 90)=1691208 := by
  rw [lookup90] <;> decide

private theorem value91 : fingerprint (representative 91)=2005632 := by
  rw [lookup91] <;> decide

private theorem value92 : fingerprint (representative 92)=1540608 := by
  rw [lookup92] <;> decide

private theorem value93 : fingerprint (representative 93)=1822536 := by
  rw [lookup93] <;> decide

private theorem value94 : fingerprint (representative 94)=2192592 := by
  rw [lookup94] <;> decide

private theorem value95 : fingerprint (representative 95)=1349976 := by
  rw [lookup95] <;> decide

private theorem value96 : fingerprint (representative 96)=1151160 := by
  rw [lookup96] <;> decide

private theorem value97 : fingerprint (representative 97)=1595184 := by
  rw [lookup97] <;> decide

private theorem value98 : fingerprint (representative 98)=1325640 := by
  rw [lookup98] <;> decide

private theorem value99 : fingerprint (representative 99)=1840608 := by
  rw [lookup99] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (75,2721048),
  (76,2751504),
  (77,2198736),
  (78,2680608),
  (79,1942920),
  (80,2342208),
  (81,1850880),
  (82,2405400),
  (83,2166432),
  (84,1562520),
  (85,1631832),
  (86,1580760),
  (87,1659240),
  (88,1670856),
  (89,2040864),
  (90,1691208),
  (91,2005632),
  (92,1540608),
  (93,1822536),
  (94,2192592),
  (95,1349976),
  (96,1151160),
  (97,1595184),
  (98,1325640),
  (99,1840608)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value75
  · exact value76
  · exact value77
  · exact value78
  · exact value79
  · exact value80
  · exact value81
  · exact value82
  · exact value83
  · exact value84
  · exact value85
  · exact value86
  · exact value87
  · exact value88
  · exact value89
  · exact value90
  · exact value91
  · exact value92
  · exact value93
  · exact value94
  · exact value95
  · exact value96
  · exact value97
  · exact value98
  · exact value99

end Erdos132.ThirteenFingerprint.ThirteenFingerprint03
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint03.certified
