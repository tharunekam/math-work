import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint06
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value150 : fingerprint (representative 150)=2859936 := by
  rw [lookup150] <;> decide

private theorem value151 : fingerprint (representative 151)=4950720 := by
  rw [lookup151] <;> decide

private theorem value152 : fingerprint (representative 152)=1536480 := by
  rw [lookup152] <;> decide

private theorem value153 : fingerprint (representative 153)=1215216 := by
  rw [lookup153] <;> decide

private theorem value154 : fingerprint (representative 154)=1340352 := by
  rw [lookup154] <;> decide

private theorem value155 : fingerprint (representative 155)=1343616 := by
  rw [lookup155] <;> decide

private theorem value156 : fingerprint (representative 156)=1436376 := by
  rw [lookup156] <;> decide

private theorem value157 : fingerprint (representative 157)=1436568 := by
  rw [lookup157] <;> decide

private theorem value158 : fingerprint (representative 158)=1320192 := by
  rw [lookup158] <;> decide

private theorem value159 : fingerprint (representative 159)=1218696 := by
  rw [lookup159] <;> decide

private theorem value160 : fingerprint (representative 160)=1248936 := by
  rw [lookup160] <;> decide

private theorem value161 : fingerprint (representative 161)=1390584 := by
  rw [lookup161] <;> decide

private theorem value162 : fingerprint (representative 162)=1134960 := by
  rw [lookup162] <;> decide

private theorem value163 : fingerprint (representative 163)=1722120 := by
  rw [lookup163] <;> decide

private theorem value164 : fingerprint (representative 164)=1929528 := by
  rw [lookup164] <;> decide

private theorem value165 : fingerprint (representative 165)=1534056 := by
  rw [lookup165] <;> decide

private theorem value166 : fingerprint (representative 166)=1442112 := by
  rw [lookup166] <;> decide

private theorem value167 : fingerprint (representative 167)=2374776 := by
  rw [lookup167] <;> decide

private theorem value168 : fingerprint (representative 168)=2187720 := by
  rw [lookup168] <;> decide

private theorem value169 : fingerprint (representative 169)=1649472 := by
  rw [lookup169] <;> decide

private theorem value170 : fingerprint (representative 170)=2739720 := by
  rw [lookup170] <;> decide

private theorem value171 : fingerprint (representative 171)=2862072 := by
  rw [lookup171] <;> decide

private theorem value172 : fingerprint (representative 172)=1994472 := by
  rw [lookup172] <;> decide

private theorem value173 : fingerprint (representative 173)=2178672 := by
  rw [lookup173] <;> decide

private theorem value174 : fingerprint (representative 174)=1778904 := by
  rw [lookup174] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (150,2859936),
  (151,4950720),
  (152,1536480),
  (153,1215216),
  (154,1340352),
  (155,1343616),
  (156,1436376),
  (157,1436568),
  (158,1320192),
  (159,1218696),
  (160,1248936),
  (161,1390584),
  (162,1134960),
  (163,1722120),
  (164,1929528),
  (165,1534056),
  (166,1442112),
  (167,2374776),
  (168,2187720),
  (169,1649472),
  (170,2739720),
  (171,2862072),
  (172,1994472),
  (173,2178672),
  (174,1778904)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value150
  · exact value151
  · exact value152
  · exact value153
  · exact value154
  · exact value155
  · exact value156
  · exact value157
  · exact value158
  · exact value159
  · exact value160
  · exact value161
  · exact value162
  · exact value163
  · exact value164
  · exact value165
  · exact value166
  · exact value167
  · exact value168
  · exact value169
  · exact value170
  · exact value171
  · exact value172
  · exact value173
  · exact value174

end Erdos132.ThirteenFingerprint.ThirteenFingerprint06
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint06.certified
