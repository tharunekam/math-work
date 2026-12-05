import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint07
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value175 : fingerprint (representative 175)=1670328 := by
  rw [lookup175] <;> decide

private theorem value176 : fingerprint (representative 176)=1603920 := by
  rw [lookup176] <;> decide

private theorem value177 : fingerprint (representative 177)=2070552 := by
  rw [lookup177] <;> decide

private theorem value178 : fingerprint (representative 178)=2176776 := by
  rw [lookup178] <;> decide

private theorem value179 : fingerprint (representative 179)=1890072 := by
  rw [lookup179] <;> decide

private theorem value180 : fingerprint (representative 180)=1902456 := by
  rw [lookup180] <;> decide

private theorem value181 : fingerprint (representative 181)=1939512 := by
  rw [lookup181] <;> decide

private theorem value182 : fingerprint (representative 182)=1727088 := by
  rw [lookup182] <;> decide

private theorem value183 : fingerprint (representative 183)=1690176 := by
  rw [lookup183] <;> decide

private theorem value184 : fingerprint (representative 184)=1755000 := by
  rw [lookup184] <;> decide

private theorem value185 : fingerprint (representative 185)=2574504 := by
  rw [lookup185] <;> decide

private theorem value186 : fingerprint (representative 186)=1704024 := by
  rw [lookup186] <;> decide

private theorem value187 : fingerprint (representative 187)=1667064 := by
  rw [lookup187] <;> decide

private theorem value188 : fingerprint (representative 188)=1694256 := by
  rw [lookup188] <;> decide

private theorem value189 : fingerprint (representative 189)=1548024 := by
  rw [lookup189] <;> decide

private theorem value190 : fingerprint (representative 190)=1844520 := by
  rw [lookup190] <;> decide

private theorem value191 : fingerprint (representative 191)=1729032 := by
  rw [lookup191] <;> decide

private theorem value192 : fingerprint (representative 192)=1936992 := by
  rw [lookup192] <;> decide

private theorem value193 : fingerprint (representative 193)=1961448 := by
  rw [lookup193] <;> decide

private theorem value194 : fingerprint (representative 194)=2033472 := by
  rw [lookup194] <;> decide

private theorem value195 : fingerprint (representative 195)=2085312 := by
  rw [lookup195] <;> decide

private theorem value196 : fingerprint (representative 196)=1932672 := by
  rw [lookup196] <;> decide

private theorem value197 : fingerprint (representative 197)=2253048 := by
  rw [lookup197] <;> decide

private theorem value198 : fingerprint (representative 198)=1567296 := by
  rw [lookup198] <;> decide

private theorem value199 : fingerprint (representative 199)=1888008 := by
  rw [lookup199] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (175,1670328),
  (176,1603920),
  (177,2070552),
  (178,2176776),
  (179,1890072),
  (180,1902456),
  (181,1939512),
  (182,1727088),
  (183,1690176),
  (184,1755000),
  (185,2574504),
  (186,1704024),
  (187,1667064),
  (188,1694256),
  (189,1548024),
  (190,1844520),
  (191,1729032),
  (192,1936992),
  (193,1961448),
  (194,2033472),
  (195,2085312),
  (196,1932672),
  (197,2253048),
  (198,1567296),
  (199,1888008)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value175
  · exact value176
  · exact value177
  · exact value178
  · exact value179
  · exact value180
  · exact value181
  · exact value182
  · exact value183
  · exact value184
  · exact value185
  · exact value186
  · exact value187
  · exact value188
  · exact value189
  · exact value190
  · exact value191
  · exact value192
  · exact value193
  · exact value194
  · exact value195
  · exact value196
  · exact value197
  · exact value198
  · exact value199

end Erdos132.ThirteenFingerprint.ThirteenFingerprint07
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint07.certified
