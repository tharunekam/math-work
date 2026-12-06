import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint09
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value225 : fingerprint (representative 225)=1302216 := by
  rw [lookup225] <;> decide

private theorem value226 : fingerprint (representative 226)=1717632 := by
  rw [lookup226] <;> decide

private theorem value227 : fingerprint (representative 227)=1535400 := by
  rw [lookup227] <;> decide

private theorem value228 : fingerprint (representative 228)=1393296 := by
  rw [lookup228] <;> decide

private theorem value229 : fingerprint (representative 229)=1868352 := by
  rw [lookup229] <;> decide

private theorem value230 : fingerprint (representative 230)=1594152 := by
  rw [lookup230] <;> decide

private theorem value231 : fingerprint (representative 231)=2485800 := by
  rw [lookup231] <;> decide

private theorem value232 : fingerprint (representative 232)=2222112 := by
  rw [lookup232] <;> decide

private theorem value233 : fingerprint (representative 233)=2668848 := by
  rw [lookup233] <;> decide

private theorem value234 : fingerprint (representative 234)=2218632 := by
  rw [lookup234] <;> decide

private theorem value235 : fingerprint (representative 235)=2057664 := by
  rw [lookup235] <;> decide

private theorem value236 : fingerprint (representative 236)=2075112 := by
  rw [lookup236] <;> decide

private theorem value237 : fingerprint (representative 237)=2169984 := by
  rw [lookup237] <;> decide

private theorem value238 : fingerprint (representative 238)=2377560 := by
  rw [lookup238] <;> decide

private theorem value239 : fingerprint (representative 239)=1135248 := by
  rw [lookup239] <;> decide

private theorem value240 : fingerprint (representative 240)=1143672 := by
  rw [lookup240] <;> decide

private theorem value241 : fingerprint (representative 241)=1552704 := by
  rw [lookup241] <;> decide

private theorem value242 : fingerprint (representative 242)=1518480 := by
  rw [lookup242] <;> decide

private theorem value243 : fingerprint (representative 243)=1351464 := by
  rw [lookup243] <;> decide

private theorem value244 : fingerprint (representative 244)=1349040 := by
  rw [lookup244] <;> decide

private theorem value245 : fingerprint (representative 245)=1140504 := by
  rw [lookup245] <;> decide

private theorem value246 : fingerprint (representative 246)=1132608 := by
  rw [lookup246] <;> decide

private theorem value247 : fingerprint (representative 247)=1276128 := by
  rw [lookup247] <;> decide

private theorem value248 : fingerprint (representative 248)=1255968 := by
  rw [lookup248] <;> decide

private theorem value249 : fingerprint (representative 249)=1743744 := by
  rw [lookup249] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (225,1302216),
  (226,1717632),
  (227,1535400),
  (228,1393296),
  (229,1868352),
  (230,1594152),
  (231,2485800),
  (232,2222112),
  (233,2668848),
  (234,2218632),
  (235,2057664),
  (236,2075112),
  (237,2169984),
  (238,2377560),
  (239,1135248),
  (240,1143672),
  (241,1552704),
  (242,1518480),
  (243,1351464),
  (244,1349040),
  (245,1140504),
  (246,1132608),
  (247,1276128),
  (248,1255968),
  (249,1743744)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value225
  · exact value226
  · exact value227
  · exact value228
  · exact value229
  · exact value230
  · exact value231
  · exact value232
  · exact value233
  · exact value234
  · exact value235
  · exact value236
  · exact value237
  · exact value238
  · exact value239
  · exact value240
  · exact value241
  · exact value242
  · exact value243
  · exact value244
  · exact value245
  · exact value246
  · exact value247
  · exact value248
  · exact value249

end Erdos132.ThirteenFingerprint.ThirteenFingerprint09
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint09.certified
