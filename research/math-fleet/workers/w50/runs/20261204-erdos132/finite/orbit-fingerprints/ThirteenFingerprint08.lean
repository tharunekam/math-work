import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint08
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value200 : fingerprint (representative 200)=2069280 := by
  rw [lookup200] <;> decide

private theorem value201 : fingerprint (representative 201)=2078496 := by
  rw [lookup201] <;> decide

private theorem value202 : fingerprint (representative 202)=1632432 := by
  rw [lookup202] <;> decide

private theorem value203 : fingerprint (representative 203)=1533096 := by
  rw [lookup203] <;> decide

private theorem value204 : fingerprint (representative 204)=1567392 := by
  rw [lookup204] <;> decide

private theorem value205 : fingerprint (representative 205)=1664112 := by
  rw [lookup205] <;> decide

private theorem value206 : fingerprint (representative 206)=2890368 := by
  rw [lookup206] <;> decide

private theorem value207 : fingerprint (representative 207)=1703208 := by
  rw [lookup207] <;> decide

private theorem value208 : fingerprint (representative 208)=1740816 := by
  rw [lookup208] <;> decide

private theorem value209 : fingerprint (representative 209)=3544560 := by
  rw [lookup209] <;> decide

private theorem value210 : fingerprint (representative 210)=1855200 := by
  rw [lookup210] <;> decide

private theorem value211 : fingerprint (representative 211)=1545336 := by
  rw [lookup211] <;> decide

private theorem value212 : fingerprint (representative 212)=1855608 := by
  rw [lookup212] <;> decide

private theorem value213 : fingerprint (representative 213)=1240368 := by
  rw [lookup213] <;> decide

private theorem value214 : fingerprint (representative 214)=421824 := by
  rw [lookup214] <;> decide

private theorem value215 : fingerprint (representative 215)=1588224 := by
  rw [lookup215] <;> decide

private theorem value216 : fingerprint (representative 216)=2429232 := by
  rw [lookup216] <;> decide

private theorem value217 : fingerprint (representative 217)=2186928 := by
  rw [lookup217] <;> decide

private theorem value218 : fingerprint (representative 218)=1353432 := by
  rw [lookup218] <;> decide

private theorem value219 : fingerprint (representative 219)=1836240 := by
  rw [lookup219] <;> decide

private theorem value220 : fingerprint (representative 220)=1825320 := by
  rw [lookup220] <;> decide

private theorem value221 : fingerprint (representative 221)=1530288 := by
  rw [lookup221] <;> decide

private theorem value222 : fingerprint (representative 222)=1520016 := by
  rw [lookup222] <;> decide

private theorem value223 : fingerprint (representative 223)=1372896 := by
  rw [lookup223] <;> decide

private theorem value224 : fingerprint (representative 224)=2057712 := by
  rw [lookup224] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (200,2069280),
  (201,2078496),
  (202,1632432),
  (203,1533096),
  (204,1567392),
  (205,1664112),
  (206,2890368),
  (207,1703208),
  (208,1740816),
  (209,3544560),
  (210,1855200),
  (211,1545336),
  (212,1855608),
  (213,1240368),
  (214,421824),
  (215,1588224),
  (216,2429232),
  (217,2186928),
  (218,1353432),
  (219,1836240),
  (220,1825320),
  (221,1530288),
  (222,1520016),
  (223,1372896),
  (224,2057712)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value200
  · exact value201
  · exact value202
  · exact value203
  · exact value204
  · exact value205
  · exact value206
  · exact value207
  · exact value208
  · exact value209
  · exact value210
  · exact value211
  · exact value212
  · exact value213
  · exact value214
  · exact value215
  · exact value216
  · exact value217
  · exact value218
  · exact value219
  · exact value220
  · exact value221
  · exact value222
  · exact value223
  · exact value224

end Erdos132.ThirteenFingerprint.ThirteenFingerprint08
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint08.certified
