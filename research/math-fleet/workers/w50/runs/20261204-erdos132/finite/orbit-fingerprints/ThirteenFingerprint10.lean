import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint10
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value250 : fingerprint (representative 250)=1776984 := by
  rw [lookup250] <;> decide

private theorem value251 : fingerprint (representative 251)=1639584 := by
  rw [lookup251] <;> decide

private theorem value252 : fingerprint (representative 252)=1679208 := by
  rw [lookup252] <;> decide

private theorem value253 : fingerprint (representative 253)=1431240 := by
  rw [lookup253] <;> decide

private theorem value254 : fingerprint (representative 254)=1642728 := by
  rw [lookup254] <;> decide

private theorem value255 : fingerprint (representative 255)=1509216 := by
  rw [lookup255] <;> decide

private theorem value256 : fingerprint (representative 256)=1727928 := by
  rw [lookup256] <;> decide

private theorem value257 : fingerprint (representative 257)=1544112 := by
  rw [lookup257] <;> decide

private theorem value258 : fingerprint (representative 258)=1324488 := by
  rw [lookup258] <;> decide

private theorem value259 : fingerprint (representative 259)=1458816 := by
  rw [lookup259] <;> decide

private theorem value260 : fingerprint (representative 260)=1642560 := by
  rw [lookup260] <;> decide

private theorem value261 : fingerprint (representative 261)=1702584 := by
  rw [lookup261] <;> decide

private theorem value262 : fingerprint (representative 262)=1389648 := by
  rw [lookup262] <;> decide

private theorem value263 : fingerprint (representative 263)=1530984 := by
  rw [lookup263] <;> decide

private theorem value264 : fingerprint (representative 264)=1302984 := by
  rw [lookup264] <;> decide

private theorem value265 : fingerprint (representative 265)=1303536 := by
  rw [lookup265] <;> decide

private theorem value266 : fingerprint (representative 266)=1302768 := by
  rw [lookup266] <;> decide

private theorem value267 : fingerprint (representative 267)=1777968 := by
  rw [lookup267] <;> decide

private theorem value268 : fingerprint (representative 268)=1396944 := by
  rw [lookup268] <;> decide

private theorem value269 : fingerprint (representative 269)=1373832 := by
  rw [lookup269] <;> decide

private theorem value270 : fingerprint (representative 270)=1532064 := by
  rw [lookup270] <;> decide

private theorem value271 : fingerprint (representative 271)=1515624 := by
  rw [lookup271] <;> decide

private theorem value272 : fingerprint (representative 272)=2525712 := by
  rw [lookup272] <;> decide

private theorem value273 : fingerprint (representative 273)=1543824 := by
  rw [lookup273] <;> decide

private theorem value274 : fingerprint (representative 274)=2663304 := by
  rw [lookup274] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (250,1776984),
  (251,1639584),
  (252,1679208),
  (253,1431240),
  (254,1642728),
  (255,1509216),
  (256,1727928),
  (257,1544112),
  (258,1324488),
  (259,1458816),
  (260,1642560),
  (261,1702584),
  (262,1389648),
  (263,1530984),
  (264,1302984),
  (265,1303536),
  (266,1302768),
  (267,1777968),
  (268,1396944),
  (269,1373832),
  (270,1532064),
  (271,1515624),
  (272,2525712),
  (273,1543824),
  (274,2663304)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value250
  · exact value251
  · exact value252
  · exact value253
  · exact value254
  · exact value255
  · exact value256
  · exact value257
  · exact value258
  · exact value259
  · exact value260
  · exact value261
  · exact value262
  · exact value263
  · exact value264
  · exact value265
  · exact value266
  · exact value267
  · exact value268
  · exact value269
  · exact value270
  · exact value271
  · exact value272
  · exact value273
  · exact value274

end Erdos132.ThirteenFingerprint.ThirteenFingerprint10
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint10.certified
