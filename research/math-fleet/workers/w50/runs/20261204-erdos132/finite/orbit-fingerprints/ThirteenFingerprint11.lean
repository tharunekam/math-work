import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint11
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value275 : fingerprint (representative 275)=1934184 := by
  rw [lookup275] <;> decide

private theorem value276 : fingerprint (representative 276)=2051736 := by
  rw [lookup276] <;> decide

private theorem value277 : fingerprint (representative 277)=1851216 := by
  rw [lookup277] <;> decide

private theorem value278 : fingerprint (representative 278)=1459680 := by
  rw [lookup278] <;> decide

private theorem value279 : fingerprint (representative 279)=2028024 := by
  rw [lookup279] <;> decide

private theorem value280 : fingerprint (representative 280)=2056536 := by
  rw [lookup280] <;> decide

private theorem value281 : fingerprint (representative 281)=2195880 := by
  rw [lookup281] <;> decide

private theorem value282 : fingerprint (representative 282)=1649736 := by
  rw [lookup282] <;> decide

private theorem value283 : fingerprint (representative 283)=1490016 := by
  rw [lookup283] <;> decide

private theorem value284 : fingerprint (representative 284)=1273680 := by
  rw [lookup284] <;> decide

private theorem value285 : fingerprint (representative 285)=1219944 := by
  rw [lookup285] <;> decide

private theorem value286 : fingerprint (representative 286)=1085568 := by
  rw [lookup286] <;> decide

private theorem value287 : fingerprint (representative 287)=2045688 := by
  rw [lookup287] <;> decide

private theorem value288 : fingerprint (representative 288)=2584152 := by
  rw [lookup288] <;> decide

private theorem value289 : fingerprint (representative 289)=2344800 := by
  rw [lookup289] <;> decide

private theorem value290 : fingerprint (representative 290)=1553304 := by
  rw [lookup290] <;> decide

private theorem value291 : fingerprint (representative 291)=1539744 := by
  rw [lookup291] <;> decide

private theorem value292 : fingerprint (representative 292)=1343952 := by
  rw [lookup292] <;> decide

private theorem value293 : fingerprint (representative 293)=1282152 := by
  rw [lookup293] <;> decide

private theorem value294 : fingerprint (representative 294)=1440552 := by
  rw [lookup294] <;> decide

private theorem value295 : fingerprint (representative 295)=1724352 := by
  rw [lookup295] <;> decide

private theorem value296 : fingerprint (representative 296)=1985376 := by
  rw [lookup296] <;> decide

private theorem value297 : fingerprint (representative 297)=2027664 := by
  rw [lookup297] <;> decide

private theorem value298 : fingerprint (representative 298)=1667640 := by
  rw [lookup298] <;> decide

private theorem value299 : fingerprint (representative 299)=1351056 := by
  rw [lookup299] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (275,1934184),
  (276,2051736),
  (277,1851216),
  (278,1459680),
  (279,2028024),
  (280,2056536),
  (281,2195880),
  (282,1649736),
  (283,1490016),
  (284,1273680),
  (285,1219944),
  (286,1085568),
  (287,2045688),
  (288,2584152),
  (289,2344800),
  (290,1553304),
  (291,1539744),
  (292,1343952),
  (293,1282152),
  (294,1440552),
  (295,1724352),
  (296,1985376),
  (297,2027664),
  (298,1667640),
  (299,1351056)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value275
  · exact value276
  · exact value277
  · exact value278
  · exact value279
  · exact value280
  · exact value281
  · exact value282
  · exact value283
  · exact value284
  · exact value285
  · exact value286
  · exact value287
  · exact value288
  · exact value289
  · exact value290
  · exact value291
  · exact value292
  · exact value293
  · exact value294
  · exact value295
  · exact value296
  · exact value297
  · exact value298
  · exact value299

end Erdos132.ThirteenFingerprint.ThirteenFingerprint11
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint11.certified
