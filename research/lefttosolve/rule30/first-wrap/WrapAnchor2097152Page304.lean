prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step304 : walk 54 4096 0x15c20000000001 = 0x26d39c00000001 := by decide +kernel

private theorem fail304 : rejected 54 27 0 0x15c20000000001 = true ∧
    rejected 54 27 4 0x15c20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row304 : Rows 304 305 := single 304 ⟨step304, Or.inr fail304⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step305 : walk 54 4096 0x26d39c00000001 = 0x3bca1000000001 := by decide +kernel

private theorem fail305 : rejected 54 27 0 0x26d39c00000001 = true ∧
    rejected 54 27 4 0x26d39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row305 : Rows 305 306 := single 305 ⟨step305, Or.inr fail305⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step306 : walk 54 4096 0x3bca1000000001 = 0x2138ac00000001 := by decide +kernel

private theorem fail306 : rejected 54 27 0 0x3bca1000000001 = true ∧
    rejected 54 27 4 0x3bca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row306 : Rows 306 307 := single 306 ⟨step306, Or.inr fail306⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step307 : walk 54 4096 0x2138ac00000001 = 0xce66000000001 := by decide +kernel

private theorem fail307 : rejected 54 27 0 0x2138ac00000001 = true ∧
    rejected 54 27 4 0x2138ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row307 : Rows 307 308 := single 307 ⟨step307, Or.inr fail307⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step308 : walk 54 4096 0xce66000000001 = 0x1bb43c00000001 := by decide +kernel

private theorem fail308 : rejected 54 27 0 0xce66000000001 = true ∧
    rejected 54 27 4 0xce66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row308 : Rows 308 309 := single 308 ⟨step308, Or.inr fail308⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step309 : walk 54 4096 0x1bb43c00000001 = 0x5cb000000001 := by decide +kernel

private theorem fail309 : rejected 54 27 0 0x1bb43c00000001 = true ∧
    rejected 54 27 4 0x1bb43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row309 : Rows 309 310 := single 309 ⟨step309, Or.inr fail309⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step310 : walk 54 4096 0x5cb000000001 = 0x2562cc00000001 := by decide +kernel

private theorem fail310 : rejected 54 27 0 0x5cb000000001 = true ∧
    rejected 54 27 4 0x5cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row310 : Rows 310 311 := single 310 ⟨step310, Or.inr fail310⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step311 : walk 54 4096 0x2562cc00000001 = 0x3cc98000000001 := by decide +kernel

private theorem fail311 : rejected 54 27 0 0x2562cc00000001 = true ∧
    rejected 54 27 4 0x2562cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row311 : Rows 311 312 := single 311 ⟨step311, Or.inr fail311⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step312 : walk 54 4096 0x3cc98000000001 = 0x2eba1c00000001 := by decide +kernel

private theorem fail312 : rejected 54 27 0 0x3cc98000000001 = true ∧
    rejected 54 27 4 0x3cc98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row312 : Rows 312 313 := single 312 ⟨step312, Or.inr fail312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step313 : walk 54 4096 0x2eba1c00000001 = 0x1ba19000000001 := by decide +kernel

private theorem fail313 : rejected 54 27 0 0x2eba1c00000001 = true ∧
    rejected 54 27 4 0x2eba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row313 : Rows 313 314 := single 313 ⟨step313, Or.inr fail313⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step314 : walk 54 4096 0x1ba19000000001 = 0x3c8a2c00000001 := by decide +kernel

private theorem fail314 : rejected 54 27 0 0x1ba19000000001 = true ∧
    rejected 54 27 4 0x1ba19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row314 : Rows 314 315 := single 314 ⟨step314, Or.inr fail314⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step315 : walk 54 4096 0x3c8a2c00000001 = 0x3e2ae000000001 := by decide +kernel

private theorem fail315 : rejected 54 27 0 0x3c8a2c00000001 = true ∧
    rejected 54 27 4 0x3c8a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row315 : Rows 315 316 := single 315 ⟨step315, Or.inr fail315⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step316 : walk 54 4096 0x3e2ae000000001 = 0x3eebbc00000001 := by decide +kernel

private theorem fail316 : rejected 54 27 0 0x3e2ae000000001 = true ∧
    rejected 54 27 4 0x3e2ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row316 : Rows 316 317 := single 316 ⟨step316, Or.inr fail316⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step317 : walk 54 4096 0x3eebbc00000001 = 0x1cf33000000001 := by decide +kernel

private theorem fail317 : rejected 54 27 0 0x3eebbc00000001 = true ∧
    rejected 54 27 4 0x3eebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row317 : Rows 317 318 := single 317 ⟨step317, Or.inr fail317⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step318 : walk 54 4096 0x1cf33000000001 = 0x18094c00000001 := by decide +kernel

private theorem fail318 : rejected 54 27 0 0x1cf33000000001 = true ∧
    rejected 54 27 4 0x1cf33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row318 : Rows 318 319 := single 318 ⟨step318, Or.inr fail318⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step319 : walk 54 4096 0x18094c00000001 = 0x9000000000001 := by decide +kernel

private theorem fail319 : rejected 54 27 0 0x18094c00000001 = true ∧
    rejected 54 27 4 0x18094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row319 : Rows 319 320 := single 319 ⟨step319, Or.inr fail319⟩

theorem page_304_320 : Rows 304 320 :=
  (join (join (join (join row304 row305) (join row306 row307)) (join (join row308 row309) (join row310 row311))) (join (join (join row312 row313) (join row314 row315)) (join (join row316 row317) (join row318 row319))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_304_320
