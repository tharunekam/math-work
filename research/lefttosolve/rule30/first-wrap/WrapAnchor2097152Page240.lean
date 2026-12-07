prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step240 : walk 54 4096 0xc20000000001 = 0x5d39c00000001 := by decide +kernel

private theorem fail240 : rejected 54 27 0 0xc20000000001 = true ∧
    rejected 54 27 4 0xc20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row240 : Rows 240 241 := single 240 ⟨step240, Or.inr fail240⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step241 : walk 54 4096 0x5d39c00000001 = 0x30ca1000000001 := by decide +kernel

private theorem fail241 : rejected 54 27 0 0x5d39c00000001 = true ∧
    rejected 54 27 4 0x5d39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row241 : Rows 241 242 := single 241 ⟨step241, Or.inr fail241⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step242 : walk 54 4096 0x30ca1000000001 = 0x1638ac00000001 := by decide +kernel

private theorem fail242 : rejected 54 27 0 0x30ca1000000001 = true ∧
    rejected 54 27 4 0x30ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row242 : Rows 242 243 := single 242 ⟨step242, Or.inr fail242⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step243 : walk 54 4096 0x1638ac00000001 = 0x7e66000000001 := by decide +kernel

private theorem fail243 : rejected 54 27 0 0x1638ac00000001 = true ∧
    rejected 54 27 4 0x1638ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row243 : Rows 243 244 := single 243 ⟨step243, Or.inr fail243⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step244 : walk 54 4096 0x7e66000000001 = 0x14b43c00000001 := by decide +kernel

private theorem fail244 : rejected 54 27 0 0x7e66000000001 = true ∧
    rejected 54 27 4 0x7e66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row244 : Rows 244 245 := single 244 ⟨step244, Or.inr fail244⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step245 : walk 54 4096 0x14b43c00000001 = 0x355cb000000001 := by decide +kernel

private theorem fail245 : rejected 54 27 0 0x14b43c00000001 = true ∧
    rejected 54 27 4 0x14b43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row245 : Rows 245 246 := single 245 ⟨step245, Or.inr fail245⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step246 : walk 54 4096 0x355cb000000001 = 0x2462cc00000001 := by decide +kernel

private theorem fail246 : rejected 54 27 0 0x355cb000000001 = true ∧
    rejected 54 27 4 0x355cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row246 : Rows 246 247 := single 246 ⟨step246, Or.inr fail246⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step247 : walk 54 4096 0x2462cc00000001 = 0x3dc98000000001 := by decide +kernel

private theorem fail247 : rejected 54 27 0 0x2462cc00000001 = true ∧
    rejected 54 27 4 0x2462cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row247 : Rows 247 248 := single 247 ⟨step247, Or.inr fail247⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step248 : walk 54 4096 0x3dc98000000001 = 0x1ba1c00000001 := by decide +kernel

private theorem fail248 : rejected 54 27 0 0x3dc98000000001 = true ∧
    rejected 54 27 4 0x3dc98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row248 : Rows 248 249 := single 248 ⟨step248, Or.inr fail248⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step249 : walk 54 4096 0x1ba1c00000001 = 0x22a19000000001 := by decide +kernel

private theorem fail249 : rejected 54 27 0 0x1ba1c00000001 = true ∧
    rejected 54 27 4 0x1ba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row249 : Rows 249 250 := single 249 ⟨step249, Or.inr fail249⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step250 : walk 54 4096 0x22a19000000001 = 0xf8a2c00000001 := by decide +kernel

private theorem fail250 : rejected 54 27 0 0x22a19000000001 = true ∧
    rejected 54 27 4 0x22a19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row250 : Rows 250 251 := single 250 ⟨step250, Or.inr fail250⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step251 : walk 54 4096 0xf8a2c00000001 = 0x12ae000000001 := by decide +kernel

private theorem fail251 : rejected 54 27 0 0xf8a2c00000001 = true ∧
    rejected 54 27 4 0xf8a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row251 : Rows 251 252 := single 251 ⟨step251, Or.inr fail251⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step252 : walk 54 4096 0x12ae000000001 = 0x25ebbc00000001 := by decide +kernel

private theorem fail252 : rejected 54 27 0 0x12ae000000001 = true ∧
    rejected 54 27 4 0x12ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row252 : Rows 252 253 := single 252 ⟨step252, Or.inr fail252⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step253 : walk 54 4096 0x25ebbc00000001 = 0x3ff33000000001 := by decide +kernel

private theorem fail253 : rejected 54 27 0 0x25ebbc00000001 = true ∧
    rejected 54 27 4 0x25ebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row253 : Rows 253 254 := single 253 ⟨step253, Or.inr fail253⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step254 : walk 54 4096 0x3ff33000000001 = 0x3b094c00000001 := by decide +kernel

private theorem fail254 : rejected 54 27 0 0x3ff33000000001 = true ∧
    rejected 54 27 4 0x3ff33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row254 : Rows 254 255 := single 254 ⟨step254, Or.inr fail254⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step255 : walk 54 4096 0x3b094c00000001 = 0x8000000000001 := by decide +kernel

private theorem fail255 : rejected 54 27 0 0x3b094c00000001 = true ∧
    rejected 54 27 4 0x3b094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row255 : Rows 255 256 := single 255 ⟨step255, Or.inr fail255⟩

theorem page_240_256 : Rows 240 256 :=
  (join (join (join (join row240 row241) (join row242 row243)) (join (join row244 row245) (join row246 row247))) (join (join (join row248 row249) (join row250 row251)) (join (join row252 row253) (join row254 row255))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_240_256
