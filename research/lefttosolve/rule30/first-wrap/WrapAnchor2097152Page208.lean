prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step208 : walk 54 4096 0x1e3a0000000001 = 0x370b9c00000001 := by decide +kernel

private theorem fail208 : rejected 54 27 0 0x1e3a0000000001 = true ∧
    rejected 54 27 4 0x1e3a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row208 : Rows 208 209 := single 208 ⟨step208, Or.inr fail208⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step209 : walk 54 4096 0x370b9c00000001 = 0x15b21000000001 := by decide +kernel

private theorem fail209 : rejected 54 27 0 0x370b9c00000001 = true ∧
    rejected 54 27 4 0x370b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row209 : Rows 209 210 := single 209 ⟨step209, Or.inr fail209⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step210 : walk 54 4096 0x15b21000000001 = 0x20a0ac00000001 := by decide +kernel

private theorem fail210 : rejected 54 27 0 0x15b21000000001 = true ∧
    rejected 54 27 4 0x15b21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row210 : Rows 210 211 := single 210 ⟨step210, Or.inr fail210⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step211 : walk 54 4096 0x20a0ac00000001 = 0xaee6000000001 := by decide +kernel

private theorem fail211 : rejected 54 27 0 0x20a0ac00000001 = true ∧
    rejected 54 27 4 0x20a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row211 : Rows 211 212 := single 211 ⟨step211, Or.inr fail211⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step212 : walk 54 4096 0xaee6000000001 = 0x11c3c00000001 := by decide +kernel

private theorem fail212 : rejected 54 27 0 0xaee6000000001 = true ∧
    rejected 54 27 4 0xaee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row212 : Rows 212 213 := single 212 ⟨step212, Or.inr fail212⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step213 : walk 54 4096 0x11c3c00000001 = 0x38f4b000000001 := by decide +kernel

private theorem fail213 : rejected 54 27 0 0x11c3c00000001 = true ∧
    rejected 54 27 4 0x11c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row213 : Rows 213 214 := single 213 ⟨step213, Or.inr fail213⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step214 : walk 54 4096 0x38f4b000000001 = 0x19cacc00000001 := by decide +kernel

private theorem fail214 : rejected 54 27 0 0x38f4b000000001 = true ∧
    rejected 54 27 4 0x38f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row214 : Rows 214 215 := single 214 ⟨step214, Or.inr fail214⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step215 : walk 54 4096 0x19cacc00000001 = 0x23218000000001 := by decide +kernel

private theorem fail215 : rejected 54 27 0 0x19cacc00000001 = true ∧
    rejected 54 27 4 0x19cacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row215 : Rows 215 216 := single 215 ⟨step215, Or.inr fail215⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step216 : walk 54 4096 0x23218000000001 = 0x2a821c00000001 := by decide +kernel

private theorem fail216 : rejected 54 27 0 0x23218000000001 = true ∧
    rejected 54 27 4 0x23218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row216 : Rows 216 217 := single 216 ⟨step216, Or.inr fail216⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step217 : walk 54 4096 0x2a821c00000001 = 0x11099000000001 := by decide +kernel

private theorem fail217 : rejected 54 27 0 0x2a821c00000001 = true ∧
    rejected 54 27 4 0x2a821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row217 : Rows 217 218 := single 217 ⟨step217, Or.inr fail217⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step218 : walk 54 4096 0x11099000000001 = 0x12922c00000001 := by decide +kernel

private theorem fail218 : rejected 54 27 0 0x11099000000001 = true ∧
    rejected 54 27 4 0x11099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row218 : Rows 218 219 := single 218 ⟨step218, Or.inr fail218⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step219 : walk 54 4096 0x12922c00000001 = 0x42e000000001 := by decide +kernel

private theorem fail219 : rejected 54 27 0 0x12922c00000001 = true ∧
    rejected 54 27 4 0x12922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row219 : Rows 219 220 := single 219 ⟨step219, Or.inr fail219⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step220 : walk 54 4096 0x42e000000001 = 0xfd3bc00000001 := by decide +kernel

private theorem fail220 : rejected 54 27 0 0x42e000000001 = true ∧
    rejected 54 27 4 0x42e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row220 : Rows 220 221 := single 220 ⟨step220, Or.inr fail220⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step221 : walk 54 4096 0xfd3bc00000001 = 0x16db3000000001 := by decide +kernel

private theorem fail221 : rejected 54 27 0 0xfd3bc00000001 = true ∧
    rejected 54 27 4 0xfd3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row221 : Rows 221 222 := single 221 ⟨step221, Or.inr fail221⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step222 : walk 54 4096 0x16db3000000001 = 0x1a114c00000001 := by decide +kernel

private theorem fail222 : rejected 54 27 0 0x16db3000000001 = true ∧
    rejected 54 27 4 0x16db3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row222 : Rows 222 223 := single 222 ⟨step222, Or.inr fail222⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step223 : walk 54 4096 0x1a114c00000001 = 0x26780000000001 := by decide +kernel

private theorem fail223 : rejected 54 27 0 0x1a114c00000001 = true ∧
    rejected 54 27 4 0x1a114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row223 : Rows 223 224 := single 223 ⟨step223, Or.inr fail223⟩

theorem page_208_224 : Rows 208 224 :=
  (join (join (join (join row208 row209) (join row210 row211)) (join (join row212 row213) (join row214 row215))) (join (join (join row216 row217) (join row218 row219)) (join (join row220 row221) (join row222 row223))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_208_224
