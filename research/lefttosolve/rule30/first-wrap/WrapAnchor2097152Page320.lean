prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step320 : walk 54 4096 0x9000000000001 = 0x10cd9c00000001 := by decide +kernel

private theorem fail320 : rejected 54 27 0 0x9000000000001 = true ∧
    rejected 54 27 4 0x9000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row320 : Rows 320 321 := single 320 ⟨step320, Or.inr fail320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step321 : walk 54 4096 0x10cd9c00000001 = 0x2b581000000001 := by decide +kernel

private theorem fail321 : rejected 54 27 0 0x10cd9c00000001 = true ∧
    rejected 54 27 4 0x10cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row321 : Rows 321 322 := single 321 ⟨step321, Or.inr fail321⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step322 : walk 54 4096 0x2b581000000001 = 0x6d2ac00000001 := by decide +kernel

private theorem fail322 : rejected 54 27 0 0x2b581000000001 = true ∧
    rejected 54 27 4 0x2b581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row322 : Rows 322 323 := single 322 ⟨step322, Or.inr fail322⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step323 : walk 54 4096 0x6d2ac00000001 = 0x3eec6000000001 := by decide +kernel

private theorem fail323 : rejected 54 27 0 0x6d2ac00000001 = true ∧
    rejected 54 27 4 0x6d2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row323 : Rows 323 324 := single 323 ⟨step323, Or.inr fail323⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step324 : walk 54 4096 0x3eec6000000001 = 0x1e1e3c00000001 := by decide +kernel

private theorem fail324 : rejected 54 27 0 0x3eec6000000001 = true ∧
    rejected 54 27 4 0x3eec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row324 : Rows 324 325 := single 324 ⟨step324, Or.inr fail324⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step325 : walk 54 4096 0x1e1e3c00000001 = 0x3d52b000000001 := by decide +kernel

private theorem fail325 : rejected 54 27 0 0x1e1e3c00000001 = true ∧
    rejected 54 27 4 0x1e1e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row325 : Rows 325 326 := single 325 ⟨step325, Or.inr fail325⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step326 : walk 54 4096 0x3d52b000000001 = 0x288cc00000001 := by decide +kernel

private theorem fail326 : rejected 54 27 0 0x3d52b000000001 = true ∧
    rejected 54 27 4 0x3d52b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row326 : Rows 326 327 := single 326 ⟨step326, Or.inr fail326⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step327 : walk 54 4096 0x288cc00000001 = 0x15d38000000001 := by decide +kernel

private theorem fail327 : rejected 54 27 0 0x288cc00000001 = true ∧
    rejected 54 27 4 0x288cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row327 : Rows 327 328 := single 327 ⟨step327, Or.inr fail327⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step328 : walk 54 4096 0x15d38000000001 = 0x17381c00000001 := by decide +kernel

private theorem fail328 : rejected 54 27 0 0x15d38000000001 = true ∧
    rejected 54 27 4 0x15d38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row328 : Rows 328 329 := single 328 ⟨step328, Or.inr fail328⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step329 : walk 54 4096 0x17381c00000001 = 0x3d439000000001 := by decide +kernel

private theorem fail329 : rejected 54 27 0 0x17381c00000001 = true ∧
    rejected 54 27 4 0x17381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row329 : Rows 329 330 := single 329 ⟨step329, Or.inr fail329⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step330 : walk 54 4096 0x3d439000000001 = 0x2b702c00000001 := by decide +kernel

private theorem fail330 : rejected 54 27 0 0x3d439000000001 = true ∧
    rejected 54 27 4 0x3d439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row330 : Rows 330 331 := single 330 ⟨step330, Or.inr fail330⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step331 : walk 54 4096 0x2b702c00000001 = 0xa9ce000000001 := by decide +kernel

private theorem fail331 : rejected 54 27 0 0x2b702c00000001 = true ∧
    rejected 54 27 4 0x2b702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row331 : Rows 331 332 := single 331 ⟨step331, Or.inr fail331⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step332 : walk 54 4096 0xa9ce000000001 = 0xf81bc00000001 := by decide +kernel

private theorem fail332 : rejected 54 27 0 0xa9ce000000001 = true ∧
    rejected 54 27 4 0xa9ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row332 : Rows 332 333 := single 332 ⟨step332, Or.inr fail332⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step333 : walk 54 4096 0xf81bc00000001 = 0xd2d3000000001 := by decide +kernel

private theorem fail333 : rejected 54 27 0 0xf81bc00000001 = true ∧
    rejected 54 27 4 0xf81bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row333 : Rows 333 334 := single 333 ⟨step333, Or.inr fail333⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step334 : walk 54 4096 0xd2d3000000001 = 0x25b34c00000001 := by decide +kernel

private theorem fail334 : rejected 54 27 0 0xd2d3000000001 = true ∧
    rejected 54 27 4 0xd2d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row334 : Rows 334 335 := single 334 ⟨step334, Or.inr fail334⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step335 : walk 54 4096 0x25b34c00000001 = 0x383a0000000001 := by decide +kernel

private theorem fail335 : rejected 54 27 0 0x25b34c00000001 = true ∧
    rejected 54 27 4 0x25b34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row335 : Rows 335 336 := single 335 ⟨step335, Or.inr fail335⟩

theorem page_320_336 : Rows 320 336 :=
  (join (join (join (join row320 row321) (join row322 row323)) (join (join row324 row325) (join row326 row327))) (join (join (join row328 row329) (join row330 row331)) (join (join row332 row333) (join row334 row335))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_320_336
