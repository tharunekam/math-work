prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step352 : walk 54 4096 0x3c780000000001 = 0x36959c00000001 := by decide +kernel

private theorem fail352 : rejected 54 27 0 0x3c780000000001 = true ∧
    rejected 54 27 4 0x3c780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row352 : Rows 352 353 := single 352 ⟨step352, Or.inr fail352⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step353 : walk 54 4096 0x36959c00000001 = 0x3f401000000001 := by decide +kernel

private theorem fail353 : rejected 54 27 0 0x36959c00000001 = true ∧
    rejected 54 27 4 0x36959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row353 : Rows 353 354 := single 353 ⟨step353, Or.inr fail353⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step354 : walk 54 4096 0x3f401000000001 = 0x1a3aac00000001 := by decide +kernel

private theorem fail354 : rejected 54 27 0 0x3f401000000001 = true ∧
    rejected 54 27 4 0x3f401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row354 : Rows 354 355 := single 354 ⟨step354, Or.inr fail354⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step355 : walk 54 4096 0x1a3aac00000001 = 0x1c746000000001 := by decide +kernel

private theorem fail355 : rejected 54 27 0 0x1a3aac00000001 = true ∧
    rejected 54 27 4 0x1a3aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row355 : Rows 355 356 := single 355 ⟨step355, Or.inr fail355⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step356 : walk 54 4096 0x1c746000000001 = 0x263c00000001 := by decide +kernel

private theorem fail356 : rejected 54 27 0 0x1c746000000001 = true ∧
    rejected 54 27 4 0x1c746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row356 : Rows 356 357 := single 356 ⟨step356, Or.inr fail356⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step357 : walk 54 4096 0x263c00000001 = 0x18fab000000001 := by decide +kernel

private theorem fail357 : rejected 54 27 0 0x263c00000001 = true ∧
    rejected 54 27 4 0x263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row357 : Rows 357 358 := single 357 ⟨step357, Or.inr fail357⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step358 : walk 54 4096 0x18fab000000001 = 0x1010cc00000001 := by decide +kernel

private theorem fail358 : rejected 54 27 0 0x18fab000000001 = true ∧
    rejected 54 27 4 0x18fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row358 : Rows 358 359 := single 358 ⟨step358, Or.inr fail358⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step359 : walk 54 4096 0x1010cc00000001 = 0xcb8000000001 := by decide +kernel

private theorem fail359 : rejected 54 27 0 0x1010cc00000001 = true ∧
    rejected 54 27 4 0x1010cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row359 : Rows 359 360 := single 359 ⟨step359, Or.inr fail359⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step360 : walk 54 4096 0xcb8000000001 = 0x28c01c00000001 := by decide +kernel

private theorem fail360 : rejected 54 27 0 0xcb8000000001 = true ∧
    rejected 54 27 4 0xcb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row360 : Rows 360 361 := single 360 ⟨step360, Or.inr fail360⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step361 : walk 54 4096 0x28c01c00000001 = 0x3a4b9000000001 := by decide +kernel

private theorem fail361 : rejected 54 27 0 0x28c01c00000001 = true ∧
    rejected 54 27 4 0x28c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row361 : Rows 361 362 := single 361 ⟨step361, Or.inr fail361⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step362 : walk 54 4096 0x3a4b9000000001 = 0x2882c00000001 := by decide +kernel

private theorem fail362 : rejected 54 27 0 0x3a4b9000000001 = true ∧
    rejected 54 27 4 0x3a4b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row362 : Rows 362 363 := single 362 ⟨step362, Or.inr fail362⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step363 : walk 54 4096 0x2882c00000001 = 0x5c4e000000001 := by decide +kernel

private theorem fail363 : rejected 54 27 0 0x2882c00000001 = true ∧
    rejected 54 27 4 0x2882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row363 : Rows 363 364 := single 363 ⟨step363, Or.inr fail363⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step364 : walk 54 4096 0x5c4e000000001 = 0x1b29bc00000001 := by decide +kernel

private theorem fail364 : rejected 54 27 0 0x5c4e000000001 = true ∧
    rejected 54 27 4 0x5c4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row364 : Rows 364 365 := single 364 ⟨step364, Or.inr fail364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step365 : walk 54 4096 0x1b29bc00000001 = 0x35953000000001 := by decide +kernel

private theorem fail365 : rejected 54 27 0 0x1b29bc00000001 = true ∧
    rejected 54 27 4 0x1b29bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row365 : Rows 365 366 := single 365 ⟨step365, Or.inr fail365⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step366 : walk 54 4096 0x35953000000001 = 0x84b4c00000001 := by decide +kernel

private theorem fail366 : rejected 54 27 0 0x35953000000001 = true ∧
    rejected 54 27 4 0x35953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row366 : Rows 366 367 := single 366 ⟨step366, Or.inr fail366⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step367 : walk 54 4096 0x84b4c00000001 = 0x32c20000000001 := by decide +kernel

private theorem fail367 : rejected 54 27 0 0x84b4c00000001 = true ∧
    rejected 54 27 4 0x84b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row367 : Rows 367 368 := single 367 ⟨step367, Or.inr fail367⟩

theorem page_352_368 : Rows 352 368 :=
  (join (join (join (join row352 row353) (join row354 row355)) (join (join row356 row357) (join row358 row359))) (join (join (join row360 row361) (join row362 row363)) (join (join row364 row365) (join row366 row367))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_352_368
