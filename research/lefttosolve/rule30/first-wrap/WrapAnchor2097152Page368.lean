prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step368 : walk 54 4096 0x32c20000000001 = 0x3fd39c00000001 := by decide +kernel

private theorem fail368 : rejected 54 27 0 0x32c20000000001 = true ∧
    rejected 54 27 4 0x32c20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row368 : Rows 368 369 := single 368 ⟨step368, Or.inr fail368⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step369 : walk 54 4096 0x3fd39c00000001 = 0x3eca1000000001 := by decide +kernel

private theorem fail369 : rejected 54 27 0 0x3fd39c00000001 = true ∧
    rejected 54 27 4 0x3fd39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row369 : Rows 369 370 := single 369 ⟨step369, Or.inr fail369⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step370 : walk 54 4096 0x3eca1000000001 = 0x1438ac00000001 := by decide +kernel

private theorem fail370 : rejected 54 27 0 0x3eca1000000001 = true ∧
    rejected 54 27 4 0x3eca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row370 : Rows 370 371 := single 370 ⟨step370, Or.inr fail370⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step371 : walk 54 4096 0x1438ac00000001 = 0x29e66000000001 := by decide +kernel

private theorem fail371 : rejected 54 27 0 0x1438ac00000001 = true ∧
    rejected 54 27 4 0x1438ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row371 : Rows 371 372 := single 371 ⟨step371, Or.inr fail371⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step372 : walk 54 4096 0x29e66000000001 = 0x36b43c00000001 := by decide +kernel

private theorem fail372 : rejected 54 27 0 0x29e66000000001 = true ∧
    rejected 54 27 4 0x29e66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row372 : Rows 372 373 := single 372 ⟨step372, Or.inr fail372⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step373 : walk 54 4096 0x36b43c00000001 = 0x1f5cb000000001 := by decide +kernel

private theorem fail373 : rejected 54 27 0 0x36b43c00000001 = true ∧
    rejected 54 27 4 0x36b43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row373 : Rows 373 374 := single 373 ⟨step373, Or.inr fail373⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step374 : walk 54 4096 0x1f5cb000000001 = 0x3a62cc00000001 := by decide +kernel

private theorem fail374 : rejected 54 27 0 0x1f5cb000000001 = true ∧
    rejected 54 27 4 0x1f5cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row374 : Rows 374 375 := single 374 ⟨step374, Or.inr fail374⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step375 : walk 54 4096 0x3a62cc00000001 = 0x3c98000000001 := by decide +kernel

private theorem fail375 : rejected 54 27 0 0x3a62cc00000001 = true ∧
    rejected 54 27 4 0x3a62cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row375 : Rows 375 376 := single 375 ⟨step375, Or.inr fail375⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step376 : walk 54 4096 0x3c98000000001 = 0x3fba1c00000001 := by decide +kernel

private theorem fail376 : rejected 54 27 0 0x3c98000000001 = true ∧
    rejected 54 27 4 0x3c98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row376 : Rows 376 377 := single 376 ⟨step376, Or.inr fail376⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step377 : walk 54 4096 0x3fba1c00000001 = 0x18a19000000001 := by decide +kernel

private theorem fail377 : rejected 54 27 0 0x3fba1c00000001 = true ∧
    rejected 54 27 4 0x3fba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row377 : Rows 377 378 := single 377 ⟨step377, Or.inr fail377⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step378 : walk 54 4096 0x18a19000000001 = 0xd8a2c00000001 := by decide +kernel

private theorem fail378 : rejected 54 27 0 0x18a19000000001 = true ∧
    rejected 54 27 4 0x18a19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row378 : Rows 378 379 := single 378 ⟨step378, Or.inr fail378⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step379 : walk 54 4096 0xd8a2c00000001 = 0x2f2ae000000001 := by decide +kernel

private theorem fail379 : rejected 54 27 0 0xd8a2c00000001 = true ∧
    rejected 54 27 4 0xd8a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row379 : Rows 379 380 := single 379 ⟨step379, Or.inr fail379⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step380 : walk 54 4096 0x2f2ae000000001 = 0x3febbc00000001 := by decide +kernel

private theorem fail380 : rejected 54 27 0 0x2f2ae000000001 = true ∧
    rejected 54 27 4 0x2f2ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row380 : Rows 380 381 := single 380 ⟨step380, Or.inr fail380⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step381 : walk 54 4096 0x3febbc00000001 = 0x31f33000000001 := by decide +kernel

private theorem fail381 : rejected 54 27 0 0x3febbc00000001 = true ∧
    rejected 54 27 4 0x3febbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row381 : Rows 381 382 := single 381 ⟨step381, Or.inr fail381⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step382 : walk 54 4096 0x31f33000000001 = 0x5094c00000001 := by decide +kernel

private theorem fail382 : rejected 54 27 0 0x31f33000000001 = true ∧
    rejected 54 27 4 0x31f33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row382 : Rows 382 383 := single 382 ⟨step382, Or.inr fail382⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step383 : walk 54 4096 0x5094c00000001 = 0x6000000000001 := by decide +kernel

private theorem fail383 : rejected 54 27 0 0x5094c00000001 = true ∧
    rejected 54 27 4 0x5094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row383 : Rows 383 384 := single 383 ⟨step383, Or.inr fail383⟩

theorem page_368_384 : Rows 368 384 :=
  (join (join (join (join row368 row369) (join row370 row371)) (join (join row372 row373) (join row374 row375))) (join (join (join row376 row377) (join row378 row379)) (join (join row380 row381) (join row382 row383))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_368_384
