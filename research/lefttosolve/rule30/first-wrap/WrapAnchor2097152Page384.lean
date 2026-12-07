prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step384 : walk 54 4096 0x6000000000001 = 0x31cd9c00000001 := by decide +kernel

private theorem fail384 : rejected 54 27 0 0x6000000000001 = true ∧
    rejected 54 27 4 0x6000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row384 : Rows 384 385 := single 384 ⟨step384, Or.inr fail384⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step385 : walk 54 4096 0x31cd9c00000001 = 0x3c581000000001 := by decide +kernel

private theorem fail385 : rejected 54 27 0 0x31cd9c00000001 = true ∧
    rejected 54 27 4 0x31cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row385 : Rows 385 386 := single 385 ⟨step385, Or.inr fail385⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step386 : walk 54 4096 0x3c581000000001 = 0x29d2ac00000001 := by decide +kernel

private theorem fail386 : rejected 54 27 0 0x3c581000000001 = true ∧
    rejected 54 27 4 0x3c581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row386 : Rows 386 387 := single 386 ⟨step386, Or.inr fail386⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step387 : walk 54 4096 0x29d2ac00000001 = 0x1fec6000000001 := by decide +kernel

private theorem fail387 : rejected 54 27 0 0x29d2ac00000001 = true ∧
    rejected 54 27 4 0x29d2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row387 : Rows 387 388 := single 387 ⟨step387, Or.inr fail387⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step388 : walk 54 4096 0x1fec6000000001 = 0x71e3c00000001 := by decide +kernel

private theorem fail388 : rejected 54 27 0 0x1fec6000000001 = true ∧
    rejected 54 27 4 0x1fec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row388 : Rows 388 389 := single 388 ⟨step388, Or.inr fail388⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step389 : walk 54 4096 0x71e3c00000001 = 0x3652b000000001 := by decide +kernel

private theorem fail389 : rejected 54 27 0 0x71e3c00000001 = true ∧
    rejected 54 27 4 0x71e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row389 : Rows 389 390 := single 389 ⟨step389, Or.inr fail389⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step390 : walk 54 4096 0x3652b000000001 = 0x2b88cc00000001 := by decide +kernel

private theorem fail390 : rejected 54 27 0 0x3652b000000001 = true ∧
    rejected 54 27 4 0x3652b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row390 : Rows 390 391 := single 390 ⟨step390, Or.inr fail390⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step391 : walk 54 4096 0x2b88cc00000001 = 0x10d38000000001 := by decide +kernel

private theorem fail391 : rejected 54 27 0 0x2b88cc00000001 = true ∧
    rejected 54 27 4 0x2b88cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row391 : Rows 391 392 := single 391 ⟨step391, Or.inr fail391⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step392 : walk 54 4096 0x10d38000000001 = 0xc381c00000001 := by decide +kernel

private theorem fail392 : rejected 54 27 0 0x10d38000000001 = true ∧
    rejected 54 27 4 0x10d38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row392 : Rows 392 393 := single 392 ⟨step392, Or.inr fail392⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step393 : walk 54 4096 0xc381c00000001 = 0x32439000000001 := by decide +kernel

private theorem fail393 : rejected 54 27 0 0xc381c00000001 = true ∧
    rejected 54 27 4 0xc381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row393 : Rows 393 394 := single 393 ⟨step393, Or.inr fail393⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step394 : walk 54 4096 0x32439000000001 = 0x3e702c00000001 := by decide +kernel

private theorem fail394 : rejected 54 27 0 0x32439000000001 = true ∧
    rejected 54 27 4 0x32439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row394 : Rows 394 395 := single 394 ⟨step394, Or.inr fail394⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step395 : walk 54 4096 0x3e702c00000001 = 0x359ce000000001 := by decide +kernel

private theorem fail395 : rejected 54 27 0 0x3e702c00000001 = true ∧
    rejected 54 27 4 0x3e702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row395 : Rows 395 396 := single 395 ⟨step395, Or.inr fail395⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step396 : walk 54 4096 0x359ce000000001 = 0x3481bc00000001 := by decide +kernel

private theorem fail396 : rejected 54 27 0 0x359ce000000001 = true ∧
    rejected 54 27 4 0x359ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row396 : Rows 396 397 := single 396 ⟨step396, Or.inr fail396⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step397 : walk 54 4096 0x3481bc00000001 = 0x262d3000000001 := by decide +kernel

private theorem fail397 : rejected 54 27 0 0x3481bc00000001 = true ∧
    rejected 54 27 4 0x3481bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row397 : Rows 397 398 := single 397 ⟨step397, Or.inr fail397⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step398 : walk 54 4096 0x262d3000000001 = 0x1cb34c00000001 := by decide +kernel

private theorem fail398 : rejected 54 27 0 0x262d3000000001 = true ∧
    rejected 54 27 4 0x262d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row398 : Rows 398 399 := single 398 ⟨step398, Or.inr fail398⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step399 : walk 54 4096 0x1cb34c00000001 = 0x2d3a0000000001 := by decide +kernel

private theorem fail399 : rejected 54 27 0 0x1cb34c00000001 = true ∧
    rejected 54 27 4 0x1cb34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row399 : Rows 399 400 := single 399 ⟨step399, Or.inr fail399⟩

theorem page_384_400 : Rows 384 400 :=
  (join (join (join (join row384 row385) (join row386 row387)) (join (join row388 row389) (join row390 row391))) (join (join (join row392 row393) (join row394 row395)) (join (join row396 row397) (join row398 row399))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_384_400
