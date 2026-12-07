prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step32 : walk 54 4096 0xf780000000001 = 0x21959c00000001 := by decide +kernel

private theorem fail32 : rejected 54 27 0 0xf780000000001 = true ∧
    rejected 54 27 4 0xf780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row32 : Rows 32 33 := single 32 ⟨step32, Or.inr fail32⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step33 : walk 54 4096 0x21959c00000001 = 0x10401000000001 := by decide +kernel

private theorem fail33 : rejected 54 27 0 0x21959c00000001 = true ∧
    rejected 54 27 4 0x21959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row33 : Rows 33 34 := single 33 ⟨step33, Or.inr fail33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step34 : walk 54 4096 0x10401000000001 = 0x333aac00000001 := by decide +kernel

private theorem fail34 : rejected 54 27 0 0x10401000000001 = true ∧
    rejected 54 27 4 0x10401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row34 : Rows 34 35 := single 34 ⟨step34, Or.inr fail34⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step35 : walk 54 4096 0x333aac00000001 = 0x17746000000001 := by decide +kernel

private theorem fail35 : rejected 54 27 0 0x333aac00000001 = true ∧
    rejected 54 27 4 0x333aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row35 : Rows 35 36 := single 35 ⟨step35, Or.inr fail35⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step36 : walk 54 4096 0x17746000000001 = 0x13263c00000001 := by decide +kernel

private theorem fail36 : rejected 54 27 0 0x17746000000001 = true ∧
    rejected 54 27 4 0x17746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row36 : Rows 36 37 := single 36 ⟨step36, Or.inr fail36⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step37 : walk 54 4096 0x13263c00000001 = 0x2bfab000000001 := by decide +kernel

private theorem fail37 : rejected 54 27 0 0x13263c00000001 = true ∧
    rejected 54 27 4 0x13263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row37 : Rows 37 38 := single 37 ⟨step37, Or.inr fail37⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step38 : walk 54 4096 0x2bfab000000001 = 0x3110cc00000001 := by decide +kernel

private theorem fail38 : rejected 54 27 0 0x2bfab000000001 = true ∧
    rejected 54 27 4 0x2bfab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row38 : Rows 38 39 := single 38 ⟨step38, Or.inr fail38⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step39 : walk 54 4096 0x3110cc00000001 = 0x3bcb8000000001 := by decide +kernel

private theorem fail39 : rejected 54 27 0 0x3110cc00000001 = true ∧
    rejected 54 27 4 0x3110cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row39 : Rows 39 40 := single 39 ⟨step39, Or.inr fail39⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step40 : walk 54 4096 0x3bcb8000000001 = 0x29c01c00000001 := by decide +kernel

private theorem fail40 : rejected 54 27 0 0x3bcb8000000001 = true ∧
    rejected 54 27 4 0x3bcb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row40 : Rows 40 41 := single 40 ⟨step40, Or.inr fail40⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step41 : walk 54 4096 0x29c01c00000001 = 0x174b9000000001 := by decide +kernel

private theorem fail41 : rejected 54 27 0 0x29c01c00000001 = true ∧
    rejected 54 27 4 0x29c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row41 : Rows 41 42 := single 41 ⟨step41, Or.inr fail41⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step42 : walk 54 4096 0x174b9000000001 = 0x39882c00000001 := by decide +kernel

private theorem fail42 : rejected 54 27 0 0x174b9000000001 = true ∧
    rejected 54 27 4 0x174b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row42 : Rows 42 43 := single 42 ⟨step42, Or.inr fail42⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step43 : walk 54 4096 0x39882c00000001 = 0x8c4e000000001 := by decide +kernel

private theorem fail43 : rejected 54 27 0 0x39882c00000001 = true ∧
    rejected 54 27 4 0x39882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row43 : Rows 43 44 := single 43 ⟨step43, Or.inr fail43⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step44 : walk 54 4096 0x8c4e000000001 = 0x2a29bc00000001 := by decide +kernel

private theorem fail44 : rejected 54 27 0 0x8c4e000000001 = true ∧
    rejected 54 27 4 0x8c4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row44 : Rows 44 45 := single 44 ⟨step44, Or.inr fail44⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step45 : walk 54 4096 0x2a29bc00000001 = 0x24953000000001 := by decide +kernel

private theorem fail45 : rejected 54 27 0 0x2a29bc00000001 = true ∧
    rejected 54 27 4 0x2a29bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row45 : Rows 45 46 := single 45 ⟨step45, Or.inr fail45⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step46 : walk 54 4096 0x24953000000001 = 0x2d4b4c00000001 := by decide +kernel

private theorem fail46 : rejected 54 27 0 0x24953000000001 = true ∧
    rejected 54 27 4 0x24953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row46 : Rows 46 47 := single 46 ⟨step46, Or.inr fail46⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step47 : walk 54 4096 0x2d4b4c00000001 = 0xdc20000000001 := by decide +kernel

private theorem fail47 : rejected 54 27 0 0x2d4b4c00000001 = true ∧
    rejected 54 27 4 0x2d4b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row47 : Rows 47 48 := single 47 ⟨step47, Or.inr fail47⟩

theorem page_32_48 : Rows 32 48 :=
  (join (join (join (join row32 row33) (join row34 row35)) (join (join row36 row37) (join row38 row39))) (join (join (join row40 row41) (join row42 row43)) (join (join row44 row45) (join row46 row47))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_32_48
