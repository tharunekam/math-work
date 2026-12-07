prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step40 : walk 48 4096 0xcb8000000001 = 0xc01c00000001 := by decide +kernel

private theorem fail40 : rejected 48 24 0 0xcb8000000001 = true ∧
    rejected 48 24 4 0xcb8000000001 = true := by decide +kernel

private theorem row40 : Rows 40 41 := single 40 ⟨step40, Or.inr fail40⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step41 : walk 48 4096 0xc01c00000001 = 0x4b9000000001 := by decide +kernel

private theorem fail41 : rejected 48 24 0 0xc01c00000001 = true ∧
    rejected 48 24 4 0xc01c00000001 = true := by decide +kernel

private theorem row41 : Rows 41 42 := single 41 ⟨step41, Or.inr fail41⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step42 : walk 48 4096 0x4b9000000001 = 0x882c00000001 := by decide +kernel

private theorem fail42 : rejected 48 24 0 0x4b9000000001 = true ∧
    rejected 48 24 4 0x4b9000000001 = true := by decide +kernel

private theorem row42 : Rows 42 43 := single 42 ⟨step42, Or.inr fail42⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step43 : walk 48 4096 0x882c00000001 = 0xc4e000000001 := by decide +kernel

private theorem fail43 : rejected 48 24 0 0x882c00000001 = true ∧
    rejected 48 24 4 0x882c00000001 = true := by decide +kernel

private theorem row43 : Rows 43 44 := single 43 ⟨step43, Or.inr fail43⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step44 : walk 48 4096 0xc4e000000001 = 0x29bc00000001 := by decide +kernel

private theorem fail44 : rejected 48 24 0 0xc4e000000001 = true ∧
    rejected 48 24 4 0xc4e000000001 = true := by decide +kernel

private theorem row44 : Rows 44 45 := single 44 ⟨step44, Or.inr fail44⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step45 : walk 48 4096 0x29bc00000001 = 0x953000000001 := by decide +kernel

private theorem fail45 : rejected 48 24 0 0x29bc00000001 = true ∧
    rejected 48 24 4 0x29bc00000001 = true := by decide +kernel

private theorem row45 : Rows 45 46 := single 45 ⟨step45, Or.inr fail45⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step46 : walk 48 4096 0x953000000001 = 0x4b4c00000001 := by decide +kernel

private theorem fail46 : rejected 48 24 0 0x953000000001 = true ∧
    rejected 48 24 4 0x953000000001 = true := by decide +kernel

private theorem row46 : Rows 46 47 := single 46 ⟨step46, Or.inr fail46⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step47 : walk 48 4096 0x4b4c00000001 = 0xc20000000001 := by decide +kernel

private theorem fail47 : rejected 48 24 0 0x4b4c00000001 = true ∧
    rejected 48 24 4 0x4b4c00000001 = true := by decide +kernel

private theorem row47 : Rows 47 48 := single 47 ⟨step47, Or.inr fail47⟩

theorem page_40_48 : Rows 40 48 :=
  (join (join (join row40 row41) (join row42 row43)) (join (join row44 row45) (join row46 row47)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_40_48
