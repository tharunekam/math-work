prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step32 : walk 48 4096 0x780000000001 = 0x959c00000001 := by decide +kernel

private theorem fail32 : rejected 48 24 0 0x780000000001 = true ∧
    rejected 48 24 4 0x780000000001 = true := by decide +kernel

private theorem row32 : Rows 32 33 := single 32 ⟨step32, Or.inr fail32⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step33 : walk 48 4096 0x959c00000001 = 0x401000000001 := by decide +kernel

private theorem fail33 : rejected 48 24 0 0x959c00000001 = true ∧
    rejected 48 24 4 0x959c00000001 = true := by decide +kernel

private theorem row33 : Rows 33 34 := single 33 ⟨step33, Or.inr fail33⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step34 : walk 48 4096 0x401000000001 = 0x3aac00000001 := by decide +kernel

private theorem fail34 : rejected 48 24 0 0x401000000001 = true ∧
    rejected 48 24 4 0x401000000001 = true := by decide +kernel

private theorem row34 : Rows 34 35 := single 34 ⟨step34, Or.inr fail34⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step35 : walk 48 4096 0x3aac00000001 = 0x746000000001 := by decide +kernel

private theorem fail35 : rejected 48 24 0 0x3aac00000001 = true ∧
    rejected 48 24 4 0x3aac00000001 = true := by decide +kernel

private theorem row35 : Rows 35 36 := single 35 ⟨step35, Or.inr fail35⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step36 : walk 48 4096 0x746000000001 = 0x263c00000001 := by decide +kernel

private theorem fail36 : rejected 48 24 0 0x746000000001 = true ∧
    rejected 48 24 4 0x746000000001 = true := by decide +kernel

private theorem row36 : Rows 36 37 := single 36 ⟨step36, Or.inr fail36⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step37 : walk 48 4096 0x263c00000001 = 0xfab000000001 := by decide +kernel

private theorem fail37 : rejected 48 24 0 0x263c00000001 = true ∧
    rejected 48 24 4 0x263c00000001 = true := by decide +kernel

private theorem row37 : Rows 37 38 := single 37 ⟨step37, Or.inr fail37⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step38 : walk 48 4096 0xfab000000001 = 0x10cc00000001 := by decide +kernel

private theorem fail38 : rejected 48 24 0 0xfab000000001 = true ∧
    rejected 48 24 4 0xfab000000001 = true := by decide +kernel

private theorem row38 : Rows 38 39 := single 38 ⟨step38, Or.inr fail38⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step39 : walk 48 4096 0x10cc00000001 = 0xcb8000000001 := by decide +kernel

private theorem fail39 : rejected 48 24 0 0x10cc00000001 = true ∧
    rejected 48 24 4 0x10cc00000001 = true := by decide +kernel

private theorem row39 : Rows 39 40 := single 39 ⟨step39, Or.inr fail39⟩

theorem page_32_40 : Rows 32 40 :=
  (join (join (join row32 row33) (join row34 row35)) (join (join row36 row37) (join row38 row39)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_32_40
