prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step0 : walk 48 4096 0x1 = 0xcd9c00000001 := by decide +kernel

private theorem row0 : Rows 0 1 := single 0 ⟨step0, Or.inl rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step1 : walk 48 4096 0xcd9c00000001 = 0x581000000001 := by decide +kernel

private theorem fail1 : rejected 48 24 0 0xcd9c00000001 = true ∧
    rejected 48 24 4 0xcd9c00000001 = true := by decide +kernel

private theorem row1 : Rows 1 2 := single 1 ⟨step1, Or.inr fail1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step2 : walk 48 4096 0x581000000001 = 0xd2ac00000001 := by decide +kernel

private theorem fail2 : rejected 48 24 0 0x581000000001 = true ∧
    rejected 48 24 4 0x581000000001 = true := by decide +kernel

private theorem row2 : Rows 2 3 := single 2 ⟨step2, Or.inr fail2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step3 : walk 48 4096 0xd2ac00000001 = 0xec6000000001 := by decide +kernel

private theorem fail3 : rejected 48 24 0 0xd2ac00000001 = true ∧
    rejected 48 24 4 0xd2ac00000001 = true := by decide +kernel

private theorem row3 : Rows 3 4 := single 3 ⟨step3, Or.inr fail3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step4 : walk 48 4096 0xec6000000001 = 0x1e3c00000001 := by decide +kernel

private theorem fail4 : rejected 48 24 0 0xec6000000001 = true ∧
    rejected 48 24 4 0xec6000000001 = true := by decide +kernel

private theorem row4 : Rows 4 5 := single 4 ⟨step4, Or.inr fail4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step5 : walk 48 4096 0x1e3c00000001 = 0x52b000000001 := by decide +kernel

private theorem fail5 : rejected 48 24 0 0x1e3c00000001 = true ∧
    rejected 48 24 4 0x1e3c00000001 = true := by decide +kernel

private theorem row5 : Rows 5 6 := single 5 ⟨step5, Or.inr fail5⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step6 : walk 48 4096 0x52b000000001 = 0x88cc00000001 := by decide +kernel

private theorem fail6 : rejected 48 24 0 0x52b000000001 = true ∧
    rejected 48 24 4 0x52b000000001 = true := by decide +kernel

private theorem row6 : Rows 6 7 := single 6 ⟨step6, Or.inr fail6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step7 : walk 48 4096 0x88cc00000001 = 0xd38000000001 := by decide +kernel

private theorem fail7 : rejected 48 24 0 0x88cc00000001 = true ∧
    rejected 48 24 4 0x88cc00000001 = true := by decide +kernel

private theorem row7 : Rows 7 8 := single 7 ⟨step7, Or.inr fail7⟩

theorem page_0_8 : Rows 0 8 :=
  (join (join (join row0 row1) (join row2 row3)) (join (join row4 row5) (join row6 row7)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_0_8
