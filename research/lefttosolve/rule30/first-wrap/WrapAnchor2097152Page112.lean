prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step112 : walk 54 4096 0x1ac20000000001 = 0x27d39c00000001 := by decide +kernel

private theorem fail112 : rejected 54 27 0 0x1ac20000000001 = true ∧
    rejected 54 27 4 0x1ac20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row112 : Rows 112 113 := single 112 ⟨step112, Or.inr fail112⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step113 : walk 54 4096 0x27d39c00000001 = 0x6ca1000000001 := by decide +kernel

private theorem fail113 : rejected 54 27 0 0x27d39c00000001 = true ∧
    rejected 54 27 4 0x27d39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row113 : Rows 113 114 := single 113 ⟨step113, Or.inr fail113⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step114 : walk 54 4096 0x6ca1000000001 = 0x3c38ac00000001 := by decide +kernel

private theorem fail114 : rejected 54 27 0 0x6ca1000000001 = true ∧
    rejected 54 27 4 0x6ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row114 : Rows 114 115 := single 114 ⟨step114, Or.inr fail114⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step115 : walk 54 4096 0x3c38ac00000001 = 0x31e66000000001 := by decide +kernel

private theorem fail115 : rejected 54 27 0 0x3c38ac00000001 = true ∧
    rejected 54 27 4 0x3c38ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row115 : Rows 115 116 := single 115 ⟨step115, Or.inr fail115⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step116 : walk 54 4096 0x31e66000000001 = 0x1eb43c00000001 := by decide +kernel

private theorem fail116 : rejected 54 27 0 0x31e66000000001 = true ∧
    rejected 54 27 4 0x31e66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row116 : Rows 116 117 := single 116 ⟨step116, Or.inr fail116⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step117 : walk 54 4096 0x1eb43c00000001 = 0x175cb000000001 := by decide +kernel

private theorem fail117 : rejected 54 27 0 0x1eb43c00000001 = true ∧
    rejected 54 27 4 0x1eb43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row117 : Rows 117 118 := single 117 ⟨step117, Or.inr fail117⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step118 : walk 54 4096 0x175cb000000001 = 0x3262cc00000001 := by decide +kernel

private theorem fail118 : rejected 54 27 0 0x175cb000000001 = true ∧
    rejected 54 27 4 0x175cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row118 : Rows 118 119 := single 118 ⟨step118, Or.inr fail118⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step119 : walk 54 4096 0x3262cc00000001 = 0x1bc98000000001 := by decide +kernel

private theorem fail119 : rejected 54 27 0 0x3262cc00000001 = true ∧
    rejected 54 27 4 0x3262cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row119 : Rows 119 120 := single 119 ⟨step119, Or.inr fail119⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step120 : walk 54 4096 0x1bc98000000001 = 0x37ba1c00000001 := by decide +kernel

private theorem fail120 : rejected 54 27 0 0x1bc98000000001 = true ∧
    rejected 54 27 4 0x1bc98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row120 : Rows 120 121 := single 120 ⟨step120, Or.inr fail120⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step121 : walk 54 4096 0x37ba1c00000001 = 0x20a19000000001 := by decide +kernel

private theorem fail121 : rejected 54 27 0 0x37ba1c00000001 = true ∧
    rejected 54 27 4 0x37ba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row121 : Rows 121 122 := single 121 ⟨step121, Or.inr fail121⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step122 : walk 54 4096 0x20a19000000001 = 0x258a2c00000001 := by decide +kernel

private theorem fail122 : rejected 54 27 0 0x20a19000000001 = true ∧
    rejected 54 27 4 0x20a19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row122 : Rows 122 123 := single 122 ⟨step122, Or.inr fail122⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step123 : walk 54 4096 0x258a2c00000001 = 0x372ae000000001 := by decide +kernel

private theorem fail123 : rejected 54 27 0 0x258a2c00000001 = true ∧
    rejected 54 27 4 0x258a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row123 : Rows 123 124 := single 123 ⟨step123, Or.inr fail123⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step124 : walk 54 4096 0x372ae000000001 = 0x27ebbc00000001 := by decide +kernel

private theorem fail124 : rejected 54 27 0 0x372ae000000001 = true ∧
    rejected 54 27 4 0x372ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row124 : Rows 124 125 := single 124 ⟨step124, Or.inr fail124⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step125 : walk 54 4096 0x27ebbc00000001 = 0x39f33000000001 := by decide +kernel

private theorem fail125 : rejected 54 27 0 0x27ebbc00000001 = true ∧
    rejected 54 27 4 0x27ebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row125 : Rows 125 126 := single 125 ⟨step125, Or.inr fail125⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step126 : walk 54 4096 0x39f33000000001 = 0x1d094c00000001 := by decide +kernel

private theorem fail126 : rejected 54 27 0 0x39f33000000001 = true ∧
    rejected 54 27 4 0x39f33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row126 : Rows 126 127 := single 126 ⟨step126, Or.inr fail126⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step127 : walk 54 4096 0x1d094c00000001 = 0x1e000000000001 := by decide +kernel

private theorem fail127 : rejected 54 27 0 0x1d094c00000001 = true ∧
    rejected 54 27 4 0x1d094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row127 : Rows 127 128 := single 127 ⟨step127, Or.inr fail127⟩

theorem page_112_128 : Rows 112 128 :=
  (join (join (join (join row112 row113) (join row114 row115)) (join (join row116 row117) (join row118 row119))) (join (join (join row120 row121) (join row122 row123)) (join (join row124 row125) (join row126 row127))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_112_128
