prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step16 : walk 54 4096 0x173a0000000001 = 0x2c0b9c00000001 := by decide +kernel

private theorem fail16 : rejected 54 27 0 0x173a0000000001 = true ∧
    rejected 54 27 4 0x173a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row16 : Rows 16 17 := single 16 ⟨step16, Or.inr fail16⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step17 : walk 54 4096 0x2c0b9c00000001 = 0xcb21000000001 := by decide +kernel

private theorem fail17 : rejected 54 27 0 0x2c0b9c00000001 = true ∧
    rejected 54 27 4 0x2c0b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row17 : Rows 17 18 := single 17 ⟨step17, Or.inr fail17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step18 : walk 54 4096 0xcb21000000001 = 0x11a0ac00000001 := by decide +kernel

private theorem fail18 : rejected 54 27 0 0xcb21000000001 = true ∧
    rejected 54 27 4 0xcb21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row18 : Rows 18 19 := single 18 ⟨step18, Or.inr fail18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step19 : walk 54 4096 0x11a0ac00000001 = 0x31ee6000000001 := by decide +kernel

private theorem fail19 : rejected 54 27 0 0x11a0ac00000001 = true ∧
    rejected 54 27 4 0x11a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row19 : Rows 19 20 := single 19 ⟨step19, Or.inr fail19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step20 : walk 54 4096 0x31ee6000000001 = 0x3e1c3c00000001 := by decide +kernel

private theorem fail20 : rejected 54 27 0 0x31ee6000000001 = true ∧
    rejected 54 27 4 0x31ee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row20 : Rows 20 21 := single 20 ⟨step20, Or.inr fail20⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step21 : walk 54 4096 0x3e1c3c00000001 = 0x33f4b000000001 := by decide +kernel

private theorem fail21 : rejected 54 27 0 0x3e1c3c00000001 = true ∧
    rejected 54 27 4 0x3e1c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row21 : Rows 21 22 := single 21 ⟨step21, Or.inr fail21⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step22 : walk 54 4096 0x33f4b000000001 = 0x2ccacc00000001 := by decide +kernel

private theorem fail22 : rejected 54 27 0 0x33f4b000000001 = true ∧
    rejected 54 27 4 0x33f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row22 : Rows 22 23 := single 22 ⟨step22, Or.inr fail22⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step23 : walk 54 4096 0x2ccacc00000001 = 0x20218000000001 := by decide +kernel

private theorem fail23 : rejected 54 27 0 0x2ccacc00000001 = true ∧
    rejected 54 27 4 0x2ccacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row23 : Rows 23 24 := single 23 ⟨step23, Or.inr fail23⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step24 : walk 54 4096 0x20218000000001 = 0x2b821c00000001 := by decide +kernel

private theorem fail24 : rejected 54 27 0 0x20218000000001 = true ∧
    rejected 54 27 4 0x20218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row24 : Rows 24 25 := single 24 ⟨step24, Or.inr fail24⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step25 : walk 54 4096 0x2b821c00000001 = 0x2a099000000001 := by decide +kernel

private theorem fail25 : rejected 54 27 0 0x2b821c00000001 = true ∧
    rejected 54 27 4 0x2b821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row25 : Rows 25 26 := single 25 ⟨step25, Or.inr fail25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step26 : walk 54 4096 0x2a099000000001 = 0x1922c00000001 := by decide +kernel

private theorem fail26 : rejected 54 27 0 0x2a099000000001 = true ∧
    rejected 54 27 4 0x2a099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row26 : Rows 26 27 := single 26 ⟨step26, Or.inr fail26⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step27 : walk 54 4096 0x1922c00000001 = 0x2d42e000000001 := by decide +kernel

private theorem fail27 : rejected 54 27 0 0x1922c00000001 = true ∧
    rejected 54 27 4 0x1922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row27 : Rows 27 28 := single 27 ⟨step27, Or.inr fail27⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step28 : walk 54 4096 0x2d42e000000001 = 0x2ed3bc00000001 := by decide +kernel

private theorem fail28 : rejected 54 27 0 0x2d42e000000001 = true ∧
    rejected 54 27 4 0x2d42e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row28 : Rows 28 29 := single 28 ⟨step28, Or.inr fail28⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step29 : walk 54 4096 0x2ed3bc00000001 = 0x7db3000000001 := by decide +kernel

private theorem fail29 : rejected 54 27 0 0x2ed3bc00000001 = true ∧
    rejected 54 27 4 0x2ed3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row29 : Rows 29 30 := single 29 ⟨step29, Or.inr fail29⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step30 : walk 54 4096 0x7db3000000001 = 0x29114c00000001 := by decide +kernel

private theorem fail30 : rejected 54 27 0 0x7db3000000001 = true ∧
    rejected 54 27 4 0x7db3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row30 : Rows 30 31 := single 30 ⟨step30, Or.inr fail30⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step31 : walk 54 4096 0x29114c00000001 = 0xf780000000001 := by decide +kernel

private theorem fail31 : rejected 54 27 0 0x29114c00000001 = true ∧
    rejected 54 27 4 0x29114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row31 : Rows 31 32 := single 31 ⟨step31, Or.inr fail31⟩

theorem page_16_32 : Rows 16 32 :=
  (join (join (join (join row16 row17) (join row18 row19)) (join (join row20 row21) (join row22 row23))) (join (join (join row24 row25) (join row26 row27)) (join (join row28 row29) (join row30 row31))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_16_32
