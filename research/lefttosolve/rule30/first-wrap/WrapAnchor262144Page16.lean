prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step16 : walk 48 4096 0x3a0000000001 = 0xb9c00000001 := by decide +kernel

private theorem fail16 : rejected 48 24 0 0x3a0000000001 = true ∧
    rejected 48 24 4 0x3a0000000001 = true := by decide +kernel

private theorem row16 : Rows 16 17 := single 16 ⟨step16, Or.inr fail16⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step17 : walk 48 4096 0xb9c00000001 = 0xb21000000001 := by decide +kernel

private theorem fail17 : rejected 48 24 0 0xb9c00000001 = true ∧
    rejected 48 24 4 0xb9c00000001 = true := by decide +kernel

private theorem row17 : Rows 17 18 := single 17 ⟨step17, Or.inr fail17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step18 : walk 48 4096 0xb21000000001 = 0xa0ac00000001 := by decide +kernel

private theorem fail18 : rejected 48 24 0 0xb21000000001 = true ∧
    rejected 48 24 4 0xb21000000001 = true := by decide +kernel

private theorem row18 : Rows 18 19 := single 18 ⟨step18, Or.inr fail18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step19 : walk 48 4096 0xa0ac00000001 = 0xee6000000001 := by decide +kernel

private theorem fail19 : rejected 48 24 0 0xa0ac00000001 = true ∧
    rejected 48 24 4 0xa0ac00000001 = true := by decide +kernel

private theorem row19 : Rows 19 20 := single 19 ⟨step19, Or.inr fail19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step20 : walk 48 4096 0xee6000000001 = 0x1c3c00000001 := by decide +kernel

private theorem fail20 : rejected 48 24 0 0xee6000000001 = true ∧
    rejected 48 24 4 0xee6000000001 = true := by decide +kernel

private theorem row20 : Rows 20 21 := single 20 ⟨step20, Or.inr fail20⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step21 : walk 48 4096 0x1c3c00000001 = 0xf4b000000001 := by decide +kernel

private theorem fail21 : rejected 48 24 0 0x1c3c00000001 = true ∧
    rejected 48 24 4 0x1c3c00000001 = true := by decide +kernel

private theorem row21 : Rows 21 22 := single 21 ⟨step21, Or.inr fail21⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step22 : walk 48 4096 0xf4b000000001 = 0xcacc00000001 := by decide +kernel

private theorem fail22 : rejected 48 24 0 0xf4b000000001 = true ∧
    rejected 48 24 4 0xf4b000000001 = true := by decide +kernel

private theorem row22 : Rows 22 23 := single 22 ⟨step22, Or.inr fail22⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step23 : walk 48 4096 0xcacc00000001 = 0x218000000001 := by decide +kernel

private theorem fail23 : rejected 48 24 0 0xcacc00000001 = true ∧
    rejected 48 24 4 0xcacc00000001 = true := by decide +kernel

private theorem row23 : Rows 23 24 := single 23 ⟨step23, Or.inr fail23⟩

theorem page_16_24 : Rows 16 24 :=
  (join (join (join row16 row17) (join row18 row19)) (join (join row20 row21) (join row22 row23)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_16_24
