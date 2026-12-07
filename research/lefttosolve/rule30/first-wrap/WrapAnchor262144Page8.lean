prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step8 : walk 48 4096 0xd38000000001 = 0x381c00000001 := by decide +kernel

private theorem fail8 : rejected 48 24 0 0xd38000000001 = true ∧
    rejected 48 24 4 0xd38000000001 = true := by decide +kernel

private theorem row8 : Rows 8 9 := single 8 ⟨step8, Or.inr fail8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step9 : walk 48 4096 0x381c00000001 = 0x439000000001 := by decide +kernel

private theorem fail9 : rejected 48 24 0 0x381c00000001 = true ∧
    rejected 48 24 4 0x381c00000001 = true := by decide +kernel

private theorem row9 : Rows 9 10 := single 9 ⟨step9, Or.inr fail9⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step10 : walk 48 4096 0x439000000001 = 0x702c00000001 := by decide +kernel

private theorem fail10 : rejected 48 24 0 0x439000000001 = true ∧
    rejected 48 24 4 0x439000000001 = true := by decide +kernel

private theorem row10 : Rows 10 11 := single 10 ⟨step10, Or.inr fail10⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step11 : walk 48 4096 0x702c00000001 = 0x9ce000000001 := by decide +kernel

private theorem fail11 : rejected 48 24 0 0x702c00000001 = true ∧
    rejected 48 24 4 0x702c00000001 = true := by decide +kernel

private theorem row11 : Rows 11 12 := single 11 ⟨step11, Or.inr fail11⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step12 : walk 48 4096 0x9ce000000001 = 0x81bc00000001 := by decide +kernel

private theorem fail12 : rejected 48 24 0 0x9ce000000001 = true ∧
    rejected 48 24 4 0x9ce000000001 = true := by decide +kernel

private theorem row12 : Rows 12 13 := single 12 ⟨step12, Or.inr fail12⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step13 : walk 48 4096 0x81bc00000001 = 0x2d3000000001 := by decide +kernel

private theorem fail13 : rejected 48 24 0 0x81bc00000001 = true ∧
    rejected 48 24 4 0x81bc00000001 = true := by decide +kernel

private theorem row13 : Rows 13 14 := single 13 ⟨step13, Or.inr fail13⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step14 : walk 48 4096 0x2d3000000001 = 0xb34c00000001 := by decide +kernel

private theorem fail14 : rejected 48 24 0 0x2d3000000001 = true ∧
    rejected 48 24 4 0x2d3000000001 = true := by decide +kernel

private theorem row14 : Rows 14 15 := single 14 ⟨step14, Or.inr fail14⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step15 : walk 48 4096 0xb34c00000001 = 0x3a0000000001 := by decide +kernel

private theorem fail15 : rejected 48 24 0 0xb34c00000001 = true ∧
    rejected 48 24 4 0xb34c00000001 = true := by decide +kernel

private theorem row15 : Rows 15 16 := single 15 ⟨step15, Or.inr fail15⟩

theorem page_8_16 : Rows 8 16 :=
  (join (join (join row8 row9) (join row10 row11)) (join (join row12 row13) (join row14 row15)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_8_16
