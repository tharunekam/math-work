prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step24 : walk 48 4096 0x218000000001 = 0x821c00000001 := by decide +kernel

private theorem fail24 : rejected 48 24 0 0x218000000001 = true ∧
    rejected 48 24 4 0x218000000001 = true := by decide +kernel

private theorem row24 : Rows 24 25 := single 24 ⟨step24, Or.inr fail24⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step25 : walk 48 4096 0x821c00000001 = 0x99000000001 := by decide +kernel

private theorem fail25 : rejected 48 24 0 0x821c00000001 = true ∧
    rejected 48 24 4 0x821c00000001 = true := by decide +kernel

private theorem row25 : Rows 25 26 := single 25 ⟨step25, Or.inr fail25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step26 : walk 48 4096 0x99000000001 = 0x922c00000001 := by decide +kernel

private theorem fail26 : rejected 48 24 0 0x99000000001 = true ∧
    rejected 48 24 4 0x99000000001 = true := by decide +kernel

private theorem row26 : Rows 26 27 := single 26 ⟨step26, Or.inr fail26⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step27 : walk 48 4096 0x922c00000001 = 0x42e000000001 := by decide +kernel

private theorem fail27 : rejected 48 24 0 0x922c00000001 = true ∧
    rejected 48 24 4 0x922c00000001 = true := by decide +kernel

private theorem row27 : Rows 27 28 := single 27 ⟨step27, Or.inr fail27⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step28 : walk 48 4096 0x42e000000001 = 0xd3bc00000001 := by decide +kernel

private theorem fail28 : rejected 48 24 0 0x42e000000001 = true ∧
    rejected 48 24 4 0x42e000000001 = true := by decide +kernel

private theorem row28 : Rows 28 29 := single 28 ⟨step28, Or.inr fail28⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step29 : walk 48 4096 0xd3bc00000001 = 0xdb3000000001 := by decide +kernel

private theorem fail29 : rejected 48 24 0 0xd3bc00000001 = true ∧
    rejected 48 24 4 0xd3bc00000001 = true := by decide +kernel

private theorem row29 : Rows 29 30 := single 29 ⟨step29, Or.inr fail29⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step30 : walk 48 4096 0xdb3000000001 = 0x114c00000001 := by decide +kernel

private theorem fail30 : rejected 48 24 0 0xdb3000000001 = true ∧
    rejected 48 24 4 0xdb3000000001 = true := by decide +kernel

private theorem row30 : Rows 30 31 := single 30 ⟨step30, Or.inr fail30⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step31 : walk 48 4096 0x114c00000001 = 0x780000000001 := by decide +kernel

private theorem fail31 : rejected 48 24 0 0x114c00000001 = true ∧
    rejected 48 24 4 0x114c00000001 = true := by decide +kernel

private theorem row31 : Rows 31 32 := single 31 ⟨step31, Or.inr fail31⟩

theorem page_24_32 : Rows 24 32 :=
  (join (join (join row24 row25) (join row26 row27)) (join (join row28 row29) (join row30 row31)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_24_32
