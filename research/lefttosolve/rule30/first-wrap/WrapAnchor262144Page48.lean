prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step48 : walk 48 4096 0xc20000000001 = 0xd39c00000001 := by decide +kernel

private theorem fail48 : rejected 48 24 0 0xc20000000001 = true ∧
    rejected 48 24 4 0xc20000000001 = true := by decide +kernel

private theorem row48 : Rows 48 49 := single 48 ⟨step48, Or.inr fail48⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step49 : walk 48 4096 0xd39c00000001 = 0xca1000000001 := by decide +kernel

private theorem fail49 : rejected 48 24 0 0xd39c00000001 = true ∧
    rejected 48 24 4 0xd39c00000001 = true := by decide +kernel

private theorem row49 : Rows 49 50 := single 49 ⟨step49, Or.inr fail49⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step50 : walk 48 4096 0xca1000000001 = 0x38ac00000001 := by decide +kernel

private theorem fail50 : rejected 48 24 0 0xca1000000001 = true ∧
    rejected 48 24 4 0xca1000000001 = true := by decide +kernel

private theorem row50 : Rows 50 51 := single 50 ⟨step50, Or.inr fail50⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step51 : walk 48 4096 0x38ac00000001 = 0xe66000000001 := by decide +kernel

private theorem fail51 : rejected 48 24 0 0x38ac00000001 = true ∧
    rejected 48 24 4 0x38ac00000001 = true := by decide +kernel

private theorem row51 : Rows 51 52 := single 51 ⟨step51, Or.inr fail51⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step52 : walk 48 4096 0xe66000000001 = 0xb43c00000001 := by decide +kernel

private theorem fail52 : rejected 48 24 0 0xe66000000001 = true ∧
    rejected 48 24 4 0xe66000000001 = true := by decide +kernel

private theorem row52 : Rows 52 53 := single 52 ⟨step52, Or.inr fail52⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step53 : walk 48 4096 0xb43c00000001 = 0x5cb000000001 := by decide +kernel

private theorem fail53 : rejected 48 24 0 0xb43c00000001 = true ∧
    rejected 48 24 4 0xb43c00000001 = true := by decide +kernel

private theorem row53 : Rows 53 54 := single 53 ⟨step53, Or.inr fail53⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step54 : walk 48 4096 0x5cb000000001 = 0x62cc00000001 := by decide +kernel

private theorem fail54 : rejected 48 24 0 0x5cb000000001 = true ∧
    rejected 48 24 4 0x5cb000000001 = true := by decide +kernel

private theorem row54 : Rows 54 55 := single 54 ⟨step54, Or.inr fail54⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step55 : walk 48 4096 0x62cc00000001 = 0xc98000000001 := by decide +kernel

private theorem fail55 : rejected 48 24 0 0x62cc00000001 = true ∧
    rejected 48 24 4 0x62cc00000001 = true := by decide +kernel

private theorem row55 : Rows 55 56 := single 55 ⟨step55, Or.inr fail55⟩

theorem page_48_56 : Rows 48 56 :=
  (join (join (join row48 row49) (join row50 row51)) (join (join row52 row53) (join row54 row55)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_48_56
