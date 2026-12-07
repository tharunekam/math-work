prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step48 : walk 54 4096 0xdc20000000001 = 0x3ed39c00000001 := by decide +kernel

private theorem fail48 : rejected 54 27 0 0xdc20000000001 = true ∧
    rejected 54 27 4 0xdc20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row48 : Rows 48 49 := single 48 ⟨step48, Or.inr fail48⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step49 : walk 54 4096 0x3ed39c00000001 = 0x23ca1000000001 := by decide +kernel

private theorem fail49 : rejected 54 27 0 0x3ed39c00000001 = true ∧
    rejected 54 27 4 0x3ed39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row49 : Rows 49 50 := single 49 ⟨step49, Or.inr fail49⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step50 : walk 54 4096 0x23ca1000000001 = 0x938ac00000001 := by decide +kernel

private theorem fail50 : rejected 54 27 0 0x23ca1000000001 = true ∧
    rejected 54 27 4 0x23ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row50 : Rows 50 51 := single 50 ⟨step50, Or.inr fail50⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step51 : walk 54 4096 0x938ac00000001 = 0x14e66000000001 := by decide +kernel

private theorem fail51 : rejected 54 27 0 0x938ac00000001 = true ∧
    rejected 54 27 4 0x938ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row51 : Rows 51 52 := single 51 ⟨step51, Or.inr fail51⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step52 : walk 54 4096 0x14e66000000001 = 0x23b43c00000001 := by decide +kernel

private theorem fail52 : rejected 54 27 0 0x14e66000000001 = true ∧
    rejected 54 27 4 0x14e66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row52 : Rows 52 53 := single 52 ⟨step52, Or.inr fail52⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step53 : walk 54 4096 0x23b43c00000001 = 0x85cb000000001 := by decide +kernel

private theorem fail53 : rejected 54 27 0 0x23b43c00000001 = true ∧
    rejected 54 27 4 0x23b43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row53 : Rows 53 54 := single 53 ⟨step53, Or.inr fail53⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step54 : walk 54 4096 0x85cb000000001 = 0x2d62cc00000001 := by decide +kernel

private theorem fail54 : rejected 54 27 0 0x85cb000000001 = true ∧
    rejected 54 27 4 0x85cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row54 : Rows 54 55 := single 54 ⟨step54, Or.inr fail54⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step55 : walk 54 4096 0x2d62cc00000001 = 0x24c98000000001 := by decide +kernel

private theorem fail55 : rejected 54 27 0 0x2d62cc00000001 = true ∧
    rejected 54 27 4 0x2d62cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row55 : Rows 55 56 := single 55 ⟨step55, Or.inr fail55⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step56 : walk 54 4096 0x24c98000000001 = 0x26ba1c00000001 := by decide +kernel

private theorem fail56 : rejected 54 27 0 0x24c98000000001 = true ∧
    rejected 54 27 4 0x24c98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row56 : Rows 56 57 := single 56 ⟨step56, Or.inr fail56⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step57 : walk 54 4096 0x26ba1c00000001 = 0x3a19000000001 := by decide +kernel

private theorem fail57 : rejected 54 27 0 0x26ba1c00000001 = true ∧
    rejected 54 27 4 0x26ba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row57 : Rows 57 58 := single 57 ⟨step57, Or.inr fail57⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step58 : walk 54 4096 0x3a19000000001 = 0x148a2c00000001 := by decide +kernel

private theorem fail58 : rejected 54 27 0 0x3a19000000001 = true ∧
    rejected 54 27 4 0x3a19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row58 : Rows 58 59 := single 58 ⟨step58, Or.inr fail58⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step59 : walk 54 4096 0x148a2c00000001 = 0x162ae000000001 := by decide +kernel

private theorem fail59 : rejected 54 27 0 0x148a2c00000001 = true ∧
    rejected 54 27 4 0x148a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row59 : Rows 59 60 := single 59 ⟨step59, Or.inr fail59⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step60 : walk 54 4096 0x162ae000000001 = 0x36ebbc00000001 := by decide +kernel

private theorem fail60 : rejected 54 27 0 0x162ae000000001 = true ∧
    rejected 54 27 4 0x162ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row60 : Rows 60 61 := single 60 ⟨step60, Or.inr fail60⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step61 : walk 54 4096 0x36ebbc00000001 = 0x24f33000000001 := by decide +kernel

private theorem fail61 : rejected 54 27 0 0x36ebbc00000001 = true ∧
    rejected 54 27 4 0x36ebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row61 : Rows 61 62 := single 61 ⟨step61, Or.inr fail61⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step62 : walk 54 4096 0x24f33000000001 = 0x20094c00000001 := by decide +kernel

private theorem fail62 : rejected 54 27 0 0x24f33000000001 = true ∧
    rejected 54 27 4 0x24f33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row62 : Rows 62 63 := single 62 ⟨step62, Or.inr fail62⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step63 : walk 54 4096 0x20094c00000001 = 0x31000000000001 := by decide +kernel

private theorem fail63 : rejected 54 27 0 0x20094c00000001 = true ∧
    rejected 54 27 4 0x20094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row63 : Rows 63 64 := single 63 ⟨step63, Or.inr fail63⟩

theorem page_48_64 : Rows 48 64 :=
  (join (join (join (join row48 row49) (join row50 row51)) (join (join row52 row53) (join row54 row55))) (join (join (join row56 row57) (join row58 row59)) (join (join row60 row61) (join row62 row63))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_48_64
