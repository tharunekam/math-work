prelude
import WrapAnchor262144Data

namespace WrapAnchor262144
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step56 : walk 48 4096 0xc98000000001 = 0xba1c00000001 := by decide +kernel

private theorem fail56 : rejected 48 24 0 0xc98000000001 = true ∧
    rejected 48 24 4 0xc98000000001 = true := by decide +kernel

private theorem row56 : Rows 56 57 := single 56 ⟨step56, Or.inr fail56⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step57 : walk 48 4096 0xba1c00000001 = 0xa19000000001 := by decide +kernel

private theorem fail57 : rejected 48 24 0 0xba1c00000001 = true ∧
    rejected 48 24 4 0xba1c00000001 = true := by decide +kernel

private theorem row57 : Rows 57 58 := single 57 ⟨step57, Or.inr fail57⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step58 : walk 48 4096 0xa19000000001 = 0x8a2c00000001 := by decide +kernel

private theorem fail58 : rejected 48 24 0 0xa19000000001 = true ∧
    rejected 48 24 4 0xa19000000001 = true := by decide +kernel

private theorem row58 : Rows 58 59 := single 58 ⟨step58, Or.inr fail58⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step59 : walk 48 4096 0x8a2c00000001 = 0x2ae000000001 := by decide +kernel

private theorem fail59 : rejected 48 24 0 0x8a2c00000001 = true ∧
    rejected 48 24 4 0x8a2c00000001 = true := by decide +kernel

private theorem row59 : Rows 59 60 := single 59 ⟨step59, Or.inr fail59⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step60 : walk 48 4096 0x2ae000000001 = 0xebbc00000001 := by decide +kernel

private theorem fail60 : rejected 48 24 0 0x2ae000000001 = true ∧
    rejected 48 24 4 0x2ae000000001 = true := by decide +kernel

private theorem row60 : Rows 60 61 := single 60 ⟨step60, Or.inr fail60⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step61 : walk 48 4096 0xebbc00000001 = 0xf33000000001 := by decide +kernel

private theorem fail61 : rejected 48 24 0 0xebbc00000001 = true ∧
    rejected 48 24 4 0xebbc00000001 = true := by decide +kernel

private theorem row61 : Rows 61 62 := single 61 ⟨step61, Or.inr fail61⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step62 : walk 48 4096 0xf33000000001 = 0x94c00000001 := by decide +kernel

private theorem fail62 : rejected 48 24 0 0xf33000000001 = true ∧
    rejected 48 24 4 0xf33000000001 = true := by decide +kernel

private theorem row62 : Rows 62 63 := single 62 ⟨step62, Or.inr fail62⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step63 : walk 48 4096 0x94c00000001 = 0x1 := by decide +kernel

private theorem fail63 : rejected 48 24 0 0x94c00000001 = true ∧
    rejected 48 24 4 0x94c00000001 = true := by decide +kernel

private theorem row63 : Rows 63 64 := single 63 ⟨step63, Or.inr fail63⟩

theorem page_56_64 : Rows 56 64 :=
  (join (join (join row56 row57) (join row58 row59)) (join (join row60 row61) (join row62 row63)))

end WrapAnchor262144
#print axioms WrapAnchor262144.page_56_64
