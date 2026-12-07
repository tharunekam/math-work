prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step176 : walk 54 4096 0x2bc20000000001 = 0x30d39c00000001 := by decide +kernel

private theorem fail176 : rejected 54 27 0 0x2bc20000000001 = true ∧
    rejected 54 27 4 0x2bc20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row176 : Rows 176 177 := single 176 ⟨step176, Or.inr fail176⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step177 : walk 54 4096 0x30d39c00000001 = 0x29ca1000000001 := by decide +kernel

private theorem fail177 : rejected 54 27 0 0x30d39c00000001 = true ∧
    rejected 54 27 4 0x30d39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row177 : Rows 177 178 := single 177 ⟨step177, Or.inr fail177⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step178 : walk 54 4096 0x29ca1000000001 = 0x1f38ac00000001 := by decide +kernel

private theorem fail178 : rejected 54 27 0 0x29ca1000000001 = true ∧
    rejected 54 27 4 0x29ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row178 : Rows 178 179 := single 178 ⟨step178, Or.inr fail178⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step179 : walk 54 4096 0x1f38ac00000001 = 0x3ee66000000001 := by decide +kernel

private theorem fail179 : rejected 54 27 0 0x1f38ac00000001 = true ∧
    rejected 54 27 4 0x1f38ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row179 : Rows 179 180 := single 179 ⟨step179, Or.inr fail179⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step180 : walk 54 4096 0x3ee66000000001 = 0x2db43c00000001 := by decide +kernel

private theorem fail180 : rejected 54 27 0 0x3ee66000000001 = true ∧
    rejected 54 27 4 0x3ee66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row180 : Rows 180 181 := single 180 ⟨step180, Or.inr fail180⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step181 : walk 54 4096 0x2db43c00000001 = 0x165cb000000001 := by decide +kernel

private theorem fail181 : rejected 54 27 0 0x2db43c00000001 = true ∧
    rejected 54 27 4 0x2db43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row181 : Rows 181 182 := single 181 ⟨step181, Or.inr fail181⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step182 : walk 54 4096 0x165cb000000001 = 0x3f62cc00000001 := by decide +kernel

private theorem fail182 : rejected 54 27 0 0x165cb000000001 = true ∧
    rejected 54 27 4 0x165cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row182 : Rows 182 183 := single 182 ⟨step182, Or.inr fail182⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step183 : walk 54 4096 0x3f62cc00000001 = 0x2ec98000000001 := by decide +kernel

private theorem fail183 : rejected 54 27 0 0x3f62cc00000001 = true ∧
    rejected 54 27 4 0x3f62cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row183 : Rows 183 184 := single 183 ⟨step183, Or.inr fail183⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step184 : walk 54 4096 0x2ec98000000001 = 0x2cba1c00000001 := by decide +kernel

private theorem fail184 : rejected 54 27 0 0x2ec98000000001 = true ∧
    rejected 54 27 4 0x2ec98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row184 : Rows 184 185 := single 184 ⟨step184, Or.inr fail184⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step185 : walk 54 4096 0x2cba1c00000001 = 0x15a19000000001 := by decide +kernel

private theorem fail185 : rejected 54 27 0 0x2cba1c00000001 = true ∧
    rejected 54 27 4 0x2cba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row185 : Rows 185 186 := single 185 ⟨step185, Or.inr fail185⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step186 : walk 54 4096 0x15a19000000001 = 0xa8a2c00000001 := by decide +kernel

private theorem fail186 : rejected 54 27 0 0x15a19000000001 = true ∧
    rejected 54 27 4 0x15a19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row186 : Rows 186 187 := single 186 ⟨step186, Or.inr fail186⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step187 : walk 54 4096 0xa8a2c00000001 = 0x342ae000000001 := by decide +kernel

private theorem fail187 : rejected 54 27 0 0xa8a2c00000001 = true ∧
    rejected 54 27 4 0xa8a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row187 : Rows 187 188 := single 187 ⟨step187, Or.inr fail187⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step188 : walk 54 4096 0x342ae000000001 = 0x20ebbc00000001 := by decide +kernel

private theorem fail188 : rejected 54 27 0 0x342ae000000001 = true ∧
    rejected 54 27 4 0x342ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row188 : Rows 188 189 := single 188 ⟨step188, Or.inr fail188⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step189 : walk 54 4096 0x20ebbc00000001 = 0x26f33000000001 := by decide +kernel

private theorem fail189 : rejected 54 27 0 0x20ebbc00000001 = true ∧
    rejected 54 27 4 0x20ebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row189 : Rows 189 190 := single 189 ⟨step189, Or.inr fail189⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step190 : walk 54 4096 0x26f33000000001 = 0x2094c00000001 := by decide +kernel

private theorem fail190 : rejected 54 27 0 0x26f33000000001 = true ∧
    rejected 54 27 4 0x26f33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row190 : Rows 190 191 := single 190 ⟨step190, Or.inr fail190⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step191 : walk 54 4096 0x2094c00000001 = 0x33000000000001 := by decide +kernel

private theorem fail191 : rejected 54 27 0 0x2094c00000001 = true ∧
    rejected 54 27 4 0x2094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row191 : Rows 191 192 := single 191 ⟨step191, Or.inr fail191⟩

theorem page_176_192 : Rows 176 192 :=
  (join (join (join (join row176 row177) (join row178 row179)) (join (join row180 row181) (join row182 row183))) (join (join (join row184 row185) (join row186 row187)) (join (join row188 row189) (join row190 row191))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_176_192
