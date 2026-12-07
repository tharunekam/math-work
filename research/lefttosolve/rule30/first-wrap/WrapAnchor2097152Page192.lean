prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step192 : walk 54 4096 0x33000000000001 = 0x1ecd9c00000001 := by decide +kernel

private theorem fail192 : rejected 54 27 0 0x33000000000001 = true ∧
    rejected 54 27 4 0x33000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row192 : Rows 192 193 := single 192 ⟨step192, Or.inr fail192⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step193 : walk 54 4096 0x1ecd9c00000001 = 0x1581000000001 := by decide +kernel

private theorem fail193 : rejected 54 27 0 0x1ecd9c00000001 = true ∧
    rejected 54 27 4 0x1ecd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row193 : Rows 193 194 := single 193 ⟨step193, Or.inr fail193⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step194 : walk 54 4096 0x1581000000001 = 0x34d2ac00000001 := by decide +kernel

private theorem fail194 : rejected 54 27 0 0x1581000000001 = true ∧
    rejected 54 27 4 0x1581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row194 : Rows 194 195 := single 194 ⟨step194, Or.inr fail194⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step195 : walk 54 4096 0x34d2ac00000001 = 0x20ec6000000001 := by decide +kernel

private theorem fail195 : rejected 54 27 0 0x34d2ac00000001 = true ∧
    rejected 54 27 4 0x34d2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row195 : Rows 195 196 := single 195 ⟨step195, Or.inr fail195⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step196 : walk 54 4096 0x20ec6000000001 = 0x381e3c00000001 := by decide +kernel

private theorem fail196 : rejected 54 27 0 0x20ec6000000001 = true ∧
    rejected 54 27 4 0x20ec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row196 : Rows 196 197 := single 196 ⟨step196, Or.inr fail196⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step197 : walk 54 4096 0x381e3c00000001 = 0x752b000000001 := by decide +kernel

private theorem fail197 : rejected 54 27 0 0x381e3c00000001 = true ∧
    rejected 54 27 4 0x381e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row197 : Rows 197 198 := single 197 ⟨step197, Or.inr fail197⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step198 : walk 54 4096 0x752b000000001 = 0x88cc00000001 := by decide +kernel

private theorem fail198 : rejected 54 27 0 0x752b000000001 = true ∧
    rejected 54 27 4 0x752b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row198 : Rows 198 199 := single 198 ⟨step198, Or.inr fail198⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step199 : walk 54 4096 0x88cc00000001 = 0x27d38000000001 := by decide +kernel

private theorem fail199 : rejected 54 27 0 0x88cc00000001 = true ∧
    rejected 54 27 4 0x88cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row199 : Rows 199 200 := single 199 ⟨step199, Or.inr fail199⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step200 : walk 54 4096 0x27d38000000001 = 0x21381c00000001 := by decide +kernel

private theorem fail200 : rejected 54 27 0 0x27d38000000001 = true ∧
    rejected 54 27 4 0x27d38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row200 : Rows 200 201 := single 200 ⟨step200, Or.inr fail200⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step201 : walk 54 4096 0x21381c00000001 = 0x17439000000001 := by decide +kernel

private theorem fail201 : rejected 54 27 0 0x21381c00000001 = true ∧
    rejected 54 27 4 0x21381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row201 : Rows 201 202 := single 201 ⟨step201, Or.inr fail201⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step202 : walk 54 4096 0x17439000000001 = 0x2d702c00000001 := by decide +kernel

private theorem fail202 : rejected 54 27 0 0x17439000000001 = true ∧
    rejected 54 27 4 0x17439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row202 : Rows 202 203 := single 202 ⟨step202, Or.inr fail202⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step203 : walk 54 4096 0x2d702c00000001 = 0x2c9ce000000001 := by decide +kernel

private theorem fail203 : rejected 54 27 0 0x2d702c00000001 = true ∧
    rejected 54 27 4 0x2d702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row203 : Rows 203 204 := single 203 ⟨step203, Or.inr fail203⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step204 : walk 54 4096 0x2c9ce000000001 = 0x181bc00000001 := by decide +kernel

private theorem fail204 : rejected 54 27 0 0x2c9ce000000001 = true ∧
    rejected 54 27 4 0x2c9ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row204 : Rows 204 205 := single 204 ⟨step204, Or.inr fail204⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step205 : walk 54 4096 0x181bc00000001 = 0x132d3000000001 := by decide +kernel

private theorem fail205 : rejected 54 27 0 0x181bc00000001 = true ∧
    rejected 54 27 4 0x181bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row205 : Rows 205 206 := single 205 ⟨step205, Or.inr fail205⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step206 : walk 54 4096 0x132d3000000001 = 0x1fb34c00000001 := by decide +kernel

private theorem fail206 : rejected 54 27 0 0x132d3000000001 = true ∧
    rejected 54 27 4 0x132d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row206 : Rows 206 207 := single 206 ⟨step206, Or.inr fail206⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step207 : walk 54 4096 0x1fb34c00000001 = 0x1e3a0000000001 := by decide +kernel

private theorem fail207 : rejected 54 27 0 0x1fb34c00000001 = true ∧
    rejected 54 27 4 0x1fb34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row207 : Rows 207 208 := single 207 ⟨step207, Or.inr fail207⟩

theorem page_192_208 : Rows 192 208 :=
  (join (join (join (join row192 row193) (join row194 row195)) (join (join row196 row197) (join row198 row199))) (join (join (join row200 row201) (join row202 row203)) (join (join row204 row205) (join row206 row207))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_192_208
