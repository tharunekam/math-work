prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step288 : walk 54 4096 0x27780000000001 = 0x9959c00000001 := by decide +kernel

private theorem fail288 : rejected 54 27 0 0x27780000000001 = true ∧
    rejected 54 27 4 0x27780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row288 : Rows 288 289 := single 288 ⟨step288, Or.inr fail288⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step289 : walk 54 4096 0x9959c00000001 = 0x28401000000001 := by decide +kernel

private theorem fail289 : rejected 54 27 0 0x9959c00000001 = true ∧
    rejected 54 27 4 0x9959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row289 : Rows 289 290 := single 289 ⟨step289, Or.inr fail289⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step290 : walk 54 4096 0x28401000000001 = 0xb3aac00000001 := by decide +kernel

private theorem fail290 : rejected 54 27 0 0x28401000000001 = true ∧
    rejected 54 27 4 0x28401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row290 : Rows 290 291 := single 290 ⟨step290, Or.inr fail290⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step291 : walk 54 4096 0xb3aac00000001 = 0xf746000000001 := by decide +kernel

private theorem fail291 : rejected 54 27 0 0xb3aac00000001 = true ∧
    rejected 54 27 4 0xb3aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row291 : Rows 291 292 := single 291 ⟨step291, Or.inr fail291⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step292 : walk 54 4096 0xf746000000001 = 0x1b263c00000001 := by decide +kernel

private theorem fail292 : rejected 54 27 0 0xf746000000001 = true ∧
    rejected 54 27 4 0xf746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row292 : Rows 292 293 := single 292 ⟨step292, Or.inr fail292⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step293 : walk 54 4096 0x1b263c00000001 = 0x33fab000000001 := by decide +kernel

private theorem fail293 : rejected 54 27 0 0x1b263c00000001 = true ∧
    rejected 54 27 4 0x1b263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row293 : Rows 293 294 := single 293 ⟨step293, Or.inr fail293⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step294 : walk 54 4096 0x33fab000000001 = 0x3910cc00000001 := by decide +kernel

private theorem fail294 : rejected 54 27 0 0x33fab000000001 = true ∧
    rejected 54 27 4 0x33fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row294 : Rows 294 295 := single 294 ⟨step294, Or.inr fail294⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step295 : walk 54 4096 0x3910cc00000001 = 0x33cb8000000001 := by decide +kernel

private theorem fail295 : rejected 54 27 0 0x3910cc00000001 = true ∧
    rejected 54 27 4 0x3910cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row295 : Rows 295 296 := single 295 ⟨step295, Or.inr fail295⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step296 : walk 54 4096 0x33cb8000000001 = 0x21c01c00000001 := by decide +kernel

private theorem fail296 : rejected 54 27 0 0x33cb8000000001 = true ∧
    rejected 54 27 4 0x33cb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row296 : Rows 296 297 := single 296 ⟨step296, Or.inr fail296⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step297 : walk 54 4096 0x21c01c00000001 = 0x3f4b9000000001 := by decide +kernel

private theorem fail297 : rejected 54 27 0 0x21c01c00000001 = true ∧
    rejected 54 27 4 0x21c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row297 : Rows 297 298 := single 297 ⟨step297, Or.inr fail297⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step298 : walk 54 4096 0x3f4b9000000001 = 0x21882c00000001 := by decide +kernel

private theorem fail298 : rejected 54 27 0 0x3f4b9000000001 = true ∧
    rejected 54 27 4 0x3f4b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row298 : Rows 298 299 := single 298 ⟨step298, Or.inr fail298⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step299 : walk 54 4096 0x21882c00000001 = 0x30c4e000000001 := by decide +kernel

private theorem fail299 : rejected 54 27 0 0x21882c00000001 = true ∧
    rejected 54 27 4 0x21882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row299 : Rows 299 300 := single 299 ⟨step299, Or.inr fail299⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step300 : walk 54 4096 0x30c4e000000001 = 0x3229bc00000001 := by decide +kernel

private theorem fail300 : rejected 54 27 0 0x30c4e000000001 = true ∧
    rejected 54 27 4 0x30c4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row300 : Rows 300 301 := single 300 ⟨step300, Or.inr fail300⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step301 : walk 54 4096 0x3229bc00000001 = 0x1c953000000001 := by decide +kernel

private theorem fail301 : rejected 54 27 0 0x3229bc00000001 = true ∧
    rejected 54 27 4 0x3229bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row301 : Rows 301 302 := single 301 ⟨step301, Or.inr fail301⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step302 : walk 54 4096 0x1c953000000001 = 0x254b4c00000001 := by decide +kernel

private theorem fail302 : rejected 54 27 0 0x1c953000000001 = true ∧
    rejected 54 27 4 0x1c953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row302 : Rows 302 303 := single 302 ⟨step302, Or.inr fail302⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step303 : walk 54 4096 0x254b4c00000001 = 0x15c20000000001 := by decide +kernel

private theorem fail303 : rejected 54 27 0 0x254b4c00000001 = true ∧
    rejected 54 27 4 0x254b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row303 : Rows 303 304 := single 303 ⟨step303, Or.inr fail303⟩

theorem page_288_304 : Rows 288 304 :=
  (join (join (join (join row288 row289) (join row290 row291)) (join (join row292 row293) (join row294 row295))) (join (join (join row296 row297) (join row298 row299)) (join (join row300 row301) (join row302 row303))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_288_304
