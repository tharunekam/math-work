prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step256 : walk 54 4096 0x8000000000001 = 0x1bcd9c00000001 := by decide +kernel

private theorem fail256 : rejected 54 27 0 0x8000000000001 = true ∧
    rejected 54 27 4 0x8000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row256 : Rows 256 257 := single 256 ⟨step256, Or.inr fail256⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step257 : walk 54 4096 0x1bcd9c00000001 = 0x12581000000001 := by decide +kernel

private theorem fail257 : rejected 54 27 0 0x1bcd9c00000001 = true ∧
    rejected 54 27 4 0x1bcd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row257 : Rows 257 258 := single 257 ⟨step257, Or.inr fail257⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step258 : walk 54 4096 0x12581000000001 = 0x2fd2ac00000001 := by decide +kernel

private theorem fail258 : rejected 54 27 0 0x12581000000001 = true ∧
    rejected 54 27 4 0x12581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row258 : Rows 258 259 := single 258 ⟨step258, Or.inr fail258⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step259 : walk 54 4096 0x2fd2ac00000001 = 0x2dec6000000001 := by decide +kernel

private theorem fail259 : rejected 54 27 0 0x2fd2ac00000001 = true ∧
    rejected 54 27 4 0x2fd2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row259 : Rows 259 260 := single 259 ⟨step259, Or.inr fail259⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step260 : walk 54 4096 0x2dec6000000001 = 0x2d1e3c00000001 := by decide +kernel

private theorem fail260 : rejected 54 27 0 0x2dec6000000001 = true ∧
    rejected 54 27 4 0x2dec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row260 : Rows 260 261 := single 260 ⟨step260, Or.inr fail260⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step261 : walk 54 4096 0x2d1e3c00000001 = 0x2852b000000001 := by decide +kernel

private theorem fail261 : rejected 54 27 0 0x2d1e3c00000001 = true ∧
    rejected 54 27 4 0x2d1e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row261 : Rows 261 262 := single 261 ⟨step261, Or.inr fail261⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step262 : walk 54 4096 0x2852b000000001 = 0x3d88cc00000001 := by decide +kernel

private theorem fail262 : rejected 54 27 0 0x2852b000000001 = true ∧
    rejected 54 27 4 0x2852b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row262 : Rows 262 263 := single 262 ⟨step262, Or.inr fail262⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step263 : walk 54 4096 0x3d88cc00000001 = 0x26d38000000001 := by decide +kernel

private theorem fail263 : rejected 54 27 0 0x3d88cc00000001 = true ∧
    rejected 54 27 4 0x3d88cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row263 : Rows 263 264 := single 263 ⟨step263, Or.inr fail263⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step264 : walk 54 4096 0x26d38000000001 = 0x26381c00000001 := by decide +kernel

private theorem fail264 : rejected 54 27 0 0x26d38000000001 = true ∧
    rejected 54 27 4 0x26d38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row264 : Rows 264 265 := single 264 ⟨step264, Or.inr fail264⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step265 : walk 54 4096 0x26381c00000001 = 0x4439000000001 := by decide +kernel

private theorem fail265 : rejected 54 27 0 0x26381c00000001 = true ∧
    rejected 54 27 4 0x26381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row265 : Rows 265 266 := single 265 ⟨step265, Or.inr fail265⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step266 : walk 54 4096 0x4439000000001 = 0x24702c00000001 := by decide +kernel

private theorem fail266 : rejected 54 27 0 0x4439000000001 = true ∧
    rejected 54 27 4 0x4439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row266 : Rows 266 267 := single 266 ⟨step266, Or.inr fail266⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step267 : walk 54 4096 0x24702c00000001 = 0x2f9ce000000001 := by decide +kernel

private theorem fail267 : rejected 54 27 0 0x24702c00000001 = true ∧
    rejected 54 27 4 0x24702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row267 : Rows 267 268 := single 267 ⟨step267, Or.inr fail267⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step268 : walk 54 4096 0x2f9ce000000001 = 0x2681bc00000001 := by decide +kernel

private theorem fail268 : rejected 54 27 0 0x2f9ce000000001 = true ∧
    rejected 54 27 4 0x2f9ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row268 : Rows 268 269 := single 268 ⟨step268, Or.inr fail268⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step269 : walk 54 4096 0x2681bc00000001 = 0x342d3000000001 := by decide +kernel

private theorem fail269 : rejected 54 27 0 0x2681bc00000001 = true ∧
    rejected 54 27 4 0x2681bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row269 : Rows 269 270 := single 269 ⟨step269, Or.inr fail269⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step270 : walk 54 4096 0x342d3000000001 = 0x1ab34c00000001 := by decide +kernel

private theorem fail270 : rejected 54 27 0 0x342d3000000001 = true ∧
    rejected 54 27 4 0x342d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row270 : Rows 270 271 := single 270 ⟨step270, Or.inr fail270⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step271 : walk 54 4096 0x1ab34c00000001 = 0xf3a0000000001 := by decide +kernel

private theorem fail271 : rejected 54 27 0 0x1ab34c00000001 = true ∧
    rejected 54 27 4 0x1ab34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row271 : Rows 271 272 := single 271 ⟨step271, Or.inr fail271⟩

theorem page_256_272 : Rows 256 272 :=
  (join (join (join (join row256 row257) (join row258 row259)) (join (join row260 row261) (join row262 row263))) (join (join (join row264 row265) (join row266 row267)) (join (join row268 row269) (join row270 row271))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_256_272
