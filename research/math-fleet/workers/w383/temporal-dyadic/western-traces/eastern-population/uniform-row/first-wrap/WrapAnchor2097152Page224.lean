prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step224 : walk 54 4096 0x26780000000001 = 0xc959c00000001 := by decide +kernel

private theorem fail224 : rejected 54 27 0 0x26780000000001 = true ∧
    rejected 54 27 4 0x26780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row224 : Rows 224 225 := single 224 ⟨step224, Or.inr fail224⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step225 : walk 54 4096 0xc959c00000001 = 0x1401000000001 := by decide +kernel

private theorem fail225 : rejected 54 27 0 0xc959c00000001 = true ∧
    rejected 54 27 4 0xc959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row225 : Rows 225 226 := single 225 ⟨step225, Or.inr fail225⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step226 : walk 54 4096 0x1401000000001 = 0x383aac00000001 := by decide +kernel

private theorem fail226 : rejected 54 27 0 0x1401000000001 = true ∧
    rejected 54 27 4 0x1401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row226 : Rows 226 227 := single 226 ⟨step226, Or.inr fail226⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step227 : walk 54 4096 0x383aac00000001 = 0x32746000000001 := by decide +kernel

private theorem fail227 : rejected 54 27 0 0x383aac00000001 = true ∧
    rejected 54 27 4 0x383aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row227 : Rows 227 228 := single 227 ⟨step227, Or.inr fail227⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step228 : walk 54 4096 0x32746000000001 = 0x2e263c00000001 := by decide +kernel

private theorem fail228 : rejected 54 27 0 0x32746000000001 = true ∧
    rejected 54 27 4 0x32746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row228 : Rows 228 229 := single 228 ⟨step228, Or.inr fail228⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step229 : walk 54 4096 0x2e263c00000001 = 0x26fab000000001 := by decide +kernel

private theorem fail229 : rejected 54 27 0 0x2e263c00000001 = true ∧
    rejected 54 27 4 0x2e263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row229 : Rows 229 230 := single 229 ⟨step229, Or.inr fail229⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step230 : walk 54 4096 0x26fab000000001 = 0x1a10cc00000001 := by decide +kernel

private theorem fail230 : rejected 54 27 0 0x26fab000000001 = true ∧
    rejected 54 27 4 0x26fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row230 : Rows 230 231 := single 230 ⟨step230, Or.inr fail230⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step231 : walk 54 4096 0x1a10cc00000001 = 0x6cb8000000001 := by decide +kernel

private theorem fail231 : rejected 54 27 0 0x1a10cc00000001 = true ∧
    rejected 54 27 4 0x1a10cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row231 : Rows 231 232 := single 231 ⟨step231, Or.inr fail231⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step232 : walk 54 4096 0x6cb8000000001 = 0x1ac01c00000001 := by decide +kernel

private theorem fail232 : rejected 54 27 0 0x6cb8000000001 = true ∧
    rejected 54 27 4 0x6cb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row232 : Rows 232 233 := single 232 ⟨step232, Or.inr fail232⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step233 : walk 54 4096 0x1ac01c00000001 = 0x344b9000000001 := by decide +kernel

private theorem fail233 : rejected 54 27 0 0x1ac01c00000001 = true ∧
    rejected 54 27 4 0x1ac01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row233 : Rows 233 234 := single 233 ⟨step233, Or.inr fail233⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step234 : walk 54 4096 0x344b9000000001 = 0x2c882c00000001 := by decide +kernel

private theorem fail234 : rejected 54 27 0 0x344b9000000001 = true ∧
    rejected 54 27 4 0x344b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row234 : Rows 234 235 := single 234 ⟨step234, Or.inr fail234⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step235 : walk 54 4096 0x2c882c00000001 = 0x1fc4e000000001 := by decide +kernel

private theorem fail235 : rejected 54 27 0 0x2c882c00000001 = true ∧
    rejected 54 27 4 0x2c882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row235 : Rows 235 236 := single 235 ⟨step235, Or.inr fail235⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step236 : walk 54 4096 0x1fc4e000000001 = 0x3529bc00000001 := by decide +kernel

private theorem fail236 : rejected 54 27 0 0x1fc4e000000001 = true ∧
    rejected 54 27 4 0x1fc4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row236 : Rows 236 237 := single 236 ⟨step236, Or.inr fail236⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step237 : walk 54 4096 0x3529bc00000001 = 0x37953000000001 := by decide +kernel

private theorem fail237 : rejected 54 27 0 0x3529bc00000001 = true ∧
    rejected 54 27 4 0x3529bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row237 : Rows 237 238 := single 237 ⟨step237, Or.inr fail237⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step238 : walk 54 4096 0x37953000000001 = 0x364b4c00000001 := by decide +kernel

private theorem fail238 : rejected 54 27 0 0x37953000000001 = true ∧
    rejected 54 27 4 0x37953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row238 : Rows 238 239 := single 238 ⟨step238, Or.inr fail238⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step239 : walk 54 4096 0x364b4c00000001 = 0xc20000000001 := by decide +kernel

private theorem fail239 : rejected 54 27 0 0x364b4c00000001 = true ∧
    rejected 54 27 4 0x364b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row239 : Rows 239 240 := single 239 ⟨step239, Or.inr fail239⟩

theorem page_224_240 : Rows 224 240 :=
  (join (join (join (join row224 row225) (join row226 row227)) (join (join row228 row229) (join row230 row231))) (join (join (join row232 row233) (join row234 row235)) (join (join row236 row237) (join row238 row239))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_224_240
