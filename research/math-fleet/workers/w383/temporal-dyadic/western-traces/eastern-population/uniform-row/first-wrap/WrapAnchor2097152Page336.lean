prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step336 : walk 54 4096 0x383a0000000001 = 0x150b9c00000001 := by decide +kernel

private theorem fail336 : rejected 54 27 0 0x383a0000000001 = true ∧
    rejected 54 27 4 0x383a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row336 : Rows 336 337 := single 336 ⟨step336, Or.inr fail336⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step337 : walk 54 4096 0x150b9c00000001 = 0x2fb21000000001 := by decide +kernel

private theorem fail337 : rejected 54 27 0 0x150b9c00000001 = true ∧
    rejected 54 27 4 0x150b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row337 : Rows 337 338 := single 337 ⟨step337, Or.inr fail337⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step338 : walk 54 4096 0x2fb21000000001 = 0x32a0ac00000001 := by decide +kernel

private theorem fail338 : rejected 54 27 0 0x2fb21000000001 = true ∧
    rejected 54 27 4 0x2fb21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row338 : Rows 338 339 := single 338 ⟨step338, Or.inr fail338⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step339 : walk 54 4096 0x32a0ac00000001 = 0x1cee6000000001 := by decide +kernel

private theorem fail339 : rejected 54 27 0 0x32a0ac00000001 = true ∧
    rejected 54 27 4 0x32a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row339 : Rows 339 340 := single 339 ⟨step339, Or.inr fail339⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step340 : walk 54 4096 0x1cee6000000001 = 0x31c3c00000001 := by decide +kernel

private theorem fail340 : rejected 54 27 0 0x1cee6000000001 = true ∧
    rejected 54 27 4 0x1cee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row340 : Rows 340 341 := single 340 ⟨step340, Or.inr fail340⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step341 : walk 54 4096 0x31c3c00000001 = 0x2ef4b000000001 := by decide +kernel

private theorem fail341 : rejected 54 27 0 0x31c3c00000001 = true ∧
    rejected 54 27 4 0x31c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row341 : Rows 341 342 := single 341 ⟨step341, Or.inr fail341⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step342 : walk 54 4096 0x2ef4b000000001 = 0x27cacc00000001 := by decide +kernel

private theorem fail342 : rejected 54 27 0 0x2ef4b000000001 = true ∧
    rejected 54 27 4 0x2ef4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row342 : Rows 342 343 := single 342 ⟨step342, Or.inr fail342⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step343 : walk 54 4096 0x27cacc00000001 = 0x1d218000000001 := by decide +kernel

private theorem fail343 : rejected 54 27 0 0x27cacc00000001 = true ∧
    rejected 54 27 4 0x27cacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row343 : Rows 343 344 := single 343 ⟨step343, Or.inr fail343⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step344 : walk 54 4096 0x1d218000000001 = 0x20821c00000001 := by decide +kernel

private theorem fail344 : rejected 54 27 0 0x1d218000000001 = true ∧
    rejected 54 27 4 0x1d218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row344 : Rows 344 345 := single 344 ⟨step344, Or.inr fail344⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step345 : walk 54 4096 0x20821c00000001 = 0x3b099000000001 := by decide +kernel

private theorem fail345 : rejected 54 27 0 0x20821c00000001 = true ∧
    rejected 54 27 4 0x20821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row345 : Rows 345 346 := single 345 ⟨step345, Or.inr fail345⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step346 : walk 54 4096 0x3b099000000001 = 0x28922c00000001 := by decide +kernel

private theorem fail346 : rejected 54 27 0 0x3b099000000001 = true ∧
    rejected 54 27 4 0x3b099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row346 : Rows 346 347 := single 346 ⟨step346, Or.inr fail346⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step347 : walk 54 4096 0x28922c00000001 = 0x1242e000000001 := by decide +kernel

private theorem fail347 : rejected 54 27 0 0x28922c00000001 = true ∧
    rejected 54 27 4 0x28922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row347 : Rows 347 348 := single 347 ⟨step347, Or.inr fail347⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step348 : walk 54 4096 0x1242e000000001 = 0x3dd3bc00000001 := by decide +kernel

private theorem fail348 : rejected 54 27 0 0x1242e000000001 = true ∧
    rejected 54 27 4 0x1242e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row348 : Rows 348 349 := single 348 ⟨step348, Or.inr fail348⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step349 : walk 54 4096 0x3dd3bc00000001 = 0x2cdb3000000001 := by decide +kernel

private theorem fail349 : rejected 54 27 0 0x3dd3bc00000001 = true ∧
    rejected 54 27 4 0x3dd3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row349 : Rows 349 350 := single 349 ⟨step349, Or.inr fail349⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step350 : walk 54 4096 0x2cdb3000000001 = 0x18114c00000001 := by decide +kernel

private theorem fail350 : rejected 54 27 0 0x2cdb3000000001 = true ∧
    rejected 54 27 4 0x2cdb3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row350 : Rows 350 351 := single 350 ⟨step350, Or.inr fail350⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step351 : walk 54 4096 0x18114c00000001 = 0x3c780000000001 := by decide +kernel

private theorem fail351 : rejected 54 27 0 0x18114c00000001 = true ∧
    rejected 54 27 4 0x18114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row351 : Rows 351 352 := single 351 ⟨step351, Or.inr fail351⟩

theorem page_336_352 : Rows 336 352 :=
  (join (join (join (join row336 row337) (join row338 row339)) (join (join row340 row341) (join row342 row343))) (join (join (join row344 row345) (join row346 row347)) (join (join row348 row349) (join row350 row351))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_336_352
