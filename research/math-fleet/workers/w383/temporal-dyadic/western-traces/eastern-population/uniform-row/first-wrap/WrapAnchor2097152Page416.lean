prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step416 : walk 54 4096 0x11780000000001 = 0x37959c00000001 := by decide +kernel

private theorem fail416 : rejected 54 27 0 0x11780000000001 = true ∧
    rejected 54 27 4 0x11780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row416 : Rows 416 417 := single 416 ⟨step416, Or.inr fail416⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step417 : walk 54 4096 0x37959c00000001 = 0x22401000000001 := by decide +kernel

private theorem fail417 : rejected 54 27 0 0x37959c00000001 = true ∧
    rejected 54 27 4 0x37959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row417 : Rows 417 418 := single 417 ⟨step417, Or.inr fail417⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step418 : walk 54 4096 0x22401000000001 = 0x1d3aac00000001 := by decide +kernel

private theorem fail418 : rejected 54 27 0 0x22401000000001 = true ∧
    rejected 54 27 4 0x22401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row418 : Rows 418 419 := single 418 ⟨step418, Or.inr fail418⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step419 : walk 54 4096 0x1d3aac00000001 = 0xd746000000001 := by decide +kernel

private theorem fail419 : rejected 54 27 0 0x1d3aac00000001 = true ∧
    rejected 54 27 4 0x1d3aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row419 : Rows 419 420 := single 419 ⟨step419, Or.inr fail419⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step420 : walk 54 4096 0xd746000000001 = 0x11263c00000001 := by decide +kernel

private theorem fail420 : rejected 54 27 0 0xd746000000001 = true ∧
    rejected 54 27 4 0xd746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row420 : Rows 420 421 := single 420 ⟨step420, Or.inr fail420⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step421 : walk 54 4096 0x11263c00000001 = 0x31fab000000001 := by decide +kernel

private theorem fail421 : rejected 54 27 0 0x11263c00000001 = true ∧
    rejected 54 27 4 0x11263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row421 : Rows 421 422 := single 421 ⟨step421, Or.inr fail421⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step422 : walk 54 4096 0x31fab000000001 = 0x3f10cc00000001 := by decide +kernel

private theorem fail422 : rejected 54 27 0 0x31fab000000001 = true ∧
    rejected 54 27 4 0x31fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row422 : Rows 422 423 := single 422 ⟨step422, Or.inr fail422⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step423 : walk 54 4096 0x3f10cc00000001 = 0x21cb8000000001 := by decide +kernel

private theorem fail423 : rejected 54 27 0 0x3f10cc00000001 = true ∧
    rejected 54 27 4 0x3f10cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row423 : Rows 423 424 := single 423 ⟨step423, Or.inr fail423⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step424 : walk 54 4096 0x21cb8000000001 = 0x3fc01c00000001 := by decide +kernel

private theorem fail424 : rejected 54 27 0 0x21cb8000000001 = true ∧
    rejected 54 27 4 0x21cb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row424 : Rows 424 425 := single 424 ⟨step424, Or.inr fail424⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step425 : walk 54 4096 0x3fc01c00000001 = 0x254b9000000001 := by decide +kernel

private theorem fail425 : rejected 54 27 0 0x3fc01c00000001 = true ∧
    rejected 54 27 4 0x3fc01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row425 : Rows 425 426 := single 425 ⟨step425, Or.inr fail425⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step426 : walk 54 4096 0x254b9000000001 = 0x33882c00000001 := by decide +kernel

private theorem fail426 : rejected 54 27 0 0x254b9000000001 = true ∧
    rejected 54 27 4 0x254b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row426 : Rows 426 427 := single 426 ⟨step426, Or.inr fail426⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step427 : walk 54 4096 0x33882c00000001 = 0x2ec4e000000001 := by decide +kernel

private theorem fail427 : rejected 54 27 0 0x33882c00000001 = true ∧
    rejected 54 27 4 0x33882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row427 : Rows 427 428 := single 427 ⟨step427, Or.inr fail427⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step428 : walk 54 4096 0x2ec4e000000001 = 0x2829bc00000001 := by decide +kernel

private theorem fail428 : rejected 54 27 0 0x2ec4e000000001 = true ∧
    rejected 54 27 4 0x2ec4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row428 : Rows 428 429 := single 428 ⟨step428, Or.inr fail428⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step429 : walk 54 4096 0x2829bc00000001 = 0x32953000000001 := by decide +kernel

private theorem fail429 : rejected 54 27 0 0x2829bc00000001 = true ∧
    rejected 54 27 4 0x2829bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row429 : Rows 429 430 := single 429 ⟨step429, Or.inr fail429⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step430 : walk 54 4096 0x32953000000001 = 0x74b4c00000001 := by decide +kernel

private theorem fail430 : rejected 54 27 0 0x32953000000001 = true ∧
    rejected 54 27 4 0x32953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row430 : Rows 430 431 := single 430 ⟨step430, Or.inr fail430⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step431 : walk 54 4096 0x74b4c00000001 = 0x13c20000000001 := by decide +kernel

private theorem fail431 : rejected 54 27 0 0x74b4c00000001 = true ∧
    rejected 54 27 4 0x74b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row431 : Rows 431 432 := single 431 ⟨step431, Or.inr fail431⟩

theorem page_416_432 : Rows 416 432 :=
  (join (join (join (join row416 row417) (join row418 row419)) (join (join row420 row421) (join row422 row423))) (join (join (join row424 row425) (join row426 row427)) (join (join row428 row429) (join row430 row431))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_416_432
