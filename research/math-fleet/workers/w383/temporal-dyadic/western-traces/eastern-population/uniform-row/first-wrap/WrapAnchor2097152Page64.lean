prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step64 : walk 54 4096 0x31000000000001 = 0x8cd9c00000001 := by decide +kernel

private theorem fail64 : rejected 54 27 0 0x31000000000001 = true ∧
    rejected 54 27 4 0x31000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row64 : Rows 64 65 := single 64 ⟨step64, Or.inr fail64⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step65 : walk 54 4096 0x8cd9c00000001 = 0x23581000000001 := by decide +kernel

private theorem fail65 : rejected 54 27 0 0x8cd9c00000001 = true ∧
    rejected 54 27 4 0x8cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row65 : Rows 65 66 := single 65 ⟨step65, Or.inr fail65⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step66 : walk 54 4096 0x23581000000001 = 0x2ed2ac00000001 := by decide +kernel

private theorem fail66 : rejected 54 27 0 0x23581000000001 = true ∧
    rejected 54 27 4 0x23581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row66 : Rows 66 67 := single 66 ⟨step66, Or.inr fail66⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step67 : walk 54 4096 0x2ed2ac00000001 = 0x16ec6000000001 := by decide +kernel

private theorem fail67 : rejected 54 27 0 0x2ed2ac00000001 = true ∧
    rejected 54 27 4 0x2ed2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row67 : Rows 67 68 := single 67 ⟨step67, Or.inr fail67⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step68 : walk 54 4096 0x16ec6000000001 = 0x261e3c00000001 := by decide +kernel

private theorem fail68 : rejected 54 27 0 0x16ec6000000001 = true ∧
    rejected 54 27 4 0x16ec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row68 : Rows 68 69 := single 68 ⟨step68, Or.inr fail68⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step69 : walk 54 4096 0x261e3c00000001 = 0x2552b000000001 := by decide +kernel

private theorem fail69 : rejected 54 27 0 0x261e3c00000001 = true ∧
    rejected 54 27 4 0x261e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row69 : Rows 69 70 := single 69 ⟨step69, Or.inr fail69⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step70 : walk 54 4096 0x2552b000000001 = 0xa88cc00000001 := by decide +kernel

private theorem fail70 : rejected 54 27 0 0x2552b000000001 = true ∧
    rejected 54 27 4 0x2552b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row70 : Rows 70 71 := single 70 ⟨step70, Or.inr fail70⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step71 : walk 54 4096 0xa88cc00000001 = 0x3dd38000000001 := by decide +kernel

private theorem fail71 : rejected 54 27 0 0xa88cc00000001 = true ∧
    rejected 54 27 4 0xa88cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row71 : Rows 71 72 := single 71 ⟨step71, Or.inr fail71⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step72 : walk 54 4096 0x3dd38000000001 = 0xf381c00000001 := by decide +kernel

private theorem fail72 : rejected 54 27 0 0x3dd38000000001 = true ∧
    rejected 54 27 4 0x3dd38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row72 : Rows 72 73 := single 72 ⟨step72, Or.inr fail72⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step73 : walk 54 4096 0xf381c00000001 = 0x25439000000001 := by decide +kernel

private theorem fail73 : rejected 54 27 0 0xf381c00000001 = true ∧
    rejected 54 27 4 0xf381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row73 : Rows 73 74 := single 73 ⟨step73, Or.inr fail73⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step74 : walk 54 4096 0x25439000000001 = 0x23702c00000001 := by decide +kernel

private theorem fail74 : rejected 54 27 0 0x25439000000001 = true ∧
    rejected 54 27 4 0x25439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row74 : Rows 74 75 := single 74 ⟨step74, Or.inr fail74⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step75 : walk 54 4096 0x23702c00000001 = 0x129ce000000001 := by decide +kernel

private theorem fail75 : rejected 54 27 0 0x23702c00000001 = true ∧
    rejected 54 27 4 0x23702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row75 : Rows 75 76 := single 75 ⟨step75, Or.inr fail75⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step76 : walk 54 4096 0x129ce000000001 = 0x2781bc00000001 := by decide +kernel

private theorem fail76 : rejected 54 27 0 0x129ce000000001 = true ∧
    rejected 54 27 4 0x129ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row76 : Rows 76 77 := single 76 ⟨step76, Or.inr fail76⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step77 : walk 54 4096 0x2781bc00000001 = 0x52d3000000001 := by decide +kernel

private theorem fail77 : rejected 54 27 0 0x2781bc00000001 = true ∧
    rejected 54 27 4 0x2781bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row77 : Rows 77 78 := single 77 ⟨step77, Or.inr fail77⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step78 : walk 54 4096 0x52d3000000001 = 0xdb34c00000001 := by decide +kernel

private theorem fail78 : rejected 54 27 0 0x52d3000000001 = true ∧
    rejected 54 27 4 0x52d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row78 : Rows 78 79 := single 78 ⟨step78, Or.inr fail78⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step79 : walk 54 4096 0xdb34c00000001 = 0x203a0000000001 := by decide +kernel

private theorem fail79 : rejected 54 27 0 0xdb34c00000001 = true ∧
    rejected 54 27 4 0xdb34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row79 : Rows 79 80 := single 79 ⟨step79, Or.inr fail79⟩

theorem page_64_80 : Rows 64 80 :=
  (join (join (join (join row64 row65) (join row66 row67)) (join (join row68 row69) (join row70 row71))) (join (join (join row72 row73) (join row74 row75)) (join (join row76 row77) (join row78 row79))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_64_80
