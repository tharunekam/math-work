prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step160 : walk 54 4096 0x9780000000001 = 0x1f959c00000001 := by decide +kernel

private theorem fail160 : rejected 54 27 0 0x9780000000001 = true ∧
    rejected 54 27 4 0x9780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row160 : Rows 160 161 := single 160 ⟨step160, Or.inr fail160⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step161 : walk 54 4096 0x1f959c00000001 = 0x3a401000000001 := by decide +kernel

private theorem fail161 : rejected 54 27 0 0x1f959c00000001 = true ∧
    rejected 54 27 4 0x1f959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row161 : Rows 161 162 := single 161 ⟨step161, Or.inr fail161⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step162 : walk 54 4096 0x3a401000000001 = 0x53aac00000001 := by decide +kernel

private theorem fail162 : rejected 54 27 0 0x3a401000000001 = true ∧
    rejected 54 27 4 0x3a401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row162 : Rows 162 163 := single 162 ⟨step162, Or.inr fail162⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step163 : walk 54 4096 0x53aac00000001 = 0x15746000000001 := by decide +kernel

private theorem fail163 : rejected 54 27 0 0x53aac00000001 = true ∧
    rejected 54 27 4 0x53aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row163 : Rows 163 164 := single 163 ⟨step163, Or.inr fail163⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step164 : walk 54 4096 0x15746000000001 = 0x9263c00000001 := by decide +kernel

private theorem fail164 : rejected 54 27 0 0x15746000000001 = true ∧
    rejected 54 27 4 0x15746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row164 : Rows 164 165 := single 164 ⟨step164, Or.inr fail164⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step165 : walk 54 4096 0x9263c00000001 = 0x9fab000000001 := by decide +kernel

private theorem fail165 : rejected 54 27 0 0x9263c00000001 = true ∧
    rejected 54 27 4 0x9263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row165 : Rows 165 166 := single 165 ⟨step165, Or.inr fail165⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step166 : walk 54 4096 0x9fab000000001 = 0x1710cc00000001 := by decide +kernel

private theorem fail166 : rejected 54 27 0 0x9fab000000001 = true ∧
    rejected 54 27 4 0x9fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row166 : Rows 166 167 := single 166 ⟨step166, Or.inr fail166⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step167 : walk 54 4096 0x1710cc00000001 = 0x39cb8000000001 := by decide +kernel

private theorem fail167 : rejected 54 27 0 0x1710cc00000001 = true ∧
    rejected 54 27 4 0x1710cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row167 : Rows 167 168 := single 167 ⟨step167, Or.inr fail167⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step168 : walk 54 4096 0x39cb8000000001 = 0x37c01c00000001 := by decide +kernel

private theorem fail168 : rejected 54 27 0 0x39cb8000000001 = true ∧
    rejected 54 27 4 0x39cb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row168 : Rows 168 169 := single 168 ⟨step168, Or.inr fail168⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step169 : walk 54 4096 0x37c01c00000001 = 0x2d4b9000000001 := by decide +kernel

private theorem fail169 : rejected 54 27 0 0x37c01c00000001 = true ∧
    rejected 54 27 4 0x37c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row169 : Rows 169 170 := single 169 ⟨step169, Or.inr fail169⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step170 : walk 54 4096 0x2d4b9000000001 = 0xb882c00000001 := by decide +kernel

private theorem fail170 : rejected 54 27 0 0x2d4b9000000001 = true ∧
    rejected 54 27 4 0x2d4b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row170 : Rows 170 171 := single 170 ⟨step170, Or.inr fail170⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step171 : walk 54 4096 0xb882c00000001 = 0x6c4e000000001 := by decide +kernel

private theorem fail171 : rejected 54 27 0 0xb882c00000001 = true ∧
    rejected 54 27 4 0xb882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row171 : Rows 171 172 := single 171 ⟨step171, Or.inr fail171⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step172 : walk 54 4096 0x6c4e000000001 = 0x3029bc00000001 := by decide +kernel

private theorem fail172 : rejected 54 27 0 0x6c4e000000001 = true ∧
    rejected 54 27 4 0x6c4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row172 : Rows 172 173 := single 172 ⟨step172, Or.inr fail172⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step173 : walk 54 4096 0x3029bc00000001 = 0x1a953000000001 := by decide +kernel

private theorem fail173 : rejected 54 27 0 0x3029bc00000001 = true ∧
    rejected 54 27 4 0x3029bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row173 : Rows 173 174 := single 173 ⟨step173, Or.inr fail173⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step174 : walk 54 4096 0x1a953000000001 = 0x3f4b4c00000001 := by decide +kernel

private theorem fail174 : rejected 54 27 0 0x1a953000000001 = true ∧
    rejected 54 27 4 0x1a953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row174 : Rows 174 175 := single 174 ⟨step174, Or.inr fail174⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step175 : walk 54 4096 0x3f4b4c00000001 = 0x2bc20000000001 := by decide +kernel

private theorem fail175 : rejected 54 27 0 0x3f4b4c00000001 = true ∧
    rejected 54 27 4 0x3f4b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row175 : Rows 175 176 := single 175 ⟨step175, Or.inr fail175⟩

theorem page_160_176 : Rows 160 176 :=
  (join (join (join (join row160 row161) (join row162 row163)) (join (join row164 row165) (join row166 row167))) (join (join (join row168 row169) (join row170 row171)) (join (join row172 row173) (join row174 row175))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_160_176
