prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step144 : walk 54 4096 0x153a0000000001 = 0x1a0b9c00000001 := by decide +kernel

private theorem fail144 : rejected 54 27 0 0x153a0000000001 = true ∧
    rejected 54 27 4 0x153a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row144 : Rows 144 145 := single 144 ⟨step144, Or.inr fail144⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step145 : walk 54 4096 0x1a0b9c00000001 = 0x3ab21000000001 := by decide +kernel

private theorem fail145 : rejected 54 27 0 0x1a0b9c00000001 = true ∧
    rejected 54 27 4 0x1a0b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row145 : Rows 145 146 := single 145 ⟨step145, Or.inr fail145⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step146 : walk 54 4096 0x3ab21000000001 = 0x17a0ac00000001 := by decide +kernel

private theorem fail146 : rejected 54 27 0 0x3ab21000000001 = true ∧
    rejected 54 27 4 0x3ab21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row146 : Rows 146 147 := single 146 ⟨step146, Or.inr fail146⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step147 : walk 54 4096 0x17a0ac00000001 = 0x13ee6000000001 := by decide +kernel

private theorem fail147 : rejected 54 27 0 0x17a0ac00000001 = true ∧
    rejected 54 27 4 0x17a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row147 : Rows 147 148 := single 147 ⟨step147, Or.inr fail147⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step148 : walk 54 4096 0x13ee6000000001 = 0x281c3c00000001 := by decide +kernel

private theorem fail148 : rejected 54 27 0 0x13ee6000000001 = true ∧
    rejected 54 27 4 0x13ee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row148 : Rows 148 149 := single 148 ⟨step148, Or.inr fail148⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step149 : walk 54 4096 0x281c3c00000001 = 0x1f4b000000001 := by decide +kernel

private theorem fail149 : rejected 54 27 0 0x281c3c00000001 = true ∧
    rejected 54 27 4 0x281c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row149 : Rows 149 150 := single 149 ⟨step149, Or.inr fail149⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step150 : walk 54 4096 0x1f4b000000001 = 0x2ecacc00000001 := by decide +kernel

private theorem fail150 : rejected 54 27 0 0x1f4b000000001 = true ∧
    rejected 54 27 4 0x1f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row150 : Rows 150 151 := single 150 ⟨step150, Or.inr fail150⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step151 : walk 54 4096 0x2ecacc00000001 = 0xa218000000001 := by decide +kernel

private theorem fail151 : rejected 54 27 0 0x2ecacc00000001 = true ∧
    rejected 54 27 4 0x2ecacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row151 : Rows 151 152 := single 151 ⟨step151, Or.inr fail151⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step152 : walk 54 4096 0xa218000000001 = 0x2d821c00000001 := by decide +kernel

private theorem fail152 : rejected 54 27 0 0xa218000000001 = true ∧
    rejected 54 27 4 0xa218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row152 : Rows 152 153 := single 152 ⟨step152, Or.inr fail152⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step153 : walk 54 4096 0x2d821c00000001 = 0x14099000000001 := by decide +kernel

private theorem fail153 : rejected 54 27 0 0x2d821c00000001 = true ∧
    rejected 54 27 4 0x2d821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row153 : Rows 153 154 := single 153 ⟨step153, Or.inr fail153⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step154 : walk 54 4096 0x14099000000001 = 0x2f922c00000001 := by decide +kernel

private theorem fail154 : rejected 54 27 0 0x14099000000001 = true ∧
    rejected 54 27 4 0x14099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row154 : Rows 154 155 := single 154 ⟨step154, Or.inr fail154⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step155 : walk 54 4096 0x2f922c00000001 = 0xb42e000000001 := by decide +kernel

private theorem fail155 : rejected 54 27 0 0x2f922c00000001 = true ∧
    rejected 54 27 4 0x2f922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row155 : Rows 155 156 := single 155 ⟨step155, Or.inr fail155⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step156 : walk 54 4096 0xb42e000000001 = 0x28d3bc00000001 := by decide +kernel

private theorem fail156 : rejected 54 27 0 0xb42e000000001 = true ∧
    rejected 54 27 4 0xb42e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row156 : Rows 156 157 := single 156 ⟨step156, Or.inr fail156⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step157 : walk 54 4096 0x28d3bc00000001 = 0x31db3000000001 := by decide +kernel

private theorem fail157 : rejected 54 27 0 0x28d3bc00000001 = true ∧
    rejected 54 27 4 0x28d3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row157 : Rows 157 158 := single 157 ⟨step157, Or.inr fail157⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step158 : walk 54 4096 0x31db3000000001 = 0x17114c00000001 := by decide +kernel

private theorem fail158 : rejected 54 27 0 0x31db3000000001 = true ∧
    rejected 54 27 4 0x31db3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row158 : Rows 158 159 := single 158 ⟨step158, Or.inr fail158⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step159 : walk 54 4096 0x17114c00000001 = 0x9780000000001 := by decide +kernel

private theorem fail159 : rejected 54 27 0 0x17114c00000001 = true ∧
    rejected 54 27 4 0x17114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row159 : Rows 159 160 := single 159 ⟨step159, Or.inr fail159⟩

theorem page_144_160 : Rows 144 160 :=
  (join (join (join (join row144 row145) (join row146 row147)) (join (join row148 row149) (join row150 row151))) (join (join (join row152 row153) (join row154 row155)) (join (join row156 row157) (join row158 row159))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_144_160
