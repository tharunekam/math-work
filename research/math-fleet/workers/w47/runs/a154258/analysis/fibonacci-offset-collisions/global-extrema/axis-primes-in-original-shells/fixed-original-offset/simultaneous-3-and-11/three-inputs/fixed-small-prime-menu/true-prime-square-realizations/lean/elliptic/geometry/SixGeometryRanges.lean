import SixGeometryBlock00
import SixGeometryBlock01
import SixGeometryBlock02
import SixGeometryBlock03
import SixGeometryBlock04
import SixGeometryBlock05
import SixGeometryBlock06
import SixGeometryBlock07
import SixGeometryBlock08
import SixGeometryBlock09
import SixGeometryBlock10
import SixGeometryBlock11
import SixGeometryBlock12
import SixGeometryBlock13
import SixGeometryBlock14
import SixGeometryBlock15
import SixGeometryBlock16
import SixGeometryBlock17
import SixGeometryBlock18
import SixGeometryBlock19
import SixGeometryBlock20
import SixGeometryBlock21
import SixGeometryBlock22
import SixGeometryBlock23
import SixGeometryBlock24
import SixGeometryBlock25
import SixGeometryBlock26
import SixGeometryBlock27
import SixGeometryBlock28
import SixGeometryBlock29
import SixGeometryBlock30

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixGeometry

private theorem blocks (k : Fin 31) : RowBlock k.val ∧ AxisBlock k.val := by
  fin_cases k
  · exact geometry_block_0
  · exact geometry_block_1
  · exact geometry_block_2
  · exact geometry_block_3
  · exact geometry_block_4
  · exact geometry_block_5
  · exact geometry_block_6
  · exact geometry_block_7
  · exact geometry_block_8
  · exact geometry_block_9
  · exact geometry_block_10
  · exact geometry_block_11
  · exact geometry_block_12
  · exact geometry_block_13
  · exact geometry_block_14
  · exact geometry_block_15
  · exact geometry_block_16
  · exact geometry_block_17
  · exact geometry_block_18
  · exact geometry_block_19
  · exact geometry_block_20
  · exact geometry_block_21
  · exact geometry_block_22
  · exact geometry_block_23
  · exact geometry_block_24
  · exact geometry_block_25
  · exact geometry_block_26
  · exact geometry_block_27
  · exact geometry_block_28
  · exact geometry_block_29
  · exact geometry_block_30

theorem all_rows {i j : ℕ} (ib : i < 366) (jb : j < 184) : AllRow i j := by
  have r := (blocks ⟨i/12,by omega⟩).1 ⟨i%12,by omega⟩ ⟨j,jb⟩
  change AllRow (12*(i/12)+i%12) j at r
  have e : 12*(i/12)+i%12=i := by omega
  rwa [e] at r

theorem all_axes {i j : ℕ} (ib : i < 368) (jb : j < 368) : AxisOK i j := by
  have r := (blocks ⟨i/12,by omega⟩).2 ⟨i%12,by omega⟩ ⟨j,jb⟩
  change AxisOK (12*(i/12)+i%12) j at r
  have e : 12*(i/12)+i%12=i := by omega
  rwa [e] at r

#print axioms all_rows
#print axioms all_axes
end A154258.SixGeometry
