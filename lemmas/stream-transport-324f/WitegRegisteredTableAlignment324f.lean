import WitegTableAssembly324f
import WitegTableWire00
import WitegTableWire01
import WitegTableWire02
import WitegTableWire03
import WitegTableWire04
import WitegTableWire05
import WitegTableWire06
import WitegTableWire07
import WitegTableWire08
import WitegTableWire09
import WitegTableWire10
import WitegTableWire11
import WitegTableWire12
import WitegTableWire13
import WitegTableWire14
import WitegTableWire15
import WitegTableWire16
import WitegTableWire17
import WitegTableWire18
import WitegTableWire19
import WitegTableWire20
import WitegTableWire21
import WitegTableWire22
import WitegTableWire23
import WitegTableWire24
import WitegTableWire25
import WitegTableWire26
import WitegTableWire27
import WitegTableWire28
import WitegTableWire29
namespace WitegRegisteredTableAlignment324f
open StreamTable324f WitegRejectedCover WitegNumericInstructions WitegPrintableRows
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem ordinary_table : Rows ordinaryRows ordinaryCells ordinaryStreams :=
  WitegTableAssembly324f.ordinary_table WitegTableShard00.entries WitegTableShard00.archived WitegTableShard01.entries WitegTableShard01.archived WitegTableShard02.entries WitegTableShard02.archived WitegTableShard03.entries WitegTableShard03.archived WitegTableShard04.entries WitegTableShard04.archived WitegTableShard05.entries WitegTableShard05.archived WitegTableShard06.entries WitegTableShard06.archived WitegTableShard07.entries WitegTableShard07.archived WitegTableShard08.entries WitegTableShard08.archived WitegTableShard09.entries WitegTableShard09.archived WitegTableShard10.entries WitegTableShard10.archived WitegTableShard11.entries WitegTableShard11.archived WitegTableShard12.entries WitegTableShard12.archived WitegTableShard13.entries WitegTableShard13.archived WitegTableShard14.entries WitegTableShard14.archived WitegTableShard15.entries WitegTableShard15.archived WitegTableShard16.entries WitegTableShard16.archived WitegTableShard17.entries WitegTableShard17.archived WitegTableShard18.entries WitegTableShard18.archived WitegTableShard19.entries WitegTableShard19.archived WitegTableShard20.entries WitegTableShard20.archived WitegTableShard21.entries WitegTableShard21.archived WitegTableShard22.entries WitegTableShard22.archived WitegTableShard23.entries WitegTableShard23.archived WitegTableShard24.entries WitegTableShard24.archived WitegTableShard25.entries WitegTableShard25.archived WitegTableShard26.entries WitegTableShard26.archived
theorem ordinary_lengths : ordinaryRows.length = 849 ∧ ordinaryCells.length = 849 ∧ ordinaryStreams.length = 849 := by
  obtain ⟨a,b⟩ := Rows.lengths ordinary_table
  have h : ordinaryRows.length = 849 := rfl
  exact ⟨h,a.symm.trans h,b.symm.trans h⟩
#print axioms ordinary_table
#print axioms ordinary_lengths
theorem sixHoles_table : Rows sixHoleRows sixHolesCells sixHolesStreams :=
  WitegTableAssembly324f.sixHoles_table WitegTableShard27.entries WitegTableShard27.archived WitegTableShard28.entries WitegTableShard28.archived WitegTableShard29.entries WitegTableShard29.archived
theorem sixHoles_lengths : sixHoleRows.length = 73 ∧ sixHolesCells.length = 73 ∧ sixHolesStreams.length = 73 := by
  obtain ⟨a,b⟩ := Rows.lengths sixHoles_table
  have h : sixHoleRows.length = 73 := rfl
  exact ⟨h,a.symm.trans h,b.symm.trans h⟩
#print axioms sixHoles_table
#print axioms sixHoles_lengths
end WitegRegisteredTableAlignment324f
