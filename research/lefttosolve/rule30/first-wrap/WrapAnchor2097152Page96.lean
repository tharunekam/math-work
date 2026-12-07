prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step96 : walk 54 4096 0x34780000000001 = 0x2e959c00000001 := by decide +kernel

private theorem fail96 : rejected 54 27 0 0x34780000000001 = true ∧
    rejected 54 27 4 0x34780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row96 : Rows 96 97 := single 96 ⟨step96, Or.inr fail96⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step97 : walk 54 4096 0x2e959c00000001 = 0x17401000000001 := by decide +kernel

private theorem fail97 : rejected 54 27 0 0x2e959c00000001 = true ∧
    rejected 54 27 4 0x2e959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row97 : Rows 97 98 := single 97 ⟨step97, Or.inr fail97⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step98 : walk 54 4096 0x17401000000001 = 0x123aac00000001 := by decide +kernel

private theorem fail98 : rejected 54 27 0 0x17401000000001 = true ∧
    rejected 54 27 4 0x17401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row98 : Rows 98 99 := single 98 ⟨step98, Or.inr fail98⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step99 : walk 54 4096 0x123aac00000001 = 0x34746000000001 := by decide +kernel

private theorem fail99 : rejected 54 27 0 0x123aac00000001 = true ∧
    rejected 54 27 4 0x123aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row99 : Rows 99 100 := single 99 ⟨step99, Or.inr fail99⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step100 : walk 54 4096 0x34746000000001 = 0x18263c00000001 := by decide +kernel

private theorem fail100 : rejected 54 27 0 0x34746000000001 = true ∧
    rejected 54 27 4 0x34746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row100 : Rows 100 101 := single 100 ⟨step100, Or.inr fail100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step101 : walk 54 4096 0x18263c00000001 = 0x20fab000000001 := by decide +kernel

private theorem fail101 : rejected 54 27 0 0x18263c00000001 = true ∧
    rejected 54 27 4 0x18263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row101 : Rows 101 102 := single 101 ⟨step101, Or.inr fail101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step102 : walk 54 4096 0x20fab000000001 = 0x1810cc00000001 := by decide +kernel

private theorem fail102 : rejected 54 27 0 0x20fab000000001 = true ∧
    rejected 54 27 4 0x20fab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row102 : Rows 102 103 := single 102 ⟨step102, Or.inr fail102⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step103 : walk 54 4096 0x1810cc00000001 = 0x8cb8000000001 := by decide +kernel

private theorem fail103 : rejected 54 27 0 0x1810cc00000001 = true ∧
    rejected 54 27 4 0x1810cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row103 : Rows 103 104 := single 103 ⟨step103, Or.inr fail103⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step104 : walk 54 4096 0x8cb8000000001 = 0x10c01c00000001 := by decide +kernel

private theorem fail104 : rejected 54 27 0 0x8cb8000000001 = true ∧
    rejected 54 27 4 0x8cb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row104 : Rows 104 105 := single 104 ⟨step104, Or.inr fail104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step105 : walk 54 4096 0x10c01c00000001 = 0x124b9000000001 := by decide +kernel

private theorem fail105 : rejected 54 27 0 0x10c01c00000001 = true ∧
    rejected 54 27 4 0x10c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row105 : Rows 105 106 := single 105 ⟨step105, Or.inr fail105⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step106 : walk 54 4096 0x124b9000000001 = 0xa882c00000001 := by decide +kernel

private theorem fail106 : rejected 54 27 0 0x124b9000000001 = true ∧
    rejected 54 27 4 0x124b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row106 : Rows 106 107 := single 106 ⟨step106, Or.inr fail106⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step107 : walk 54 4096 0xa882c00000001 = 0x2dc4e000000001 := by decide +kernel

private theorem fail107 : rejected 54 27 0 0xa882c00000001 = true ∧
    rejected 54 27 4 0xa882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row107 : Rows 107 108 := single 107 ⟨step107, Or.inr fail107⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step108 : walk 54 4096 0x2dc4e000000001 = 0x2329bc00000001 := by decide +kernel

private theorem fail108 : rejected 54 27 0 0x2dc4e000000001 = true ∧
    rejected 54 27 4 0x2dc4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row108 : Rows 108 109 := single 108 ⟨step108, Or.inr fail108⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step109 : walk 54 4096 0x2329bc00000001 = 0x1d953000000001 := by decide +kernel

private theorem fail109 : rejected 54 27 0 0x2329bc00000001 = true ∧
    rejected 54 27 4 0x2329bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row109 : Rows 109 110 := single 109 ⟨step109, Or.inr fail109⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step110 : walk 54 4096 0x1d953000000001 = 0x204b4c00000001 := by decide +kernel

private theorem fail110 : rejected 54 27 0 0x1d953000000001 = true ∧
    rejected 54 27 4 0x1d953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row110 : Rows 110 111 := single 110 ⟨step110, Or.inr fail110⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step111 : walk 54 4096 0x204b4c00000001 = 0x1ac20000000001 := by decide +kernel

private theorem fail111 : rejected 54 27 0 0x204b4c00000001 = true ∧
    rejected 54 27 4 0x204b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row111 : Rows 111 112 := single 111 ⟨step111, Or.inr fail111⟩

theorem page_96_112 : Rows 96 112 :=
  (join (join (join (join row96 row97) (join row98 row99)) (join (join row100 row101) (join row102 row103))) (join (join (join row104 row105) (join row106 row107)) (join (join row108 row109) (join row110 row111))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_96_112
