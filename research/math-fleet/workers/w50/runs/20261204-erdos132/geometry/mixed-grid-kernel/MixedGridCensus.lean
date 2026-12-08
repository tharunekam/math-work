import MixedG1C0
import MixedG2C0
import MixedG2C1
import MixedG2C2
import MixedG2C3
import MixedG2C4
import MixedG2C5
import MixedG2C6
import MixedG2C7
import MixedG2C8
import MixedG2C9
import MixedG3C0
import MixedG4C0
import MixedG4C1
import MixedG4C2
import MixedG4C3
import MixedG4C4
import MixedG4C5
import MixedG6C0
import MixedG6C1
import MixedG6C2
import MixedG6C3
import MixedG6C4
import MixedG6C5
import MixedG6C6
import MixedG6C7
import MixedG6C8
import MixedG6C9
import MixedG6C10
import MixedG6C11
import MixedG6C12
import MixedG6C13
import MixedG6C14
import MixedG6C15
import MixedG7C0
import MixedG7C1
import MixedG7C2
import MixedG7C3
import MixedG0C0
import MixedG0C1
import MixedG0C2
import MixedG0C3
import MixedG0C4
import MixedG0C5
import MixedG0C6
import MixedG0C7
import MixedG0C8
import MixedG0C9
import MixedG5C0
import MixedG5C1
import MixedG5C2
import MixedG5C3
import MixedG5C4
import MixedG5C5
import MixedG5C6
import MixedG5C7
import MixedG5C8
import MixedG5C9
import MixedG5C10
import MixedG5C11
import MixedG5C12
import MixedG5C13
import MixedG5C14
import MixedG5C15
import MixedG5C16
import MixedG5C17
import MixedG5C18
import MixedG5C19
import MixedG5C20
import MixedG5C21
import MixedG5C22
import MixedG5C23
import MixedG5C24
import MixedG5C25

namespace Erdos132.MixedGridCore
set_option maxRecDepth 30000
private theorem checkedCons {p : Case → Bool} {c : Case} {cs : List Case} (hc : p c = true) (hl : cs.all p = true) : (c::cs).all p = true := by simp only [List.all_cons, hc, hl, Bool.and_self]
def excludedCharts : List Case := [MixedG1C0.data,MixedG2C0.data,MixedG2C1.data,MixedG2C2.data,MixedG2C3.data,MixedG2C4.data,MixedG2C5.data,MixedG2C6.data,MixedG2C7.data,MixedG2C8.data,MixedG2C9.data,MixedG3C0.data,MixedG4C0.data,MixedG4C1.data,MixedG4C2.data,MixedG4C3.data,MixedG4C4.data,MixedG4C5.data,MixedG6C0.data,MixedG6C1.data,MixedG6C2.data,MixedG6C3.data,MixedG6C4.data,MixedG6C5.data,MixedG6C6.data,MixedG6C7.data,MixedG6C8.data,MixedG6C9.data,MixedG6C10.data,MixedG6C11.data,MixedG6C12.data,MixedG6C13.data,MixedG6C14.data,MixedG6C15.data,MixedG7C0.data,MixedG7C1.data,MixedG7C2.data,MixedG7C3.data]
theorem excludedCharts_checked : excludedCharts.all coreExcluded = true :=
  checkedCons MixedG1C0.grade (checkedCons MixedG2C0.grade (checkedCons MixedG2C1.grade (checkedCons MixedG2C2.grade (checkedCons MixedG2C3.grade (checkedCons MixedG2C4.grade (checkedCons MixedG2C5.grade (checkedCons MixedG2C6.grade (checkedCons MixedG2C7.grade (checkedCons MixedG2C8.grade (checkedCons MixedG2C9.grade (checkedCons MixedG3C0.grade (checkedCons MixedG4C0.grade (checkedCons MixedG4C1.grade (checkedCons MixedG4C2.grade (checkedCons MixedG4C3.grade (checkedCons MixedG4C4.grade (checkedCons MixedG4C5.grade (checkedCons MixedG6C0.grade (checkedCons MixedG6C1.grade (checkedCons MixedG6C2.grade (checkedCons MixedG6C3.grade (checkedCons MixedG6C4.grade (checkedCons MixedG6C5.grade (checkedCons MixedG6C6.grade (checkedCons MixedG6C7.grade (checkedCons MixedG6C8.grade (checkedCons MixedG6C9.grade (checkedCons MixedG6C10.grade (checkedCons MixedG6C11.grade (checkedCons MixedG6C12.grade (checkedCons MixedG6C13.grade (checkedCons MixedG6C14.grade (checkedCons MixedG6C15.grade (checkedCons MixedG7C0.grade (checkedCons MixedG7C1.grade (checkedCons MixedG7C2.grade (checkedCons MixedG7C3.grade (rfl))))))))))))))))))))))))))))))))))))))
#print axioms excludedCharts_checked
def survivingCharts : List Case := [MixedG0C0.data,MixedG0C1.data,MixedG0C2.data,MixedG0C3.data,MixedG0C4.data,MixedG0C5.data,MixedG0C6.data,MixedG0C7.data,MixedG0C8.data,MixedG0C9.data,MixedG5C0.data,MixedG5C1.data,MixedG5C2.data,MixedG5C3.data,MixedG5C4.data,MixedG5C5.data,MixedG5C6.data,MixedG5C7.data,MixedG5C8.data,MixedG5C9.data,MixedG5C10.data,MixedG5C11.data,MixedG5C12.data,MixedG5C13.data,MixedG5C14.data,MixedG5C15.data,MixedG5C16.data,MixedG5C17.data,MixedG5C18.data,MixedG5C19.data,MixedG5C20.data,MixedG5C21.data,MixedG5C22.data,MixedG5C23.data,MixedG5C24.data,MixedG5C25.data]
theorem survivingCharts_checked : survivingCharts.all eightEdges = true :=
  checkedCons MixedG0C0.grade (checkedCons MixedG0C1.grade (checkedCons MixedG0C2.grade (checkedCons MixedG0C3.grade (checkedCons MixedG0C4.grade (checkedCons MixedG0C5.grade (checkedCons MixedG0C6.grade (checkedCons MixedG0C7.grade (checkedCons MixedG0C8.grade (checkedCons MixedG0C9.grade (checkedCons MixedG5C0.grade (checkedCons MixedG5C1.grade (checkedCons MixedG5C2.grade (checkedCons MixedG5C3.grade (checkedCons MixedG5C4.grade (checkedCons MixedG5C5.grade (checkedCons MixedG5C6.grade (checkedCons MixedG5C7.grade (checkedCons MixedG5C8.grade (checkedCons MixedG5C9.grade (checkedCons MixedG5C10.grade (checkedCons MixedG5C11.grade (checkedCons MixedG5C12.grade (checkedCons MixedG5C13.grade (checkedCons MixedG5C14.grade (checkedCons MixedG5C15.grade (checkedCons MixedG5C16.grade (checkedCons MixedG5C17.grade (checkedCons MixedG5C18.grade (checkedCons MixedG5C19.grade (checkedCons MixedG5C20.grade (checkedCons MixedG5C21.grade (checkedCons MixedG5C22.grade (checkedCons MixedG5C23.grade (checkedCons MixedG5C24.grade (checkedCons MixedG5C25.grade (rfl))))))))))))))))))))))))))))))))))))
#print axioms survivingCharts_checked
theorem final_bound {c : Case} (h : c ∈ survivingCharts) (choose : Nat → Bool) :
    let mask := selectMask choose ((indices c).filter fun i => !c.star.testBit i) c.star
    isClique c mask = true → edgeCount c mask ≤ 8 :=
  eightEdges_any_choice c choose (List.all_eq_true.mp survivingCharts_checked c h)
#print axioms final_bound
end Erdos132.MixedGridCore
