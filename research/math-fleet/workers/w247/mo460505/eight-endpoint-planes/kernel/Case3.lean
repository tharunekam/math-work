prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec3 : List Nat := [1, 4, 6, 9, 17, 29, 73, 75, 77, 79, 81, 83, 85]
theorem generate3 {P : Nat → Prop} (closed : Closed P) (p1 : P 1) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec3, P x := by
  have p9 : P 9 := closed 67 1 4 9 (by decide +kernel) p1 p4
  have p17 : P 17 := closed 69 1 6 17 (by decide +kernel) p1 p6
  have p29 : P 29 := closed 180 4 6 29 (by decide +kernel) p4 p6
  have p73 : P 73 := closed 79 1 29 73 (by decide +kernel) p1 p29
  have p75 : P 75 := closed 185 4 17 75 (by decide +kernel) p4 p17
  have p77 : P 77 := closed 378 9 17 77 (by decide +kernel) p9 p17
  have p79 : P 79 := closed 388 9 29 79 (by decide +kernel) p9 p29
  have p81 : P 81 := closed 677 17 29 81 (by decide +kernel) p17 p29
  have p83 : P 83 := closed 206 4 73 83 (by decide +kernel) p4 p73
  have p85 : P 85 := closed 208 4 79 85 (by decide +kernel) p4 p79
  intro x hx
  simp only [sec3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate3
end W247.Cube
