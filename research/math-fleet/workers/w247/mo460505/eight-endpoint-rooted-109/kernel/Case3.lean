prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec3 : List Nat := [1, 4, 6, 9, 17, 29, 34, 67, 69, 32, 71, 73, 75]
theorem generate3 {P : Nat → Prop} (closed : Closed P) (p1 : P 1) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec3, P x := by
  have p9 : P 9 := closed 67 1 4 9 (by decide +kernel) p1 p4
  have p17 : P 17 := closed 69 1 6 17 (by decide +kernel) p1 p6
  have p29 : P 29 := closed 260 4 6 29 (by decide +kernel) p4 p6
  have p34 : P 34 := closed 82 1 29 34 (by decide +kernel) p1 p29
  have p67 : P 67 := closed 266 4 17 67 (by decide +kernel) p4 p17
  have p69 : P 69 := closed 536 9 17 69 (by decide +kernel) p9 p17
  have p32 : P 32 := closed 545 9 29 32 (by decide +kernel) p9 p29
  have p71 : P 71 := closed 882 17 29 71 (by decide +kernel) p17 p29
  have p73 : P 73 := closed 278 4 34 73 (by decide +kernel) p4 p34
  have p75 : P 75 := closed 276 4 32 75 (by decide +kernel) p4 p32
  intro x hx
  simp only [sec3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate3
end W247.Cube
