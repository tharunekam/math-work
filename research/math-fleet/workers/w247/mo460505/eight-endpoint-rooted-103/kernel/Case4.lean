prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec4 : List Nat := [2, 3, 5, 11, 19, 23, 77, 79, 81, 52, 83, 85, 87]
theorem generate4 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p3 : P 3) (p5 : P 5) :
    ∀ x ∈ sec4, P x := by
  have p11 : P 11 := closed 131 2 3 11 (by decide +kernel) p2 p3
  have p19 : P 19 := closed 133 2 5 19 (by decide +kernel) p2 p5
  have p23 : P 23 := closed 196 3 5 23 (by decide +kernel) p3 p5
  have p77 : P 77 := closed 141 2 23 77 (by decide +kernel) p2 p23
  have p79 : P 79 := closed 205 3 19 79 (by decide +kernel) p3 p19
  have p81 : P 81 := closed 620 11 19 81 (by decide +kernel) p11 p19
  have p52 : P 52 := closed 624 11 23 52 (by decide +kernel) p11 p23
  have p83 : P 83 := closed 934 19 23 83 (by decide +kernel) p19 p23
  have p85 : P 85 := closed 240 3 77 85 (by decide +kernel) p3 p77
  have p87 : P 87 := closed 224 3 52 87 (by decide +kernel) p3 p52
  intro x hx
  simp only [sec4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate4
end W247.Cube
