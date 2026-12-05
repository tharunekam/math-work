prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec4 : List Nat := [2, 3, 5, 11, 19, 23, 74, 76, 87, 89, 91, 93, 95]
theorem generate4 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p3 : P 3) (p5 : P 5) :
    ∀ x ∈ sec4, P x := by
  have p11 : P 11 := closed 103 2 3 11 (by decide +kernel) p2 p3
  have p19 : P 19 := closed 105 2 5 19 (by decide +kernel) p2 p5
  have p23 : P 23 := closed 141 3 5 23 (by decide +kernel) p3 p5
  have p74 : P 74 := closed 113 2 23 74 (by decide +kernel) p2 p23
  have p76 : P 76 := closed 148 3 19 76 (by decide +kernel) p3 p19
  have p87 : P 87 := closed 462 11 19 87 (by decide +kernel) p11 p19
  have p89 : P 89 := closed 466 11 23 89 (by decide +kernel) p11 p23
  have p91 : P 91 := closed 735 19 23 91 (by decide +kernel) p19 p23
  have p93 : P 93 := closed 168 3 74 93 (by decide +kernel) p3 p74
  have p95 : P 95 := closed 170 3 89 95 (by decide +kernel) p3 p89
  intro x hx
  simp only [sec4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate4
end W247.Cube
