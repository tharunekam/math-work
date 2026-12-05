prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec6 : List Nat := [2, 4, 5, 13, 19, 27, 46, 48, 107, 109, 111, 113, 115]
theorem generate6 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p4 : P 4) (p5 : P 5) :
    ∀ x ∈ sec6, P x := by
  have p13 : P 13 := closed 104 2 4 13 (by decide +kernel) p2 p4
  have p19 : P 19 := closed 105 2 5 19 (by decide +kernel) p2 p5
  have p27 : P 27 := closed 179 4 5 27 (by decide +kernel) p4 p5
  have p46 : P 46 := closed 115 2 27 46 (by decide +kernel) p2 p27
  have p48 : P 48 := closed 186 4 19 48 (by decide +kernel) p4 p19
  have p107 : P 107 := closed 530 13 19 107 (by decide +kernel) p13 p19
  have p109 : P 109 := closed 534 13 27 109 (by decide +kernel) p13 p27
  have p111 : P 111 := closed 738 19 27 111 (by decide +kernel) p19 p27
  have p113 : P 113 := closed 199 4 46 113 (by decide +kernel) p4 p46
  have p115 : P 115 := closed 215 4 109 115 (by decide +kernel) p4 p109
  intro x hx
  simp only [sec6,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate6
end W247.Cube
