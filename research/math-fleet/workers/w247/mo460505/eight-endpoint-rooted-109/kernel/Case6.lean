prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec6 : List Nat := [2, 4, 5, 13, 19, 27, 101, 103, 50, 46, 105, 107, 38]
theorem generate6 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p4 : P 4) (p5 : P 5) :
    ∀ x ∈ sec6, P x := by
  have p13 : P 13 := closed 132 2 4 13 (by decide +kernel) p2 p4
  have p19 : P 19 := closed 133 2 5 19 (by decide +kernel) p2 p5
  have p27 : P 27 := closed 259 4 5 27 (by decide +kernel) p4 p5
  have p101 : P 101 := closed 145 2 27 101 (by decide +kernel) p2 p27
  have p103 : P 103 := closed 268 4 19 103 (by decide +kernel) p4 p19
  have p50 : P 50 := closed 710 13 19 50 (by decide +kernel) p13 p19
  have p46 : P 46 := closed 714 13 27 46 (by decide +kernel) p13 p27
  have p105 : P 105 := closed 956 19 27 105 (by decide +kernel) p19 p27
  have p107 : P 107 := closed 318 4 101 107 (by decide +kernel) p4 p101
  have p38 : P 38 := closed 282 4 46 38 (by decide +kernel) p4 p46
  intro x hx
  simp only [sec6,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate6
end W247.Cube
