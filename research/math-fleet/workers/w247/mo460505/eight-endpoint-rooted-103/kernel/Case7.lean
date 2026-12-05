prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec7 : List Nat := [2, 4, 6, 13, 21, 29, 109, 111, 113, 115, 42, 117, 119]
theorem generate7 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec7, P x := by
  have p13 : P 13 := closed 132 2 4 13 (by decide +kernel) p2 p4
  have p21 : P 21 := closed 134 2 6 21 (by decide +kernel) p2 p6
  have p29 : P 29 := closed 260 4 6 29 (by decide +kernel) p4 p6
  have p109 : P 109 := closed 147 2 29 109 (by decide +kernel) p2 p29
  have p111 : P 111 := closed 270 4 21 111 (by decide +kernel) p4 p21
  have p113 : P 113 := closed 702 13 21 113 (by decide +kernel) p13 p21
  have p115 : P 115 := closed 706 13 29 115 (by decide +kernel) p13 p29
  have p42 : P 42 := closed 1010 21 29 42 (by decide +kernel) p21 p29
  have p117 : P 117 := closed 319 4 109 117 (by decide +kernel) p4 p109
  have p119 : P 119 := closed 321 4 115 119 (by decide +kernel) p4 p115
  intro x hx
  simp only [sec7,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate7
end W247.Cube
