prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec7 : List Nat := [2, 4, 6, 13, 21, 29, 32, 34, 117, 119, 121, 123, 125]
theorem generate7 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec7, P x := by
  have p13 : P 13 := closed 104 2 4 13 (by decide +kernel) p2 p4
  have p21 : P 21 := closed 106 2 6 21 (by decide +kernel) p2 p6
  have p29 : P 29 := closed 180 4 6 29 (by decide +kernel) p4 p6
  have p32 : P 32 := closed 116 2 29 32 (by decide +kernel) p2 p29
  have p34 : P 34 := closed 187 4 21 34 (by decide +kernel) p4 p21
  have p117 : P 117 := closed 532 13 21 117 (by decide +kernel) p13 p21
  have p119 : P 119 := closed 536 13 29 119 (by decide +kernel) p13 p29
  have p121 : P 121 := closed 805 21 29 121 (by decide +kernel) p21 p29
  have p123 : P 123 := closed 192 4 32 123 (by decide +kernel) p4 p32
  have p125 : P 125 := closed 217 4 119 125 (by decide +kernel) p4 p119
  intro x hx
  simp only [sec7,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate7
end W247.Cube
