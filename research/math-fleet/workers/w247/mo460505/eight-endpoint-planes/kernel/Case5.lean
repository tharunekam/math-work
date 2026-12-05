prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec5 : List Nat := [2, 3, 6, 11, 21, 25, 60, 62, 97, 99, 101, 103, 105]
theorem generate5 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p3 : P 3) (p6 : P 6) :
    ∀ x ∈ sec5, P x := by
  have p11 : P 11 := closed 103 2 3 11 (by decide +kernel) p2 p3
  have p21 : P 21 := closed 106 2 6 21 (by decide +kernel) p2 p6
  have p25 : P 25 := closed 142 3 6 25 (by decide +kernel) p3 p6
  have p60 : P 60 := closed 114 2 25 60 (by decide +kernel) p2 p25
  have p62 : P 62 := closed 149 3 21 62 (by decide +kernel) p3 p21
  have p97 : P 97 := closed 464 11 21 97 (by decide +kernel) p11 p21
  have p99 : P 99 := closed 468 11 25 99 (by decide +kernel) p11 p25
  have p101 : P 101 := closed 801 21 25 101 (by decide +kernel) p21 p25
  have p103 : P 103 := closed 165 3 60 103 (by decide +kernel) p3 p60
  have p105 : P 105 := closed 173 3 99 105 (by decide +kernel) p3 p99
  intro x hx
  simp only [sec5,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate5
end W247.Cube
