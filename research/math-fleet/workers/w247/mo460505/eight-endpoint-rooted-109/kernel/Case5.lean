prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec5 : List Nat := [2, 3, 6, 11, 21, 25, 89, 91, 93, 95, 70, 97, 99]
theorem generate5 {P : Nat → Prop} (closed : Closed P) (p2 : P 2) (p3 : P 3) (p6 : P 6) :
    ∀ x ∈ sec5, P x := by
  have p11 : P 11 := closed 131 2 3 11 (by decide +kernel) p2 p3
  have p21 : P 21 := closed 134 2 6 21 (by decide +kernel) p2 p6
  have p25 : P 25 := closed 197 3 6 25 (by decide +kernel) p3 p6
  have p89 : P 89 := closed 143 2 25 89 (by decide +kernel) p2 p25
  have p91 : P 91 := closed 207 3 21 91 (by decide +kernel) p3 p21
  have p93 : P 93 := closed 622 11 21 93 (by decide +kernel) p11 p21
  have p95 : P 95 := closed 626 11 25 95 (by decide +kernel) p11 p25
  have p70 : P 70 := closed 1026 21 25 70 (by decide +kernel) p21 p25
  have p97 : P 97 := closed 248 3 89 97 (by decide +kernel) p3 p89
  have p99 : P 99 := closed 249 3 95 99 (by decide +kernel) p3 p95
  intro x hx
  simp only [sec5,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate5
end W247.Cube
