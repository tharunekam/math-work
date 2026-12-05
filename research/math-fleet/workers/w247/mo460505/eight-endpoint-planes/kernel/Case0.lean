prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec0 : List Nat := [1, 3, 5, 7, 15, 23, 31, 33, 35, 37, 39, 41, 43]
theorem generate0 {P : Nat → Prop} (closed : Closed P) (p1 : P 1) (p3 : P 3) (p5 : P 5) :
    ∀ x ∈ sec0, P x := by
  have p7 : P 7 := closed 66 1 3 7 (by decide +kernel) p1 p3
  have p15 : P 15 := closed 68 1 5 15 (by decide +kernel) p1 p5
  have p23 : P 23 := closed 141 3 5 23 (by decide +kernel) p3 p5
  have p31 : P 31 := closed 76 1 23 31 (by decide +kernel) p1 p23
  have p33 : P 33 := closed 146 3 15 33 (by decide +kernel) p3 p15
  have p35 : P 35 := closed 302 7 15 35 (by decide +kernel) p7 p15
  have p37 : P 37 := closed 309 7 23 37 (by decide +kernel) p7 p23
  have p39 : P 39 := closed 613 15 23 39 (by decide +kernel) p15 p23
  have p41 : P 41 := closed 153 3 31 41 (by decide +kernel) p3 p31
  have p43 : P 43 := closed 157 3 37 43 (by decide +kernel) p3 p37
  intro x hx
  simp only [sec0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate0
end W247.Cube
