prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec1 : List Nat := [1, 3, 6, 7, 17, 25, 45, 47, 49, 40, 51, 53, 36]
theorem generate1 {P : Nat → Prop} (closed : Closed P) (p1 : P 1) (p3 : P 3) (p6 : P 6) :
    ∀ x ∈ sec1, P x := by
  have p7 : P 7 := closed 66 1 3 7 (by decide +kernel) p1 p3
  have p17 : P 17 := closed 69 1 6 17 (by decide +kernel) p1 p6
  have p25 : P 25 := closed 197 3 6 25 (by decide +kernel) p3 p6
  have p45 : P 45 := closed 78 1 25 45 (by decide +kernel) p1 p25
  have p47 : P 47 := closed 203 3 17 47 (by decide +kernel) p3 p17
  have p49 : P 49 := closed 448 7 17 49 (by decide +kernel) p7 p17
  have p40 : P 40 := closed 454 7 25 40 (by decide +kernel) p7 p25
  have p51 : P 51 := closed 860 17 25 51 (by decide +kernel) p17 p25
  have p53 : P 53 := closed 220 3 45 53 (by decide +kernel) p3 p45
  have p36 : P 36 := closed 215 3 40 36 (by decide +kernel) p3 p40
  intro x hx
  simp only [sec1,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate1
end W247.Cube
