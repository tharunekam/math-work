prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def sec2 : List Nat := [1, 4, 5, 9, 15, 27, 59, 61, 63, 65, 67, 69, 71]
theorem generate2 {P : Nat → Prop} (closed : Closed P) (p1 : P 1) (p4 : P 4) (p5 : P 5) :
    ∀ x ∈ sec2, P x := by
  have p9 : P 9 := closed 67 1 4 9 (by decide +kernel) p1 p4
  have p15 : P 15 := closed 68 1 5 15 (by decide +kernel) p1 p5
  have p27 : P 27 := closed 179 4 5 27 (by decide +kernel) p4 p5
  have p59 : P 59 := closed 78 1 27 59 (by decide +kernel) p1 p27
  have p61 : P 61 := closed 184 4 15 61 (by decide +kernel) p4 p15
  have p63 : P 63 := closed 377 9 15 63 (by decide +kernel) p9 p15
  have p65 : P 65 := closed 386 9 27 65 (by decide +kernel) p9 p27
  have p67 : P 67 := closed 616 15 27 67 (by decide +kernel) p15 p27
  have p69 : P 69 := closed 201 4 59 69 (by decide +kernel) p4 p59
  have p71 : P 71 := closed 204 4 65 71 (by decide +kernel) p4 p65
  intro x hx
  simp only [sec2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generate2
end W247.Cube
