prelude
import CubeData
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def rootAB : List Nat := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14]
theorem generateRootAB {P : Nat → Prop} (closed : Closed P) (p0 : P 0) (p1 : P 1) (p3 : P 3) :
    ∀ x ∈ rootAB, P x := by
  have p2 : P 2 := closed 0 0 1 2 (by decide +kernel) p0 p1
  have p4 : P 4 := closed 1 0 3 4 (by decide +kernel) p0 p3
  have p7 : P 7 := closed 66 1 3 7 (by decide +kernel) p1 p3
  have p8 : P 8 := closed 3 0 7 8 (by decide +kernel) p0 p7
  have p9 : P 9 := closed 67 1 4 9 (by decide +kernel) p1 p4
  have p11 : P 11 := closed 103 3 2 11 (by decide +kernel) p3 p2
  have p13 : P 13 := closed 104 2 4 13 (by decide +kernel) p2 p4
  have p10 : P 10 := closed 107 2 7 10 (by decide +kernel) p2 p7
  have p14 : P 14 := closed 181 4 7 14 (by decide +kernel) p4 p7
  have p12 : P 12 := closed 5 0 11 12 (by decide +kernel) p0 p11
  intro x hx
  simp only [rootAB,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms generateRootAB
end W247.Cube
