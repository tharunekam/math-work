import Scatter
import SplitPins
namespace Green14Packed.Sweep.Iteration

def testScatter (tree : Shape) (pins : List (Fin 218 × Bool)) (fuel : Nat) : Bool :=
  stage tree.width fun w =>
  let seed := pinWidth w pins ⟨0,0,Green14Packed.lowMask (1*w)⟩
  let s := tree.scatter seed
  stage s.red fun r => stage s.blue fun b => stage s.alive fun live =>
  stage (Green14Packed.lowMask (218*w)) fun mask =>
  killed w (fun _ => mask) fuel ⟨r,b,live⟩

theorem scatter_solves (tree : Shape) (pins : List (Fin 218 × Bool)) (fuel : Nat)
    (test : testScatter tree pins fuel = true) : SolvedPins pins := by
  intro c nr nb assignments
  simp only [testScatter,stage_eq] at test
  have good := pinWidth_sound tree.width pins _ assignments (uniform_seed tree.width c)
  have real := tree.scatter_realizes _ good
  exact killed_sound (tree.rank_lt c) nr nb _ _ _ test real
#print axioms scatter_solves
end Green14Packed.Sweep.Iteration
