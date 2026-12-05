import VectorRows
import SplitPins
namespace Green14Packed.Sweep.Iteration

def vectorCheck (width sweeps depth red blue : Nat) :=
  stage (lowMask (218*width)) fun mask =>
  parallelReject width (fun _ => mask) (vectorRows width) sweeps depth (packedStart width red blue)

theorem solveVectorCover (width sweeps depth : Nat) (pins : List (Fin 218 × Bool))
    (tree : CubeCover) (r b : Nat)
    (fit : fastCover width r b tree (pinWidth width pins ⟨0,0,lowMask (1*width)⟩) = true)
    (closed : vectorCheck width sweeps depth r b = true) : SolvedPins pins := by
  intro c nr nb assignments
  have good := pinWidth_sound width pins _ assignments (uniform_seed width c)
  obtain ⟨l,hl,real⟩ := fastCover_sound tree _ fit good
  simp only [vectorCheck,stage_eq] at closed
  exact vectorRows_sound hl nr nb _ _ _ _ closed real
#print axioms solveVectorCover
end Green14Packed.Sweep.Iteration
