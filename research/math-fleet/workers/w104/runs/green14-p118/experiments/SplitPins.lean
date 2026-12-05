import StripeCover
import StagedSweep

namespace Green14Packed.Sweep.Iteration

def SolvedPins (pins : List (Fin 218 × Bool)) : Prop :=
  ∀ c : Nat → Bool, NoRedTriples c → NoBlueRuns c → agrees c pins → False

theorem agrees_add {c : Nat → Bool} {pins : List (Fin 218 × Bool)} (p : Fin 218) (v : Bool)
    (rest : agrees c pins) (h : c p.val = v) : agrees c ((p,v)::pins) := by
  intro q hq
  rcases List.mem_cons.mp hq with same | more
  · simpa [same] using h
  · exact rest q more

theorem splitPins {pins : List (Fin 218 × Bool)} (p : Fin 218)
    (red : SolvedPins ((p,true)::pins)) (blue : SolvedPins ((p,false)::pins)) : SolvedPins pins := by
  intro c nr nb agree
  cases e : c p.val with
  | false => exact blue c nr nb (agrees_add p false agree e)
  | true => exact red c nr nb (agrees_add p true agree e)

theorem solveStripe (w fuel : Nat) (pins : List (Fin 218 × Bool)) (tree : CubeCover) (r b : Nat)
    (fit : fastCover w r b tree (pinWidth w pins ⟨0,0,Green14Packed.lowMask (1*w)⟩)=true)
    (dead : killed w (fun _ => Green14Packed.lowMask (218*w)) fuel (packedStart w r b)=true) : SolvedPins pins := by
  intro c nr nb assignments
  have real := pinWidth_sound w pins _ assignments (uniform_seed w c)
  obtain ⟨l, hl, live⟩ := fastCover_sound tree _ fit real
  exact killed_sound hl nr nb _ _ _ dead live
#print axioms solveStripe
end Green14Packed.Sweep.Iteration
