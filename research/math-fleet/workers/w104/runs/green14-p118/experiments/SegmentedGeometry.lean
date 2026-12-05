import VectorCover

namespace Green14Packed.Sweep.Iteration

/-- An input state has no compatible lane in any progression-free coloring. -/
def RefutedState (w : Nat) (s : State) : Prop :=
  ∀ (l : Nat) (c : Nat → Bool), l < w → NoRedTriples c → NoBlueRuns c → ¬ Realizes w l c s

def sameState (s t : State) : Bool :=
  (s.red == t.red) && (s.blue == t.blue) && (s.alive == t.alive)

theorem sameState_eq {s t : State} (h : sameState s t = true) : s = t := by
  cases s with
  | mk r b a =>
    cases t with
    | mk u v z =>
      simp only [sameState, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl

/-- Check one transition and re-use its separately kernel-checked children. -/
theorem joinGeometry (w : Nat) (broadcast : Nat → Nat) (fuel : Nat) (s t : State) (mark : Nat)
    (transition : advance w broadcast fuel s (fun u => sameState u t) = true)
    (geometry : highestMark w (vectorRows w t) = mark)
    (yes : RefutedState w (markLanes t mark true))
    (no : RefutedState w (markLanes t mark false)) : RefutedState w s := by
  intro l c hl nr nb good
  have after := run_realizes hl nr nb broadcast fuel s good
  rw [advance_eq] at transition
  rw [sameState_eq transition] at after
  have branch := marked_disjunction hl after (vectorRows w t)
  rw [geometry] at branch
  rcases branch with hit | miss
  · exact yes l c hl nr nb hit
  · exact no l c hl nr nb miss

theorem endGeometry (w : Nat) (broadcast : Nat → Nat) (fuel depth : Nat) (s : State)
    (closed : parallelReject w broadcast (vectorRows w) fuel depth s = true) : RefutedState w s := by
  intro l c hl nr nb
  exact vectorRows_sound hl nr nb broadcast fuel depth s closed

theorem solveGeometry (w : Nat) (pins : List (Fin 218 × Bool)) (tree : CubeCover) (r b : Nat)
    (coverage : fastCover w r b tree (pinWidth w pins ⟨0,0,lowMask (1*w)⟩) = true)
    (closed : RefutedState w (packedStart w r b)) : SolvedPins pins := by
  intro c nr nb agrees
  have good := pinWidth_sound w pins _ agrees (uniform_seed w c)
  obtain ⟨l,hl,real⟩ := fastCover_sound tree _ coverage good
  exact closed l c hl nr nb real

#print axioms joinGeometry
#print axioms solveGeometry
end Green14Packed.Sweep.Iteration
