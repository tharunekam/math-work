import BranchCover

namespace Green14Packed.Sweep.Iteration

def pinState : List (Fin 218 × Bool) → State → State
  | [], s => s
  | (p, color) :: more, s => pinState more (paint 1 s p color)

def agrees (c : Nat → Bool) (pins : List (Fin 218 × Bool)) : Prop :=
  ∀ pc ∈ pins, c pc.1.val = pc.2

theorem pinState_realizes {c : Nat → Bool} (pins : List (Fin 218 × Bool)) (s : State)
    (matchPins : agrees c pins) (real : Realizes 1 0 c s) :
    Realizes 1 0 c (pinState pins s) := by
  induction pins generalizing s with
  | nil => exact real
  | cons pc more ih =>
    rcases pc with ⟨p,v⟩
    have hit : c p.val = v := matchPins (p,v) (by simp)
    have next := paint_realizes (w := 1) (l := 0) (by decide) real p
    rw [hit] at next
    exact ih _ (fun q hq => matchPins q (List.mem_cons_of_mem _ hq)) next

theorem seeded {c : Nat → Bool} (pins : List (Fin 218 × Bool)) (h : agrees c pins) :
    Realizes 1 0 c (pinState pins ⟨0,0,1⟩) :=
  pinState_realizes pins _ h ⟨plane_zero 1 0 c true, plane_zero 1 0 c false, by decide⟩

end Green14Packed.Sweep.Iteration
