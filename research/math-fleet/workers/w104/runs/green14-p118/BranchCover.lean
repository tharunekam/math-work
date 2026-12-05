import LaneIteration

namespace Green14Packed.Sweep.Iteration

def row (w : Nat) (p : Fin 218) : Nat :=
  lowMask (1*w) <<< (p.val*w)

theorem row_sound {w l : Nat} {c : Nat → Bool} {v : Bool} (hl : l < w)
    (p : Fin 218) (hp : c p.val = v) : PlaneSound w l c (row w p) v := by
  intro q hit
  rw [row, shiftLeft_lane hl, lowMask_lane hl, Bool.and_eq_true] at hit
  have hd : p.val ≤ q := of_decide_eq_true hit.1
  have hs : q - p.val < 1 := of_decide_eq_true hit.2
  have eq : q = p.val := by omega
  exact eq ▸ ⟨p.isLt, hp⟩

def paint (w : Nat) (s : State) (p : Fin 218) : Bool → State
  | true => {s with red := s.red ||| row w p}
  | false => {s with blue := s.blue ||| row w p}

theorem paint_realizes {w l : Nat} {c : Nat → Bool} (hl : l < w)
    {s : State} (good : Realizes w l c s) (p : Fin 218) :
    Realizes w l c (paint w s p (c p.val)) := by
  obtain ⟨red, blue, live⟩ := good
  cases hp : c p.val with
  | true => exact ⟨plane_or red (row_sound hl p hp), blue, live⟩
  | false => exact ⟨red, plane_or blue (row_sound hl p hp), live⟩

inductive Tree where
  | stop (fuel : Nat)
  | split (fuel : Nat) (point : Fin 218) (red blue : Tree)

def rejects (w : Nat) (broadcast : Nat → Nat) : Tree → State → Bool
  | .stop fuel, s => (run w broadcast fuel s).alive == 0
  | .split fuel point red blue, s =>
    let next := run w broadcast fuel s
    if next.alive = 0 then true else
      rejects w broadcast red (paint w next point true) &&
      rejects w broadcast blue (paint w next point false)

theorem rejects_sound {w l : Nat} {c : Nat → Bool} (hl : l < w)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) (broadcast : Nat → Nat)
    (tree : Tree) (s : State) (rejected : rejects w broadcast tree s = true) :
    ¬ Realizes w l c s := by
  intro compatible
  induction tree generalizing s with
  | stop fuel =>
    exact reject_zero hl noRed noBlue broadcast fuel s (beq_iff_eq.mp rejected) compatible
  | split fuel point red blue ihRed ihBlue =>
    let next := run w broadcast fuel s
    have sound : Realizes w l c next := run_realizes hl noRed noBlue broadcast fuel s compatible
    by_cases dead : next.alive = 0
    · have live := sound.2.2
      simp [dead] at live
    · change (if next.alive = 0 then true else _ && _) = true at rejected
      rw [if_neg dead, Bool.and_eq_true] at rejected
      have color := paint_realizes hl sound point
      cases hp : c point.val with
      | true =>
        rw [hp] at color
        exact ihRed _ rejected.1 color
      | false =>
        rw [hp] at color
        exact ihBlue _ rejected.2 color

#print axioms rejects_sound

end Green14Packed.Sweep.Iteration
