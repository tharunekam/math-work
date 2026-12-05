import BranchCover

namespace Green14Packed.Sweep.Iteration

/-- Each leaf assigns one packed lane to a complete path of compatible branch decisions. -/
inductive CubeCover where
  | leaf (lane : Nat)
  | split (point : Fin 218) (red blue : CubeCover)

def leafFits (w lane packedRed packedBlue : Nat) (known : State) : Bool :=
  decide (lane < w) && (List.range 218).all fun p =>
    (!packedRed.testBit (p*w+lane) || known.red.testBit p) &&
    (!packedBlue.testBit (p*w+lane) || known.blue.testBit p)

def covers (w packedRed packedBlue : Nat) : CubeCover → State → Bool
  | .leaf l, known => leafFits w l packedRed packedBlue known
  | .split p t f, known =>
    covers w packedRed packedBlue t (paint 1 known p true) &&
    covers w packedRed packedBlue f (paint 1 known p false)

def packedStart (w packedRed packedBlue : Nat) : State :=
  ⟨packedRed &&& lowMask (218*w), packedBlue &&& lowMask (218*w), lowMask (1*w)⟩

theorem leaf_sound {w l r b : Nat} {known : State} {c : Nat → Bool}
    (fit : leafFits w l r b known = true) (real : Realizes 1 0 c known) :
    l < w ∧ Realizes w l c (packedStart w r b) := by
  simp only [leafFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fit
  obtain ⟨hl, fits⟩ := fit
  have good : LaneCompatible w l c r b := by
    intro p bound
    have hh := fits p bound
    constructor
    · intro h
      have hp : known.red.testBit p = true := by simpa [h] using hh.1
      exact (real.1 p (by simpa using hp)).2
    · intro h
      have hp : known.blue.testBit p = true := by simpa [h] using hh.2
      exact (real.2.1 p (by simpa using hp)).2
  obtain ⟨hr, hb⟩ := clip_planes hl good
  exact ⟨hl, hr, hb, by simpa [packedStart] using lowMask_lane hl 0 1⟩

theorem cover_sound {w r b : Nat} {c : Nat → Bool} (tree : CubeCover) (known : State)
    (ok : covers w r b tree known = true) (real : Realizes 1 0 c known) :
    ∃ l, l < w ∧ Realizes w l c (packedStart w r b) := by
  induction tree generalizing known with
  | leaf l => exact ⟨l, leaf_sound ok real⟩
  | split p red blue ihr ihb =>
    rw [covers, Bool.and_eq_true] at ok
    obtain ⟨tr,fa⟩ := ok
    have next := paint_realizes (w := 1) (l := 0) (by decide) real p
    cases he : c p.val with
    | true =>
      rw [he] at next
      exact ihr _ tr next
    | false =>
      rw [he] at next
      exact ihb _ fa next

theorem covered_rejection {w r b : Nat} {c : Nat → Bool} (noRed : NoRedTriples c)
    (noBlue : NoBlueRuns c) (tree : CubeCover) (known : State) (broadcast : Nat → Nat)
    (fuel : Nat) (ok : covers w r b tree known = true)
    (dead : (run w broadcast fuel (packedStart w r b)).alive = 0) :
    ¬ Realizes 1 0 c known := by
  intro real
  obtain ⟨l, hl, live⟩ := cover_sound tree known ok real
  exact reject_zero hl noRed noBlue broadcast fuel _ dead live

#print axioms covered_rejection

end Green14Packed.Sweep.Iteration
