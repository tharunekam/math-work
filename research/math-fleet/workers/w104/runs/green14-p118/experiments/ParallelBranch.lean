import StagedSweep
namespace Green14Packed.Sweep.Iteration

/-- For every lane, collect the original marks up to 2^k-1 rows higher. -/
def lowerWindow (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => stage (lowerWindow w k x) fun z => z ||| (z >>> ((2^k)*w))

theorem lowerWindow_hit {w l k x p r : Nat} (hr : r < 2^k)
    (hit : x.testBit ((p+r)*w+l) = true) :
    (lowerWindow w k x).testBit (p*w+l) = true := by
  induction k generalizing p r with
  | zero =>
    have : r = 0 := by simpa using hr
    simpa [lowerWindow,this] using hit
  | succ k ih =>
    rw [lowerWindow,stage_eq,Nat.testBit_or,Bool.or_eq_true]
    by_cases small : r < 2^k
    · exact Or.inl (ih small hit)
    · right
      rw [shiftRight_lane]
      have bound : r - 2^k < 2^k := by rw [Nat.pow_succ] at hr; omega
      apply ih bound
      have same : p+2^k+(r-2^k)=p+r := by omega
      simpa only [same] using hit

/-- Keep only the highest marked board point in each independent lane. -/
def highestMark (w x : Nat) : Nat :=
  removeBits (x &&& lowMask (218*w)) (lowerWindow w 8 (x >>> w))

theorem highestMark_hit {w l x p : Nat} (hl : l<w)
    (hit : (highestMark w x).testBit (p*w+l) = true) :
    p < 218 ∧ x.testBit (p*w+l) = true ∧
      (lowerWindow w 8 (x >>> w)).testBit (p*w+l) = false := by
  rw [highestMark,removeBits_bit] at hit
  rcases hit with ⟨here, clear⟩
  simp only [Nat.testBit_and,lowMask_lane hl,Bool.and_eq_true,decide_eq_true_eq] at here
  exact ⟨here.2,here.1,clear⟩

theorem highestMark_unique {w l x p q : Nat} (hl : l<w)
    (h₁ : (highestMark w x).testBit (p*w+l) = true)
    (h₂ : (highestMark w x).testBit (q*w+l) = true) : p=q := by
  have small : ∀ a b, (highestMark w x).testBit (a*w+l) = true →
      (highestMark w x).testBit (b*w+l) = true → ¬ a<b := by
    intro a b ha hb lt
    obtain ⟨_,_,clear⟩ := highestMark_hit hl ha
    obtain ⟨bound,mark,_⟩ := highestMark_hit hl hb
    have dist : b-a-1 < 2^8 := by omega
    have atRow : (x >>> w).testBit ((a+(b-a-1))*w+l) = true := by
      have same : a+(b-a-1)+1=b := by omega
      rw [Nat.testBit_shiftRight]
      have hmul : (a+(b-a-1))*w + w = b*w := by
        rw [← Nat.succ_mul]
        exact congrArg (fun n : Nat => n*w) same
      have indices : w+((a+(b-a-1))*w+l) = b*w+l := by omega
      rw [indices]
      exact mark
    have seen := lowerWindow_hit dist atRow
    rw [clear] at seen
    contradiction
  exact Nat.le_antisymm (Nat.le_of_not_gt (small q p h₂ h₁)) (Nat.le_of_not_gt (small p q h₁ h₂))

def markLanes (s : State) (mask : Nat) : Bool → State
  | true => {s with red := s.red ||| mask}
  | false => {s with blue := s.blue ||| mask}

theorem marked_disjunction {w l : Nat} {c : Nat → Bool} {s : State} (hl : l<w)
    (good : Realizes w l c s) (x : Nat) :
    Realizes w l c (markLanes s (highestMark w x) true) ∨
    Realizes w l c (markLanes s (highestMark w x) false) := by
  classical
  obtain ⟨red,blue,live⟩ := good
  by_cases chosen : ∃ p, (highestMark w x).testBit (p*w+l) = true
  · obtain ⟨p,hp⟩ := chosen
    have facts : PlaneSound w l c (highestMark w x) (c p) := by
      intro q hq
      exact ⟨(highestMark_hit hl hq).1, congrArg c (highestMark_unique hl hq hp)⟩
    cases color : c p with
    | true => exact Or.inl ⟨plane_or red (color ▸ facts),blue,live⟩
    | false => exact Or.inr ⟨red,plane_or blue (color ▸ facts),live⟩
  · have empty : PlaneSound w l c (highestMark w x) true :=
      fun q hq => False.elim (chosen ⟨q,hq⟩)
    exact Or.inl ⟨plane_or red empty,blue,live⟩


def advance {α : Type} (w : Nat) (broadcast : Nat → Nat) :
    Nat → State → (State → α) → α
  | 0, s, k => k s
  | n+1, s, k => stagedRound w broadcast s fun next => advance w broadcast n next k

theorem advance_eq {α : Type} (w : Nat) (broadcast : Nat → Nat)
    (n : Nat) (s : State) (k : State → α) :
    advance w broadcast n s k = k (run w broadcast n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [advance,stagedRound_eq,run,ih]

def parallelReject (w : Nat) (broadcast : Nat → Nat) (chooseMask : State → Nat)
    (sweeps : Nat) : Nat → State → Bool
  | 0, s => killed w broadcast sweeps s
  | n+1, s => advance w broadcast sweeps s fun next =>
    if next.alive = 0 then true else
    stage (highestMark w (chooseMask next)) fun selected =>
    parallelReject w broadcast chooseMask sweeps n (markLanes next selected true) &&
    parallelReject w broadcast chooseMask sweeps n (markLanes next selected false)

theorem parallelReject_sound {w l : Nat} {c : Nat → Bool} (hl : l<w)
    (nr : NoRedTriples c) (nb : NoBlueRuns c) (broadcast : Nat → Nat)
    (chooseMask : State → Nat) (sweeps depth : Nat) (s : State)
    (closed : parallelReject w broadcast chooseMask sweeps depth s = true) :
    ¬ Realizes w l c s := by
  intro good
  induction depth generalizing s with
  | zero => exact killed_sound hl nr nb broadcast sweeps s closed good
  | succ n ih =>
    rw [parallelReject,advance_eq] at closed
    let next := run w broadcast sweeps s
    have survives : Realizes w l c next := run_realizes hl nr nb broadcast sweeps s good
    by_cases none : next.alive = 0
    · have live := survives.2.2
      simp [none] at live
    · rw [if_neg none,stage_eq,Bool.and_eq_true] at closed
      rcases marked_disjunction hl survives (chooseMask next) with red | blue
      · exact ih _ closed.1 red
      · exact ih _ closed.2 blue

#print axioms parallelReject_sound

#print axioms marked_disjunction
end Green14Packed.Sweep.Iteration
