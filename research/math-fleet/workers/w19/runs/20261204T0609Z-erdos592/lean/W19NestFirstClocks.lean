import W19EventModel

/-!
The exact S(0) chronology for arbitrary, independently sized pair profiles.
Every event is an actual common-owner move. The final AB phase is played
only after the AC and BC clocks are both terminal, so the C finish handoff
is retained rather than erased by a shuffle of cuts.
-/

namespace W19NestFirstClocks

open W19ClockTraps W19EventModel

def ev (o : Owner) (x y : Bool) (gap : ℕ) : Event := ⟨⟨o, x, y⟩, gap⟩

def ends (p q r : ℕ) : Clocks := ⟨2*p+3, 2*q+3, 2*r+3⟩

def Segment (e s : Clocks) (word : List Event) (t : Clocks) : Prop :=
  ClockLegal e s word ∧ runClocks s word = t

theorem Segment.nil (e s : Clocks) : Segment e s [] s := ⟨trivial, rfl⟩

theorem Segment.cons {e s t u : Clocks} {word : List Event} {event : Event}
    (hlegal : Legal e s event.move) (hnext : advance s event.move = t)
    (hrest : Segment e t word u) : Segment e s (event :: word) u := by
  subst t
  exact ⟨⟨hlegal, hrest.1⟩, hrest.2⟩

theorem Segment.append {e s t u : Clocks} {w v : List Event}
    (h : Segment e s w t) (h' : Segment e t v u) : Segment e s (w ++ v) u := by
  refine ⟨(clockLegal_append _ _ _ _).mpr ⟨h.1, h.2.symm ▸ h'.1⟩, ?_⟩
  rw [runClocks_append, h.2, h'.2]

def bcBlock : List (ℕ × ℕ) → List Event
  | [] => []
  | (b,c) :: rest => ev .b false true b :: ev .c false true c :: bcBlock rest

def acBlock : List (ℕ × ℕ) → List Event
  | [] => []
  | (a,c) :: rest => ev .a false true a :: ev .c true false c :: acBlock rest

def abBlock : List (ℕ × ℕ) → List Event
  | [] => []
  | (b,a) :: rest => ev .b true false b :: ev .a true false a :: abBlock rest

attribute [local simp] ends ev Legal Ready Cuttable activeAB activeAC activeBC
  cDone advance bit zeroClocks

local macro "clock_step" : tactic => `(tactic| simp (disch := omega) <;> omega)

theorem bcBlock_segment (p q r : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ)
    (hk : k + xs.length ≤ r) :
    Segment (ends p q r) ⟨1,1,2*k⟩ (bcBlock xs) ⟨1,1,2*(k+xs.length)⟩ := by
  induction xs generalizing k with
  | nil => simpa only [bcBlock, List.length_nil, Nat.add_zero] using
      Segment.nil (ends p q r) ⟨1,1,2*k⟩
  | cons v xs ih =>
    rcases v with ⟨b,c⟩
    simp only [List.length_cons] at hk ⊢
    refine Segment.cons (t := ⟨1,1,2*k+1⟩) ?_ ?_
      (Segment.cons (t := ⟨1,1,2*(k+1)⟩) ?_ ?_ ?_)
    · clock_step
    · rfl
    · clock_step
    · rfl
    · rw [show k + (xs.length + 1) = (k + 1) + xs.length by omega]
      exact ih _ (by omega)

theorem acBlock_segment (p q r : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ)
    (hk : k + xs.length ≤ q) :
    Segment (ends p q r) ⟨2,2+2*k,2*r+3⟩ (acBlock xs)
      ⟨2,2+2*(k+xs.length),2*r+3⟩ := by
  induction xs generalizing k with
  | nil => simpa only [acBlock, List.length_nil, Nat.add_zero] using
      Segment.nil (ends p q r) ⟨2,2+2*k,2*r+3⟩
  | cons v xs ih =>
    rcases v with ⟨a,c⟩
    simp only [List.length_cons] at hk ⊢
    refine Segment.cons (t := ⟨2,2+2*k+1,2*r+3⟩) ?_ ?_
      (Segment.cons (t := ⟨2,2+2*(k+1),2*r+3⟩) ?_ ?_ ?_)
    · clock_step
    · rfl
    · simp (disch := omega)
      all_goals split_ifs <;> simp_all <;> omega
    · rfl
    · rw [show k + (xs.length + 1) = (k + 1) + xs.length by omega]
      exact ih _ (by omega)

theorem abBlock_segment (p q r : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ)
    (hk : k + xs.length ≤ p) :
    Segment (ends p q r) ⟨3+2*k,2*q+3,2*r+3⟩ (abBlock xs)
      ⟨3+2*(k+xs.length),2*q+3,2*r+3⟩ := by
  induction xs generalizing k with
  | nil => simpa only [abBlock, List.length_nil, Nat.add_zero] using
      Segment.nil (ends p q r) ⟨3+2*k,2*q+3,2*r+3⟩
  | cons v xs ih =>
    rcases v with ⟨b,a⟩
    simp only [List.length_cons] at hk ⊢
    refine Segment.cons (t := ⟨3+2*k+1,2*q+3,2*r+3⟩) ?_ ?_
      (Segment.cons (t := ⟨3+2*(k+1),2*q+3,2*r+3⟩) ?_ ?_ ?_)
    · clock_step
    · rfl
    · simp (disch := omega)
      all_goals split_ifs <;> simp_all <;> omega
    · rfl
    · rw [show k + (xs.length + 1) = (k + 1) + xs.length by omega]
      exact ih _ (by omega)

def bcHandoff (b c d : ℕ) : List Event :=
  [ev .b false true b, ev .c true true c, ev .b true true d]

theorem bcHandoff_segment (p q r b c d : ℕ) :
    Segment (ends p q r) ⟨1,1,2*r⟩ (bcHandoff b c d) ⟨2,2,2*r+3⟩ := by
  refine Segment.cons (t := ⟨1,1,2*r+1⟩) ?_ rfl
    (Segment.cons (t := ⟨1,2,2*r+2⟩) ?_ rfl
      (Segment.cons (t := ⟨2,2,2*r+3⟩) ?_ rfl (Segment.nil _ _))) <;> clock_step

def word (bc ac ab : List (ℕ × ℕ)) (b c d finalA : ℕ) : List Event :=
  ev .a true true 0 :: (bcBlock bc ++ bcHandoff b c d ++ acBlock ac ++
    [ev .a true true finalA] ++ abBlock ab)

/-- The arbitrary-length first-host word obeys the terminal permissions for
three independent pair lengths. Physical gaps are arbitrary at this stage. -/
theorem word_complete (bc ac ab : List (ℕ × ℕ)) (b c d finalA : ℕ) :
    CompleteClocks (ends ab.length ac.length bc.length) (word bc ac ab b c d finalA) := by
  let p := ab.length
  let q := ac.length
  let r := bc.length
  have hbc : Segment (ends p q r) ⟨1,1,0⟩ (bcBlock bc) ⟨1,1,2*r⟩ := by
    simpa only [Nat.mul_zero, Nat.zero_add, r] using bcBlock_segment p q r bc 0 (by omega)
  have hac : Segment (ends p q r) ⟨2,2,2*r+3⟩ (acBlock ac) ⟨2,2+2*q,2*r+3⟩ := by
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, q] using
      acBlock_segment p q r ac 0 (by omega)
  have hab : Segment (ends p q r) ⟨3,2*q+3,2*r+3⟩ (abBlock ab) (ends p q r) := by
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_comm 3, p, ends] using
      abBlock_segment p q r ab 0 (by omega)
  have hfinal : Segment (ends p q r) ⟨2,2+2*q,2*r+3⟩ [ev .a true true finalA]
      ⟨3,2*q+3,2*r+3⟩ := by
    refine Segment.cons ?_ ?_ (Segment.nil _ _)
    · clock_step
    · clock_step
  have htail := (((hbc.append (bcHandoff_segment p q r b c d)).append hac).append hfinal).append hab
  exact Segment.cons (by clock_step) rfl htail

end W19NestFirstClocks
