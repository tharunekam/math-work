import FormalConjectures.Other.Rule30

/-! Boundary-driven comparison for the eastern half of Rule 30.
The boundary is site zero. The input row starts at physical site one. -/

namespace W51.ForcedEast

def east (wall initial : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => fun | 0 => wall 0 | j + 1 => initial j
  | t + 1 => fun
    | 0 => wall (t + 1)
    | j + 1 => xor (east wall initial t j)
        (east wall initial t (j + 1) || east wall initial t (j + 2))

theorem east_zero (w a : ℕ → Bool) (t : ℕ) : east w a t 0 = w t := by
  cases t <;> rfl

theorem east_succ (w a : ℕ → Bool) (t j : ℕ) :
    east w a (t + 1) (j + 1) = xor (east w a t j)
      (east w a t (j + 1) || east w a t (j + 2)) := rfl

private theorem canonical_succ (t j : ℕ) :
    Rule30.state (t + 1) ((j + 1 : ℕ) : ℤ) =
      xor (Rule30.state t (j : ℤ))
        (Rule30.state t ((j + 1 : ℕ) : ℤ) || Rule30.state t ((j + 2 : ℕ) : ℤ)) := by
  have hL : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  have hR : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by omega
  simp only [Rule30.state_succ, Rule30.step, hL, hR]

/-- Restart at any actual time. Supply the true future center bits to recover
every eastern site, including the center itself. -/
theorem canonical_restart (s t i : ℕ) :
    east (fun k => Rule30.centerColumn (s + k))
      (fun j => Rule30.state s ((j + 1 : ℕ) : ℤ)) t i = Rule30.state (s + t) (i : ℤ) := by
  induction t generalizing i with
  | zero => cases i <;> rfl
  | succ t ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [east_succ, ih j, ih (j + 1), ih (j + 2)]
      exact (canonical_succ (s + t) j).symm

/-- At time `s`, a snapshot of sites `0` through `r+k` suffices to determine
sites `0` through `r` after `k` further ticks, given the intervening wall. -/
theorem shrinking_cone (w v a b : ℕ → Bool) (s k : ℕ) :
    ∀ r, (∀ u, s < u → u ≤ s + k → w u = v u) →
      (∀ i, i ≤ r + k → east w a s i = east v b s i) →
      ∀ i, i ≤ r → east w a (s + k) i = east v b (s + k) i := by
  induction k with
  | zero => intro r _ h; exact h
  | succ k ih =>
    intro r hw h i hi
    have hprev := ih (r + 1) (fun u hu hu' => hw u hu (by omega))
      (fun j hj => h j (by omega))
    cases i with
    | zero => simpa only [east_zero] using hw (s + (k + 1)) (by omega) (by omega)
    | succ j =>
      rw [Nat.add_succ, east_succ, east_succ, hprev j (by omega),
        hprev (j + 1) (by omega), hprev (j + 2) (by omega)]

def FirstAt (f g : ℕ → Bool) (i : ℕ) : Prop :=
  (∀ j, j < i → f j = g j) ∧ f i ≠ g i

private theorem open_gate (l c r r' : Bool) :
    xor l (c || r) ≠ xor l (c || r') ↔ c = false ∧ r ≠ r' := by
  cases l <;> cases c <;> cases r <;> cases r' <;> decide

/-- When two eastern rows agree through `j+1` and the new walls agree,
the first discrepancy occurs next at `j+1` exactly when the old first
discrepancy was at `j+2` and the common cell `j+1` was white. -/
theorem first_inward_iff (w v a b : ℕ → Bool) (t j : ℕ)
    (hw : w (t + 1) = v (t + 1))
    (h : ∀ i, i ≤ j + 1 → east w a t i = east v b t i) :
    FirstAt (east w a (t + 1)) (east v b (t + 1)) (j + 1) ↔
      FirstAt (east w a t) (east v b t) (j + 2) ∧ east w a t (j + 1) = false := by
  have hwall : ∀ u, t < u → u ≤ t + 1 → w u = v u := by
    intro u hu hu'
    have he : u = t + 1 := by omega
    simpa only [he] using hw
  have hprev := shrinking_cone w v a b t 1 j hwall h
  have hdiff : east w a (t + 1) (j + 1) ≠ east v b (t + 1) (j + 1) ↔
      east w a t (j + 1) = false ∧ east w a t (j + 2) ≠ east v b t (j + 2) := by
    simp only [east_succ, ← h j (by omega), ← h (j + 1) (by omega)]
    exact open_gate _ _ _ _
  constructor
  · intro hnew
    obtain ⟨hwhite, hne⟩ := hdiff.mp hnew.2
    exact ⟨⟨fun i hi => h i (by omega), hne⟩, hwhite⟩
  · rintro ⟨hold, hwhite⟩
    exact ⟨fun i hi => hprev i (by omega), hdiff.mpr ⟨hwhite, hold.2⟩⟩

end W51.ForcedEast
