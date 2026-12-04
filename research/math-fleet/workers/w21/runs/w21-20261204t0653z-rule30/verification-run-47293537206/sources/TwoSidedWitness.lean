import W21Rule30.WitnessTransport

/-!
# Two-sided first-radius witnesses

This is a formalization attempt for the two-boundary identity in the released
W09 SPATIAL-WITNESSES-v1 note. It is not a construction of unbounded witnesses.
The right gate records the unique fastest path from the east endpoint to the
center. A black cell on that path blocks its influence.
-/

namespace MathFleetW21Rule30

theorem evolve_step (n : ℕ) (a : ℤ → Bool) :
    evolve n (Rule30.step a) = evolve (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Rule30.step ih

def InteriorAgrees (a b : ℤ → Bool) (d : ℕ) : Prop :=
  ∀ i : ℤ, -(d : ℤ) < i → i < (d : ℤ) → a i = b i

/-- The product of white-cell gates along the fastest east-to-center path. -/
def rightGate : ℕ → (ℤ → Bool) → Bool
  | 0, _ => true
  | n + 1, a => (!a (n : ℤ)) && rightGate n (Rule30.step a)

theorem xor_common_right (a b c : Bool) :
    xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_rule_center (a b c r s : Bool) :
    xor (xor a (c || r)) (xor b (c || s)) =
      xor (xor a b) ((!c) && xor r s) := by
  cases a <;> cases b <;> cases c <;> cases r <;> cases s <;> rfl

theorem and_rotate (a b c : Bool) :
    (a && (b && c)) = ((b && a) && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem step_diff_of_center_eq {a b : ℤ → Bool} {i : ℤ}
    (hc : a i = b i) :
    xor (Rule30.step a i) (Rule30.step b i) =
      xor (xor (a (i - 1)) (b (i - 1)))
        ((!a i) && xor (a (i + 1)) (b (i + 1))) := by
  unfold Rule30.step
  rw [← hc]
  exact xor_rule_center _ _ _ _ _

/--
With an equal interior, only the two extreme input bits can cause a difference
at the first possible time. The western contribution is unconditionally
permutive; the eastern one is multiplied by the white-cell gate.
-/
theorem two_boundary_identity {a b : ℤ → Bool} (d : ℕ)
    (hd : 0 < d) (h : InteriorAgrees a b d) :
    xor (evolve d a 0) (evolve d b 0) =
      xor (xor (a (-(d : ℤ))) (b (-(d : ℤ))))
        (rightGate d a && xor (a (d : ℤ)) (b (d : ℤ))) := by
  induction d generalizing a b with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          have hc := h 0 (by omega) (by omega)
          simpa [evolve, rightGate] using step_diff_of_center_eq hc
      | succ n =>
          have hinter : InteriorAgrees (Rule30.step a) (Rule30.step b) (n + 1) := by
            intro i hil hir
            have hl := h (i - 1) (by omega) (by omega)
            have hc := h i (by omega) (by omega)
            have hr := h (i + 1) (by omega) (by omega)
            unfold Rule30.step
            rw [hl, hc, hr]
          have hleft :
              xor (Rule30.step a (-((n + 1 : ℕ) : ℤ)))
                  (Rule30.step b (-((n + 1 : ℕ) : ℤ))) =
                xor (a (-((n + 2 : ℕ) : ℤ))) (b (-((n + 2 : ℕ) : ℤ))) := by
            have hc := h (-((n + 1 : ℕ) : ℤ)) (by omega) (by omega)
            have hr := h (-((n + 1 : ℕ) : ℤ) + 1) (by omega) (by omega)
            have hp : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by omega
            unfold Rule30.step
            rw [hc, hr, hp]
            exact xor_common_right _ _ _
          have hright :
              xor (Rule30.step a ((n + 1 : ℕ) : ℤ))
                  (Rule30.step b ((n + 1 : ℕ) : ℤ)) =
                ((!a ((n + 1 : ℕ) : ℤ)) &&
                  xor (a ((n + 2 : ℕ) : ℤ)) (b ((n + 2 : ℕ) : ℤ))) := by
            have hc := h ((n + 1 : ℕ) : ℤ) (by omega) (by omega)
            have hl := h (((n + 1 : ℕ) : ℤ) - 1) (by omega) (by omega)
            have hp : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by omega
            have hs := step_diff_of_center_eq hc
            rw [hl, hp] at hs
            simpa using hs
          have hi := ih (a := Rule30.step a) (b := Rule30.step b) (by omega) hinter
          rw [evolve_step, evolve_step, hleft, hright, and_rotate] at hi
          exact hi

/-- A black first gate screens even an arbitrary mismatch at the east endpoint. -/
theorem rightGate_eq_false_of_first_black {d : ℕ} {a : ℤ → Bool}
    (h : a (d : ℤ) = true) : rightGate (d + 1) a = false := by
  simp [rightGate, h]

theorem xor_true_iff_ne (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem two_boundary_ne_of_gate_false {a b : ℤ → Bool} {d : ℕ}
    (hd : 0 < d) (h : InteriorAgrees a b d)
    (hg : rightGate d a = false)
    (hne : a (-(d : ℤ)) ≠ b (-(d : ℤ))) :
    evolve d a 0 ≠ evolve d b 0 := by
  have hx := (xor_true_iff_ne _ _).mpr hne
  apply (xor_true_iff_ne _ _).mp
  simpa [hg, hx] using two_boundary_identity d hd h

theorem interior_trace_agrees {a b : ℤ → Bool} {d j : ℕ}
    (h : InteriorAgrees a b d) (hj : j < d) :
    evolve j a 0 = evolve j b 0 := by
  have hag : Agrees a b (-(d : ℤ) + 1) ((d : ℤ) - 1) := by
    intro i hil hir
    exact h i (by omega) (by omega)
  exact evolve_agrees hag j 0 (by omega) (by omega)

/-- Both rows are genuine nonnegative ages; the east endpoint may differ. -/
def ScreenedSpatialWitness (d s t : ℕ) : Prop :=
  0 < d ∧ InteriorAgrees (Rule30.state s) (Rule30.state t) d ∧
  rightGate d (Rule30.state s) = false ∧
  Rule30.state s (-(d : ℤ)) ≠ Rule30.state t (-(d : ℤ))

theorem nonperiodic_of_unbounded_screened_witnesses
    (h : ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∃ s t : ℕ, ScreenedSpatialWitness d s t) :
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      Rule30.centerColumn (u + p) = Rule30.centerColumn u := by
  rintro ⟨p, hp, N, hper⟩
  obtain ⟨d, hd, s, t, hw⟩ := h (N + p)
  have hj : d - p < d := by omega
  have heq : Rule30.centerColumn (s + (d - p)) =
      Rule30.centerColumn (t + (d - p)) := by
    simpa only [evolve_state, Rule30.centerColumn] using interior_trace_agrees hw.2.1 hj
  have hdiff : Rule30.centerColumn (s + d) ≠ Rule30.centerColumn (t + d) := by
    simpa only [evolve_state, Rule30.centerColumn] using
      two_boundary_ne_of_gate_false hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hs := hper (s + (d - p)) (by omega)
  have ht := hper (t + (d - p)) (by omega)
  have hsd : s + (d - p) + p = s + d := by omega
  have htd : t + (d - p) + p = t + d := by omega
  rw [hsd] at hs
  rw [htd] at ht
  exact hdiff (hs.trans (heq.trans ht.symm))

end MathFleetW21Rule30
