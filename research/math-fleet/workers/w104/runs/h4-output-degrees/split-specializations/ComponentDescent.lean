import Init

namespace A401119.ComponentDescent

def iterate (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterate f n x)

theorem iterate_add (f : α → α) (a b : Nat) (x : α) :
    iterate f (a + b) x = iterate f b (iterate f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

theorem repeat_period (f : α → α) (L : Nat) (x : α) (hf : iterate f L x = x)
    (k : Nat) : iterate f (k * L) x = x := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.succ_mul, iterate_add, ih]
    exact hf

theorem same_action (f : α → α) (L k t : Nat) (x : α) (hf : iterate f L x = x) :
    iterate f (k * L + t) x = iterate f t x := by
  rw [iterate_add, repeat_period f L x hf k]

theorem preserves_incidence (fp : P → P) (fc : C → C) (On : P → C → Prop)
    (h : ∀ x c, On x c → On (fp x) (fc c)) (x : P) (c : C) (hx : On x c)
    (n : Nat) : On (iterate fp n x) (iterate fc n c) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ _ ih

/-- A good witness in degree kL+t descends to a degree-t-stable component when the
    components and their intersection points have common Frobenius period L and
    there is no good degree-t point.  Goodness is only required of the witness. -/
theorem fixed_component_of_good_witness
    (fp : P → P) (fc : C → C) (On : P → C → Prop) (good : P → Prop) (L k t : Nat)
    (components : ∀ c, iterate fc L c = c)
    (incidence : ∀ x c, On x c → On (fp x) (fc c))
    (intersections : ∀ x c₁ c₂, On x c₁ → On x c₂ → c₁ ≠ c₂ → iterate fp L x = x)
    (no_small_point : ∀ x, good x → iterate fp t x ≠ x)
    (witness : ∃ x c, good x ∧ On x c ∧ iterate fp (k * L + t) x = x) :
    ∃ c, iterate fc t c = c ∧ ∃ x, good x ∧ On x c := by
  classical
  obtain ⟨x, c, hx, hc, fixed⟩ := witness
  have on_conjugate := preserves_incidence fp fc On incidence x c hc (k * L + t)
  rw [fixed] at on_conjugate
  have unique_here : iterate fc (k * L + t) c = c := by
    by_cases heq : iterate fc (k * L + t) c = c
    · exact heq
    · have per := intersections x c (iterate fc (k * L + t) c) hc on_conjugate (Ne.symm heq)
      have hact := same_action fp L k t x per
      exact False.elim (no_small_point x hx (hact.symm.trans fixed))
  exact ⟨c, (same_action fc L k t c (components c)).symm.trans unique_here,
    x, hx, hc⟩

#print axioms fixed_component_of_good_witness

end A401119.ComponentDescent
