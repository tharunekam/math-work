import Mathlib

namespace W163.HeavyDirection

theorem orbit_iff {α : Type*} (τ : α → α) (hτ : Function.Involutive τ)
    (x z : α) :
    (τ z = x ∨ τ z = τ x) ↔ (z = x ∨ z = τ x) := by
  constructor
  · rintro (h | h)
    · right
      have hh := congrArg τ h
      simpa only [hτ z] using hh
    · left
      have hh := congrArg τ h
      simpa only [hτ z, hτ x] using hh
  · rintro (h | h)
    · right
      exact congrArg τ h
    · left
      rw [h, hτ x]

theorem separating_involution {α : Type*} (τ : α → α)
    (hτ : Function.Involutive τ) (x y : α) (hxy : x ≠ y) (hty : τ x ≠ y) :
    ∃ f : α → Bool, (∀ z, f (τ z) = f z) ∧ f x = true ∧ f y = false := by
  classical
  let f : α → Bool := fun z => decide (z = x ∨ z = τ x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    have h := orbit_iff τ hτ x z
    by_cases hz : z = x ∨ z = τ x
    · have htz := h.mpr hz
      simp [f, hz, htz]
    · have htz : ¬ (τ z = x ∨ τ z = τ x) := fun hz' => hz (h.mp hz')
      simp [f, hz, htz]
  · simp [f]
  · have hyx : y ≠ x := Ne.symm hxy
    have hyt : y ≠ τ x := Ne.symm hty
    simp [f, hyx, hyt]

def chainEval {α : Type*} (f : α → Bool) : List (α × α) → Bool
  | [] => false
  | e :: es => Bool.xor (Bool.xor (f e.1) (f e.2)) (chainEval f es)

theorem chainEval_zero {α : Type*} (f : α → Bool) (es : List (α × α))
    (h : ∀ e ∈ es, f e.1 = f e.2) : chainEval f es = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have ht : ∀ a ∈ es, f a.1 = f a.2 := by
      intro a ha
      exact h a (List.mem_cons_of_mem _ ha)
    have hh := ih ht
    simp only [chainEval, he, hh] <;> cases f e.2 <;> rfl

theorem isolated_half (r : ℕ) (hr : 2 ≤ r) : r ≤ 2 * (r - 1) := by omega

theorem small_event_denominator (d : ℕ) (h : d ≤ 6) :
    d * (d + 1) ≤ 56 ∧ (d + 1) * (d + 2) ≤ 56 := by
  interval_cases d <;> decide

theorem combined_mass (H T U : ℕ) (h : U ≤ 4 * H + T) :
    25 * U ≤ 100 * H + 56 * T := by omega

#print axioms orbit_iff
#print axioms separating_involution
#print axioms chainEval_zero
#print axioms isolated_half
#print axioms small_event_denominator
#print axioms combined_mass
end W163.HeavyDirection
