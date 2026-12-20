import Mathlib

/-! Algebraic and affine combinatorial lemmas for the directional leave
obstruction. These do not yet formalize the quadratic form argument. -/

namespace Erdos552.DirectionalLeave

variable {F : Type*} [AddCommGroup F]

/-- Concurrency of the three missed labels forces common additive linear part. -/
theorem concurrent_affine (f g h : F → F)
    (hc : ∀ x y, h (x + y) = f x + g y) :
    ∃ M : F → F, (∀ x y, M (x + y) = M x + M y) ∧
      (∀ x, f x = M x + f 0) ∧
      (∀ y, g y = M y + g 0) ∧
      (∀ z, h z = M z + f 0 + g 0) := by
  have hf : ∀ x, h x = f x + g 0 := by
    intro x
    simpa only [add_zero] using hc x 0
  have hg : ∀ y, h y = f 0 + g y := by
    intro y
    simpa only [zero_add] using hc 0 y
  have hg' : ∀ y, g y = f y - f 0 + g 0 := by
    intro y
    calc
      g y = h y - f 0 := by rw [hg y]; abel
      _ = f y - f 0 + g 0 := by rw [hf y]; abel
  have addf : ∀ x y, f (x + y) = f x + f y - f 0 := by
    intro x y
    calc
      f (x + y) = h (x + y) - g 0 := by rw [hf (x + y)]; abel
      _ = f x + g y - g 0 := by rw [hc x y]
      _ = f x + f y - f 0 := by rw [hg' y]; abel
  refine ⟨fun x => f x - f 0, ?_, ?_, hg', ?_⟩
  · intro x y
    change f (x + y) - f 0 = (f x - f 0) + (f y - f 0)
    rw [addf x y]
    abel
  · intro x
    change f x = (f x - f 0) + f 0
    abel
  · intro z
    change h z = (f z - f 0) + f 0 + g 0
    rw [hf z]
    abel

/-- With the third class fixed pointwise, the swapped labels are translations. -/
theorem swapped_labels (f g : F → F)
    (hc : ∀ x y, f y + g x = x + y) :
    ∃ a : F, ∀ x y, (f y, g x) = (y + a, x - a) := by
  have hg0 : g 0 = -f 0 := by
    calc
      g 0 = (f 0 + g 0) - f 0 := by abel
      _ = -f 0 := by rw [hc 0 0]; abel
  refine ⟨f 0, ?_⟩
  intro x y
  have hf' : f y = y + f 0 := by
    calc
      f y = (f y + g 0) - g 0 := by abel
      _ = y + f 0 := by rw [hc 0 y, hg0]; abel
  have hg' : g x = x - f 0 := by
    calc
      g x = (f 0 + g x) - f 0 := by abel
      _ = x - f 0 := by rw [hc x 0]; abel
  exact Prod.ext hf' hg'

/-- The trace identity for three fixed classes cannot hold when the number
of fixed labels is either one or divisible by the odd characteristic. -/
theorem trace_all_fixed_impossible (p q f : ℕ)
    (hp : 2 < p) (hq : 1 < q) (hdq : p ∣ q)
    (hf : f = 1 ∨ p ∣ f) (ht : 3 * f = q + 2) : False := by
  rcases hf with rfl | ⟨t, rfl⟩
  · omega
  obtain ⟨s, rfl⟩ := hdq
  have h1 : p ∣ 3 * (p * t) := ⟨3 * t, by ring⟩
  have h2 : p ∣ p * s := ⟨s, rfl⟩
  have h3 : p ∣ p * s + 2 := ht ▸ h1
  have hm := Nat.mod_eq_zero_of_dvd h3
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, zero_add] at hm
  simp only [Nat.mod_eq_of_lt hp] at hm
  omega

/-- The three permitted directions are first, second and sum labels. -/
def sameDirection (u v : F × F) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨ u.1 + u.2 = v.1 + v.2

/-- A point meeting three distinct points of a first-coordinate line in
one of the three directions must itself belong to that line. -/
theorem three_points_force_first (x a b c : F) (w : F × F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : sameDirection (x, a) w) (hb : sameDirection (x, b) w)
    (hc : sameDirection (x, c) w) : w.1 = x := by
  by_contra hw
  have hx : x ≠ w.1 := Ne.symm hw
  change x = w.1 ∨ a = w.2 ∨ x + a = w.1 + w.2 at ha
  change x = w.1 ∨ b = w.2 ∨ x + b = w.1 + w.2 at hb
  change x = w.1 ∨ c = w.2 ∨ x + c = w.1 + w.2 at hc
  rcases ha.resolve_left hx with ha | ha <;>
    rcases hb.resolve_left hx with hb | hb <;>
    rcases hc.resolve_left hx with hc | hc
  all_goals
    first
    | exact hab (ha.trans hb.symm)
    | exact hac (ha.trans hc.symm)
    | exact hbc (hb.trans hc.symm)
    | exact hab (add_left_cancel (ha.trans hb.symm))
    | exact hac (add_left_cancel (ha.trans hc.symm))
    | exact hbc (add_left_cancel (hb.trans hc.symm))

end Erdos552.DirectionalLeave

#print axioms Erdos552.DirectionalLeave.concurrent_affine
#print axioms Erdos552.DirectionalLeave.swapped_labels
#print axioms Erdos552.DirectionalLeave.trace_all_fixed_impossible
#print axioms Erdos552.DirectionalLeave.three_points_force_first
