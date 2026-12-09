import Mathlib

namespace Erdos132.TwoCircleRecovery

/-- A point not pinned by two old lengths must be the center of a circle
through three pins, whenever the displayed finite counting inequality holds. -/
theorem three_equal_or_two_outside {ι κ : Type*} [DecidableEq κ]
    (pins : Finset ι) (fresh : Finset κ) (spoke : ι → κ)
    (room : 2 * fresh.card + 2 ≤ pins.card) :
    (∃ c ∈ fresh, 3 ≤ (pins.filter (fun i => spoke i = c)).card) ∨
      2 ≤ (pins.filter (fun i => spoke i ∉ fresh)).card := by
  by_cases large : ∃ c ∈ fresh, 3 ≤ (pins.filter (fun i => spoke i = c)).card
  · exact Or.inl large
  right
  have bound (c : κ) (hc : c ∈ fresh) : (pins.filter (fun i => spoke i = c)).card ≤ 2 := by
    by_contra! h
    exact large ⟨c, hc, h⟩
  have covered : (pins.filter (fun i => spoke i ∈ fresh)).card ≤ fresh.card * 2 := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter pins fresh spoke]
    calc
      _ ≤ ∑ _c ∈ fresh, (2 : ℕ) := Finset.sum_le_sum bound
      _ = _ := by simp
  have split := Finset.card_filter_add_card_filter_not (s := pins) (fun i => spoke i ∈ fresh)
  omega

/-- Squared distance in axial coordinates of the triangular lattice, extended to real sites. -/
def q (x y : ℝ) : ℝ := x^2 + x*y + y^2

/-- A real observer with old squared radii f and g has precisely the signed
area coordinate used in the two-circle enumeration. The identities work
unchanged at tangency. No division or case distinction is needed here. -/
theorem circle_coordinates (u v x y f g : ℝ)
    (radius₀ : q x y = f) (radius₁ : q (x-u) (y-v) = g) :
    ∃ b : ℝ,
      b^2 = 3*(4*q u v*f-(f-g+q u v)^2) ∧
      6*q u v*x = 3*(f-g+q u v)*u - (u+2*v)*b ∧
      6*q u v*y = 3*(f-g+q u v)*v + (2*u+v)*b := by
  subst f
  subst g
  refine ⟨3*(u*y-v*x), ?_, ?_, ?_⟩ <;> unfold q <;> ring

/-- Both solutions of the real square equation are included by the signed
square-root loop. At a negative radicand no real observer can satisfy it. -/
theorem signed_radical {b Δ : ℝ} (hb : b^2 = Δ) :
    0 ≤ Δ ∧ (b = Real.sqrt Δ ∨ b = -Real.sqrt Δ) := by
  have hΔ : 0 ≤ Δ := hb ▸ sq_nonneg b
  refine ⟨hΔ, ?_⟩
  have hprod : (b - Real.sqrt Δ) * (b + Real.sqrt Δ) = 0 := by
    nlinarith only [hb, Real.sq_sqrt hΔ]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linarith

/-- A nonzero displacement has positive axial squared norm. -/
theorem norm_pos {u v : ℝ} (different : u ≠ 0 ∨ v ≠ 0) : 0 < q u v := by
  have id : 4*q u v = (2*u+v)^2 + 3*v^2 := by unfold q; ring
  by_contra! h
  have h₁ : v^2 = 0 := by nlinarith only [id,h,sq_nonneg (2*u+v),sq_nonneg v]
  have hv : v = 0 := by simpa using h₁
  subst v
  simp [q] at h
  rcases different with hu | hv
  · exact (sq_pos_of_ne_zero hu).not_ge h
  · exact hv rfl

#print axioms three_equal_or_two_outside
#print axioms circle_coordinates
#print axioms signed_radical
#print axioms norm_pos

end Erdos132.TwoCircleRecovery
