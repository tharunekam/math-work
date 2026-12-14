import Mathlib

namespace W32StripBisectors

theorem opposite_corner_left {F : Type*} [Field F]
    (u₁ v₁ u₂ v₂ : F) :
    (u₁-u₁)*(v₂-v₁) = (u₁-u₂)*(v₂-v₂) := by
  simp

theorem opposite_corner_right {F : Type*} [Field F]
    (u₁ v₁ u₂ v₂ : F) :
    (u₂-u₁)*(v₁-v₁) = (u₂-u₂)*(v₁-v₂) := by
  simp

theorem bisector_at_left_coordinate {F : Type*} [Field F]
    {u₁ v₁ u₂ v₂ y : F} (hu : u₁ ≠ u₂)
    (h : (u₁-u₁)*(y-v₁) = (u₁-u₂)*(y-v₂)) : y = v₂ := by
  have hh : (u₁-u₂)*(y-v₂) = 0 := by
    simpa only [sub_self, zero_mul] using h.symm
  rcases mul_eq_zero.mp hh with hz | hz
  · exact (hu (sub_eq_zero.mp hz)).elim
  · exact sub_eq_zero.mp hz

theorem bisector_at_right_coordinate {F : Type*} [Field F]
    {u₁ v₁ u₂ v₂ x : F} (hv : v₂ ≠ v₁)
    (h : (x-u₁)*(v₂-v₁) = (x-u₂)*(v₂-v₂)) : x = u₁ := by
  have hh : (x-u₁)*(v₂-v₁) = 0 := by
    simpa only [sub_self, mul_zero] using h
  rcases mul_eq_zero.mp hh with hz | hz
  · exact sub_eq_zero.mp hz
  · exact (hv (sub_eq_zero.mp hz)).elim

theorem singleton_opposite_no_collision {F : Type*} [Field F]
    {s t bv cu x y : F} (hbv : bv ≠ t) (hcu : cu ≠ s)
    (ha : (x=s ∧ y≠t) ∨ (x≠s ∧ y=t)) :
    (x-s)*(y-bv) ≠ (x-cu)*(y-t) := by
  intro h
  rcases ha with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
  · have hz : (s-cu)*(y-t) = 0 := by
      simpa only [sub_self, zero_mul] using h.symm
    exact (mul_ne_zero (sub_ne_zero.mpr hcu.symm) (sub_ne_zero.mpr hy)) hz
  · have hz : (x-s)*(t-bv) = 0 := by
      simpa only [sub_self, mul_zero] using h
    exact (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hbv.symm)) hz

theorem singleton_equal_labels_same_orientation {F : Type*} [Field F]
    {s t x y u₁ v₁ u₂ v₂ : F}
    (ha : (x=s ∧ y≠t) ∨ (x≠s ∧ y=t))
    (hb : (u₁=s ∧ v₁≠t) ∨ (u₁≠s ∧ v₁=t))
    (hc : (u₂=s ∧ v₂≠t) ∨ (u₂≠s ∧ v₂=t))
    (h : (x-u₁)*(y-v₁) = (x-u₂)*(y-v₂)) :
    (u₁=s ↔ u₂=s) := by
  rcases hb with ⟨hb₁,hb₂⟩ | ⟨hb₁,hb₂⟩ <;>
    rcases hc with ⟨hc₁,hc₂⟩ | ⟨hc₁,hc₂⟩
  · simp [hb₁,hc₁]
  · rw [hb₁,hc₂] at h
    exact (singleton_opposite_no_collision hb₂ hc₁ ha h).elim
  · rw [hb₂,hc₁] at h
    exact (singleton_opposite_no_collision hc₂ hb₁ ha h.symm).elim
  · simp [hb₁,hc₁]

theorem eisenstein_perp_norm (x y : ℤ) :
    (2*y-x)^2 - (2*y-x)*(-(2*x-y)) + (-(2*x-y))^2 =
    3*(x^2-x*y+y^2) := by
  ring

theorem eisenstein_bisector_linearization (x y bx by cx cy : ℤ) :
    (x-bx)^2-(x-bx)*(y-by)+(y-by)^2 -
      ((x-cx)^2-(x-cx)*(y-cy)+(y-cy)^2) =
      (bx^2-bx*by+by^2)-(cx^2-cx*cy+cy^2) -
      ((2*(bx-cx)-(by-cy))*x+(2*(by-cy)-(bx-cx))*y) := by
  ring

def seedA : Finset (ℤ × ℤ) :=
  {(-14,-9),(-10,-17),(11,5),(-9,-12),(5,15),(-10,-16),(7,5),(-15,0),(-17,4),(16,8),(-16,-6),(-5,-1)}

def seedB : Finset (ℤ × ℤ) :=
  {(-14,-14),(10,-5),(-2,16),(25,4),(-2,-12),(-23,-13),(23,15),(-1,-21),(-24,-9),(-4,20),(5,-20),(-8,4)}

def seedSquared (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem seed_certificate :
    seedA.card = 12 ∧ seedB.card = 12 ∧ Disjoint seedA seedB ∧
      ((seedA.product seedB).image (fun z => seedSquared z.1 z.2)).card = 85 := by
  decide

end W32StripBisectors
