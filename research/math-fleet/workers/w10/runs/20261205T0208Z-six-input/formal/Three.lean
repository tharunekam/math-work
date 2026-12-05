import Mathlib

namespace MO511399.Three

/-- The three coefficients produced by the square-anchor labels 3, 67 and 84. -/
def f (n x : ℕ) : ℕ :=
  ((3519376 * n + 1887881) * x + 1) *
  ((7056 * n + 3785) * x + 1) *
  ((4489 * n + 2408) * x + 1)

/-- Each simultaneous solution produces three distinct, explicitly specified positive inputs. -/
theorem family (n s t : ℕ) (hs : 314230 * n + 168561 = s ^ 2)
    (ht : 613872 * n + 329296 = t ^ 2) :
    IsSquare (f n 70) ∧ IsSquare (f n 87) ∧ IsSquare (f n (126697536 * n + 67963728)) ∧
    0 < 70 ∧ 70 < 87 ∧ 87 < 126697536 * n + 67963728 := by
  refine ⟨⟨201 * (54880 * n + 29439) * s, ?_⟩,
    ⟨28 * (390543 * n + 209497) * t, ?_⟩,
    ⟨(21116256 * n + 11327287) * (945504 * n + 507191) * (754152 * n + 404545), ?_⟩,
    by decide, by decide, by omega⟩
  · calc
      f n 70 = (201 * (54880 * n + 29439))^2 * (314230 * n + 168561) := by unfold f; ring
      _ = _ := by rw [hs]; ring
  · calc
      f n 87 = (28 * (390543 * n + 209497))^2 * (613872 * n + 329296) := by unfold f; ring
      _ = _ := by rw [ht]; ring
  · unfold f
    ring

/-- The family has a simultaneous positive integral specialization. -/
theorem seed : ∃ n s t : ℕ, 0 < n ∧ 314230 * n + 168561 = s^2 ∧ 613872 * n + 329296 = t^2 := by
  exact ⟨25157963478248595011086808548846517496272091066378572808046755247656332723474422014660, 2811651981268317640209009475959163833327189981, 3929856149570798414143182739169155404063516604, by decide, by decide, by decide⟩

/-- A verified positive three-input specialization on a primitive 93-digit anchor. -/
theorem positive_example : ∃ n : ℕ, 0 < n ∧
    IsSquare (f n 70) ∧ IsSquare (f n 87) ∧ IsSquare (f n (126697536 * n + 67963728)) ∧
    0 < 70 ∧ 70 < 87 ∧ 87 < 126697536 * n + 67963728 := by
  obtain ⟨n,s,t,hn,hs,ht⟩ := seed
  exact ⟨n, hn, family n s t hs ht⟩

end MO511399.Three

#print axioms MO511399.Three.positive_example
