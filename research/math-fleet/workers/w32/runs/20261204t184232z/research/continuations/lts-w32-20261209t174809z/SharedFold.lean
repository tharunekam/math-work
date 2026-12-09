import Mathlib

namespace Fleet661

/-- Composition of distinct index reflections is a nonzero translation. -/
theorem shared_fold_reflection_comp (s u j : ℤ) :
    u - (s-j) = j+(u-s) := by
  ring

/-- An index cannot have the same reflected partner for different pin indices. -/
theorem shared_fold_pair_unique (s u j k : ℤ)
    (hs : j+k=s) (hu : j+k=u) : s=u := by
  omega

/-- Two congruent pin positions force divisibility of the index difference. -/
theorem shared_fold_pin_spacing (P D C s u : ℤ)
    (hs : P ∣ C+D*s) (hu : P ∣ C+D*u) : P ∣ D*(s-u) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hu
  refine ⟨a-b, ?_⟩
  linear_combination ha - hb

/-- Bezout cancellation turns a spacing constraint into a pin-index congruence. -/
theorem shared_fold_unit_spacing (P D s u a b : ℤ)
    (hab : a*D+b*P=1) (h : P ∣ D*(s-u)) : P ∣ s-u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨a*k+b*(s-u), ?_⟩
  linear_combination (s-u)*hab - a*hk

end Fleet661
