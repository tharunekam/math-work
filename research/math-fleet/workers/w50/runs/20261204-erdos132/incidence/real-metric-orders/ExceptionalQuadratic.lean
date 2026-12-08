import Mathlib

namespace Erdos132.ExceptionalQuadratic

/-- The rational trace of the constructed phase provides an explicit inverse of six. -/
theorem rational_trace_inverse (r x k : ℚ) (hx : (r + 1) * x = r - 1)
    (hk : r + 1 = 24 * k) : 6 * (k * (2 - 2 * x)) = 1 := by
  linear_combination (-1 / 2 : ℚ) * hx + ((x - 1) / 2) * hk

theorem rational_trace_arbitrary_denominator (r x k : ℚ) (hx : (r + 1) * x = r - 1)
    (hk : r + 1 = 4 * k) : k * (2 - 2 * x) = 1 := by
  linear_combination (-1 / 2 : ℚ) * hx + ((x - 1) / 2) * hk

/-- From a genuine phase (s+1)/(s-1) and its inverse, the rotation subring
contains an element whose product with M is one. -/
theorem complex_trace_witness (R : Subring ℂ) (M : ℕ) (s : ℂ)
    (hs : s ^ 2 = 1 - 4 * (M : ℂ)) (hm : s - 1 ≠ 0) (hp : s + 1 ≠ 0)
    (hf : (s + 1) / (s - 1) ∈ R) (hb : (s - 1) / (s + 1) ∈ R) :
    ∃ t ∈ R, (M : ℂ) * t = 1 := by
  let t := 2 - (s + 1) / (s - 1) - (s - 1) / (s + 1)
  have ht : t ∈ R := R.sub_mem (R.sub_mem (R.natCast_mem 2) hf) hb
  have hprod : t * ((s - 1) * (s + 1)) = -4 := by
    dsimp [t]
    field_simp [hm, hp] <;> ring
  have hden : (s - 1) * (s + 1) = -(4 * (M : ℂ)) := by
    linear_combination hs
  rw [hden] at hprod
  refine ⟨t, ht, ?_⟩
  linear_combination (-1 / 4 : ℂ) * hprod

theorem no_specialization_at_divisor {R K : Type*} [CommRing R] [CommRing K]
    [Nontrivial K] (M : ℕ) (t : R) (hw : (M : R) * t = 1)
    (hM : (M : K) = 0) (φ : R →+* K) : False := by
  have h : (M : K) * φ t = 1 := by simpa using congrArg φ hw
  rw [hM, zero_mul] at h
  exact zero_ne_one h

/-- An equilateral phase and its fourth-power relation force characteristic three. -/
theorem three_eq_zero_of_equilateral {R : Type*} [CommRing R]
    (u : R) (hq : u ^ 2 - u + 1 = 0) (hfour : u ^ 4 = 1) : (3 : R) = 0 := by
  have hthree : u ^ 3 = -1 := by
    linear_combination (u + 1) * hq
  have hu : u = -1 := by
    have hneg : -u = (1 : R) := by
      calc
        -u = u ^ 3 * u := by rw [hthree]; ring
        _ = 1 := by simpa [pow_succ] using hfour
    linear_combination -hneg
  rw [hu] at hq
  linear_combination hq

theorem fourth_quotient_trivial {R : Type*} [CommRing R] (u v : R)
    (hq : u ^ 2 - u + 1 = 0) (hfour : u ^ 4 = 1) (hinv : 6 * v = 1) :
    (1 : R) = 0 := by
  have h := three_eq_zero_of_equilateral u hq hfour
  linear_combination (2 * v) * h - hinv

#print axioms rational_trace_inverse
#print axioms rational_trace_arbitrary_denominator
#print axioms complex_trace_witness
#print axioms no_specialization_at_divisor
#print axioms three_eq_zero_of_equilateral
#print axioms fourth_quotient_trivial

end Erdos132.ExceptionalQuadratic
