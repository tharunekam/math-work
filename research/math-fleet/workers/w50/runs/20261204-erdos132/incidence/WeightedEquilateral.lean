import Mathlib

namespace Erdos132.WeightedEquilateral

def sq {K : Type*} [Field K] (w : K) (a b : K × K) : K :=
  (a.1-b.1)^2+w*(a.2-b.2)^2

def area {K : Type*} [Field K] (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem area_identity {K : Type*} [Field K] (w : K) (a b c : K × K) :
    4*w*area a b c ^ 2 =
      4*sq w a b*sq w a c-(sq w a b+sq w a c-sq w b c)^2 := by
  unfold sq area
  ring

/-- The obstruction is the square class of 3w, not that of 3 alone.
This distinction matters for a weighted Gram descent over a smaller field. -/
theorem root_of_equilateral {K : Type*} [Field K]
    (w : K) (a b c : K × K) (t : K) (ht : t ≠ 0)
    (hab : sq w a b = t) (hac : sq w a c = t) (hbc : sq w b c = t) :
    ∃ z : K, z^2 = 3*w := by
  have h : 4*w*area a b c ^ 2 = 3*t^2 := by
    calc
      _ = 4*sq w a b*sq w a c-(sq w a b+sq w a c-sq w b c)^2 :=
        area_identity w a b c
      _ = 3*t^2 := by rw [hab,hac,hbc]; ring
  have hh : (2*w*area a b c)^2 = (3*w)*t^2 := by
    calc
      _ = w*(4*w*area a b c ^ 2) := by ring
      _ = w*(3*t^2) := by rw [h]
      _ = _ := by ring
  refine ⟨(2*w*area a b c)/t, ?_⟩
  rw [div_pow,hh]
  field_simp [ht]

/-- The converse has a denominator-free witness:
(0,0), (2w,0), (w,z), with squared side (2w)^2. -/
theorem equilateral_of_root {K : Type*} [Field K]
    (w z : K) (hw : w ≠ 0) (h2 : (2 : K) ≠ 0) (hz : z^2 = 3*w) :
    ∃ a b c : K × K, ∃ t : K,
      t ≠ 0 ∧ sq w a b = t ∧ sq w a c = t ∧ sq w b c = t := by
  refine ⟨(0,0),(2*w,0),(w,z),(2*w)^2,
    pow_ne_zero 2 (mul_ne_zero h2 hw), ?_, ?_, ?_⟩
  · change ((0 : K)-2*w)^2+w*(0-0)^2=(2*w)^2
    ring
  · change ((0 : K)-w)^2+w*(0-z)^2=(2*w)^2
    calc
      _ = w^2+w*z^2 := by ring
      _ = _ := by rw [hz]; ring
  · change (2*w-w)^2+w*(0-z)^2=(2*w)^2
    calc
      _ = w^2+w*z^2 := by ring
      _ = _ := by rw [hz]; ring

theorem nonzero_equilateral_iff {K : Type*} [Field K]
    (w : K) (hw : w ≠ 0) (h2 : (2 : K) ≠ 0) :
    (∃ a b c : K × K, ∃ t : K,
      t ≠ 0 ∧ sq w a b = t ∧ sq w a c = t ∧ sq w b c = t) ↔
    ∃ z : K, z^2 = 3*w := by
  constructor
  · rintro ⟨a,b,c,t,ht,hab,hac,hbc⟩
    exact root_of_equilateral w a b c t ht hab hac hbc
  · rintro ⟨z,hz⟩
    exact equilateral_of_root w z hw h2 hz

end Erdos132.WeightedEquilateral

#print axioms Erdos132.WeightedEquilateral.area_identity
#print axioms Erdos132.WeightedEquilateral.root_of_equilateral
#print axioms Erdos132.WeightedEquilateral.equilateral_of_root
#print axioms Erdos132.WeightedEquilateral.nonzero_equilateral_iff
