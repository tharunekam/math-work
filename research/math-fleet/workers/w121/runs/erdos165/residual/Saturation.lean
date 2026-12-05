import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos165.Saturation

/-- A protected ordinary nonedge cannot be added by any triangle-free completion.
Only the original common witness and inclusion of all original edges are needed. -/
theorem ordinary_unchanged {V : Type*} {ordinary : V → Prop} {E F : V → V → Prop}
    (incl : ∀ x y, E x y → F x y)
    (free : ∀ x y z, F x y → F y z → ¬ F x z)
    (witness : ∀ x y, ordinary x → ordinary y → x ≠ y → ¬ E x y →
      ∃ z, E x z ∧ E z y)
    {x y : V} (hx : ordinary x) (hy : ordinary y) (ne : x ≠ y) :
    F x y ↔ E x y := by
  constructor
  · intro h
    by_contra miss
    obtain ⟨z,hxz,hzy⟩ := witness x y hx hy ne miss
    exact free x z y (incl _ _ hxz) (incl _ _ hzy) h
  · exact incl _ _

/-- The occupancy bound for a matching reservoir separates from two even with
arbitrarily small positive reservoir mass C. -/
theorem occupancy_gap {C : ℚ} (hc : 0 < C) :
    2 - (1+C)/(1/2+2*C/3) = 2*C/(3+4*C) ∧
    (1+C)/(1/2+2*C/3) < 2 := by
  have hp : (0:ℚ) < 1/2+2*C/3 := by linarith
  have hq : (0:ℚ) < 3+4*C := by linarith
  constructor
  · field_simp
    <;> ring
  · apply (div_lt_iff₀ hp).mpr
    linarith

end Erdos165.Saturation

#print axioms Erdos165.Saturation.ordinary_unchanged
#print axioms Erdos165.Saturation.occupancy_gap
