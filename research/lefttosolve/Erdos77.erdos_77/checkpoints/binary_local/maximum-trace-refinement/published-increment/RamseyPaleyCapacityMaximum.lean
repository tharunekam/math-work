import RamseyPaleySharpCapacity
import Mathlib.Data.Finset.Lattice.Fold

namespace Erdos77PaleyCapacity

open Finset Erdos77PaleyBase

/-- Finite optimization for the actual twelve-point cut and all its old
edge witnesses. -/
noncomputable def capacity (s : ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin s => outside.toFinset)).powerset.filter
    (fun S => ∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ s)).sup Finset.card

theorem capacity_numerical {s : ℕ} (positive : 0 < s) :
    s*9^s/(64*2^s) ≤ capacity s ∧ 2^s*capacity s ≤ 9^s*s := by
  classical
  obtain ⟨⟨S, subS, lower, capS⟩, allUpper⟩ := exact_linear_order s positive
  constructor
  · exact lower.trans (le_sup (f := Finset.card)
      (mem_filter.mpr ⟨mem_powerset.mpr subS, capS⟩))
  · have upper : capacity s ≤ (9^s*s)/2^s := by
      change Finset.sup _ Finset.card ≤ _
      apply sup_le
      intro X hX
      obtain ⟨sub, cap⟩ := mem_filter.mp hX
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      simpa only [Nat.mul_comm X.card] using allUpper X (mem_powerset.mp sub) cap
    exact (Nat.mul_le_mul_left (2^s) upper).trans (Nat.mul_div_le _ _)

/-- A convenient unrounded lower estimate valid beyond the finite cutoff. -/
theorem pure_exponential_le_capacity {s : ℕ} (large : 128 ≤ s) :
    9^s ≤ 2^s*capacity s := by
  obtain ⟨lower, _⟩ := capacity_numerical (s := s) (by omega)
  have comp : 2^s ≤ 9^s := Nat.pow_le_pow_left (by decide) _
  have total : 128*9^s < 64*(2^s*capacity s)+64*2^s := calc
    _ ≤ s*9^s := Nat.mul_le_mul_right _ large
    _ < (64*2^s)*(s*9^s/(64*2^s)+1) := Nat.lt_mul_div_succ _ (by positivity)
    _ ≤ (64*2^s)*(capacity s+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ lower)
    _ = _ := by ring
  omega

end Erdos77PaleyCapacity

#print axioms Erdos77PaleyCapacity.capacity_numerical
#print axioms Erdos77PaleyCapacity.pure_exponential_le_capacity
