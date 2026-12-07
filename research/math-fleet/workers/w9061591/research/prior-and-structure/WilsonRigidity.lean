import WilsonNormalization
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

namespace W9061591.WilsonRigidity

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped ComplexOrder Matrix

variable {g : GaugeGroup}

/-- A unitary matrix attains the upper real-trace bound only at the identity. -/
theorem re_trace_eq_dimension_iff (a : g.image) :
    a.val.val.trace.re = ((g.n + 1 : ℕ) : ℝ) ↔ a = 1 := by
  constructor
  · intro h
    let A := a.val.val
    have hu : Aᴴ * A = 1 := a.val.property.1
    have hr : A.trace.re = ((g.n + 1 : ℕ) : ℝ) := h
    have hh : (A - 1)ᴴ * (A - 1) = (1 - Aᴴ) - (A - 1) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, hu, mul_one, one_mul]
    have hz : ((A - 1)ᴴ * (A - 1)).trace = 0 := by
      rw [hh, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose,
        Matrix.trace_one, Fintype.card_fin]
      apply Complex.ext <;> simp [hr]
    have hm : A - 1 = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    apply Subtype.ext
    apply Subtype.ext
    exact sub_eq_zero.mp hm
  · rintro rfl
    change (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re = _
    simp [Matrix.trace_one]

theorem positive_action_iff (a : g.image) :
    0 < 1 - a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) ↔ a ≠ 1 := by
  have hp : 0 < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have bound := (W9061591.WilsonNormalization.action_term_bounds a).1
  have hz : 1 - a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) = 0 ↔ a = 1 := by
    rw [← re_trace_eq_dimension_iff a]
    constructor
    · intro h
      have hd : a.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ) = 1 := by linarith
      simpa using (div_eq_iff hp.ne').mp hd
    · intro h
      rw [h, div_self hp.ne', sub_self]
  exact ⟨fun h ha => (ne_of_gt h) (hz.mpr ha), fun h => lt_of_le_of_ne bound (Ne.symm (fun z => h (hz.mp z)))⟩

end W9061591.WilsonRigidity
