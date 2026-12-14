import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Exact original declaration blocks, extracted by sess-20261214-0603-1a4f.
Source: cab699ae1168696a0bef6ff3be234429737df6b2; W9061604/W160/W17.
Use this closure or the original full closure consistently, never both. -/
namespace W160Interpolation
open scoped BigOperators
variable {X I P : Type*} [Fintype X] [Fintype I] [Fintype P]

noncomputable def mix (a : I → ℝ) (f : I → X → ℝ) (x : X) : ℝ := ∑ i, a i * f i x

noncomputable def edge (R : X → X → Prop) [DecidableRel R] (f g : X → ℝ) : ℝ :=
  ∑ x, ∑ y, if R x y then f x * g y else 0

end W160Interpolation
