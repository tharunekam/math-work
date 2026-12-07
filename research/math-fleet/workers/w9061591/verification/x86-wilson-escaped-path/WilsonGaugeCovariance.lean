import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gauge covariance on the canonical periodic Wilson lattice

The plaquette, energy and insertion axioms are those of the registered
Yang–Mills statement. The trace calculation uses Mathlib's cyclic trace law.
-/

namespace W9061591.WilsonGauge

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- A transformation at every site acts at the two endpoints of each link. -/
noncomputable def transform (t : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹

theorem transform_one (U : Configuration g l) : transform 1 U = U := by
  funext e
  simp [transform]

theorem transform_mul (t s : Site l → g.image) (U : Configuration g l) :
    transform (t * s) U = transform t (transform s U) := by
  funext e
  simp [transform, mul_assoc]

theorem transform_inverse (t : Site l → g.image) (U : Configuration g l) :
    transform t⁻¹ (transform t U) = U := by
  rw [← transform_mul, inv_mul_cancel, transform_one]

/-- The four link transformations cancel except for conjugation at the origin. -/
theorem plaquette_transform (t : Site l → g.image) (U : Configuration g l)
    (x : Site l) (i j : Axis) :
    plaquette (transform t U) x i j = t x * plaquette U x i j * (t x)⁻¹ := by
  have square : x + (Pi.single j 1 : Site l) + Pi.single i 1 =
      x + (Pi.single i 1 : Site l) + Pi.single j 1 := by ac_rfl
  simp only [plaquette, transform, square]
  group

theorem trace_conjugate (a b : g.image) :
    (a * b * a⁻¹).val.val.trace = b.val.val.trace := by
  exact Matrix.trace_units_conj (Unitary.toUnits a.val) b.val.val

theorem wilsonEnergy_transform (t : Site l → g.image) (U : Configuration g l) :
    wilsonEnergy (transform t U) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [plaquette_transform, trace_conjugate]

/-- Both the finite insertion product and the unnormalized Boltzmann weight
are invariant before integration against the product Haar measure. -/
theorem weightedInsertion_transform {C : WilsonFamily g} (h : WilsonRegularity C)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N))
    (t : Site (C.period p * C.denominator N) → g.image)
    (U : Configuration g (C.period p * C.denominator N)) :
    (∏ i, C.insertion N p (v i) (x i) (transform t U)) *
        (Real.exp (-C.beta N p * wilsonEnergy (transform t U)) : ℂ) =
      (∏ i, C.insertion N p (v i) (x i) U) *
        (Real.exp (-C.beta N p * wilsonEnergy U) : ℂ) := by
  rw [wilsonEnergy_transform]
  have hi (i : Fin n) : C.insertion N p (v i) (x i) (transform t U) =
      C.insertion N p (v i) (x i) U := h.invariant N p (v i) (x i) t U
  simp only [hi]

end W9061591.WilsonGauge
