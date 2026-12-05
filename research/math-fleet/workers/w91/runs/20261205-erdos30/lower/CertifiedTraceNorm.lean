import QuadraticRingCertificate
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Recover the Frobenius conjugate, trace and norm from a multiplicative-order certificate. -/

namespace W91.CertifiedTraceNorm

/-- The two roots of the quadratic are exchanged by the base-field Frobenius
when the multiplicative order of the chosen root exceeds the field size. -/
theorem trace_norm_of_order {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (x : E) (t n : F) (hq : 1 < Fintype.card F) (ho : Fintype.card F < orderOf x)
    (hrel : x*x = -algebraMap F E n + algebraMap F E t*x) :
    x + x^(Fintype.card F) = algebraMap F E t ∧
      x*x^(Fintype.card F) = algebraMap F E n := by
  let q := Fintype.card F
  let y := x^q
  have hne : y ≠ x := by
    intro h
    have heq : x^q = x^1 := by simpa only [pow_one] using h
    have hi : q = 1 := pow_injOn_Iio_orderOf (x := x) ho (lt_trans hq ho) heq
    exact (ne_of_gt hq) hi
  have hconj : y*y = -algebraMap F E n + algebraMap F E t*y := by
    let σ := FiniteField.frobeniusAlgHom F E
    change σ x * σ x = -algebraMap F E n + algebraMap F E t * σ x
    simpa only [map_mul, map_neg, map_add, AlgHom.commutes] using congrArg σ hrel
  have hfactor : (y-x)*(y+x-algebraMap F E t) = 0 := by
    linear_combination hconj - hrel
  have hsum : y+x-algebraMap F E t = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)
  constructor
  · change x+y = algebraMap F E t
    linear_combination hsum
  · change x*y = algebraMap F E n
    linear_combination x*hsum - hrel

/-- The parameters in the binary certificate are the actual field trace and norm
of the specified primitive element ω. -/
theorem trace_norm_of_checks {F : Type*} [Field F] [Fintype F] (t n : F)
    (m : ℕ) (hm : 0 < m) (hq : 1 < Fintype.card F)
    (hsize : (Fintype.card F)^2 = m+1)
    (hc : W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) m) :
    let E := QuadraticAlgebra F (-n) t
    let x : E := QuadraticAlgebra.omega
    x + x^(Fintype.card F) = algebraMap F E t ∧
      x*x^(Fintype.card F) = algebraMap F E n := by
  let E := QuadraticAlgebra F (-n) t
  let x : E := QuadraticAlgebra.omega
  obtain ⟨hf, ho⟩ := W91.QuadraticRingCertificate.field_and_order t n m hm hsize hc
  let _ : Field E := hf.toField
  have hlt : Fintype.card F < m := by
    have htwo : 2 ≤ Fintype.card F := hq
    have hmul := Nat.mul_le_mul_right (Fintype.card F) htwo
    rw [pow_two] at hsize
    omega
  have hxOrder : orderOf x = m := ho
  apply trace_norm_of_order x t n hq (hlt.trans_eq hxOrder.symm)
  simpa only [map_neg] using
    (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := -n) (b := t))

end W91.CertifiedTraceNorm
