import Mathlib

namespace Erdos552

/-- A prescribed eigenvector at the bottom of a Jordan chain forces the sign
on any lifted representative, modulo the lower kernel. -/
theorem socle_lift_sign_residual {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (Q T : V →ₗ[F] V) (mu : F) (x : V)
    (hcomm : ∀ u, Q (T u) = T (Q u))
    (hx : T (Q x) = mu • Q x) :
    Q (T x - mu • x) = 0 := by
  rw [map_sub, hcomm, map_smul, hx, sub_self]

/-- The bottom map detects equality of primitive classes. -/
theorem socle_lift_difference {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (Q D : V →ₗ[F] V) (x y z : V)
    (h : Q x = Q y + Q (D z)) :
    Q (x - y - D z) = 0 := by
  rw [map_sub, map_sub, h]
  abel

/-- Opposite forced signs of the bottom images give orthogonal lifted
representatives for the primitive pairing. -/
theorem socle_lift_opposite_pairing {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (beta : V →ₗ[F] V →ₗ[F] F) (Q T : V →ₗ[F] V)
    (mu : F) (x y : V) (h2 : (2 : F) ≠ 0) (hm : mu ≠ 0)
    (hs : ∀ u v, beta (T u) v = beta u (T v))
    (hq : ∀ u v, beta (Q u) v = beta u (Q v))
    (hc : ∀ u, Q (T u) = T (Q u))
    (hx : T (Q x) = mu • Q x)
    (hy : T (Q y) = (-mu) • Q y) :
    beta (Q x) y = 0 := by
  have hp : mu * beta (Q x) y = beta (Q x) (T y) := by
    simpa only [hx, map_smul, LinearMap.smul_apply, smul_eq_mul] using hs (Q x) y
  have hn : beta (Q x) (T y) = (-mu) * beta (Q x) y := by
    calc
      beta (Q x) (T y) = beta x (Q (T y)) := hq x (T y)
      _ = beta x ((-mu) • Q y) := by rw [hc, hy]
      _ = (-mu) * beta (Q x) y := by
        rw [map_smul, smul_eq_mul, ← hq x y]
  have hz : (2 : F) * mu * beta (Q x) y = 0 := by
    calc
      (2 : F) * mu * beta (Q x) y =
          mu * beta (Q x) y - (-mu) * beta (Q x) y := by ring
      _ = 0 := sub_eq_zero.mpr (hp.trans hn)
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hm)

/-- In the order-23 Gram control, a zero trace forces both length-three
chains to have the negative sign in the old, unlifted budget. -/
theorem socle_trace_zero_forces_sign (t2 t3 : ℕ)
    (h2 : t2 ≤ 2) (h3 : t3 ≤ 2)
    (ht : (4 : ZMod 5) + 4 * (2 * (t2 : ZMod 5) - 2) +
      6 * (2 * (t3 : ZMod 5) - 2) = 0) :
    t2 = 2 ∧ t3 = 0 := by
  interval_cases t2 <;> interval_cases t3 <;> revert ht <;> decide

theorem socle_trace_exclusion_five (t2 t3 : ℕ)
    (h2 : t2 ≤ 2) (hl : 1 ≤ t3) (h3 : t3 ≤ 2) :
    (4 : ZMod 5) + 4 * (2 * (t2 : ZMod 5) - 2) +
      6 * (2 * (t3 : ZMod 5) - 2) ≠ 0 := by
  intro ht
  have h := (socle_trace_zero_forces_sign t2 t3 h2 h3 ht).2
  omega

end Erdos552

#print axioms Erdos552.socle_lift_sign_residual
#print axioms Erdos552.socle_lift_difference
#print axioms Erdos552.socle_lift_opposite_pairing
#print axioms Erdos552.socle_trace_zero_forces_sign
#print axioms Erdos552.socle_trace_exclusion_five
