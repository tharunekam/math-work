import Mathlib

namespace Erdos552

theorem marked_sign_pairing_zero {F : Type*} [Field F]
    (mu x : F) (h2 : (2 : F) ≠ 0) (hm : mu ≠ 0)
    (h : mu * x = -mu * x) : x = 0 := by
  have hz : (2 : F) * mu * x = 0 := by
    calc
      (2 : F) * mu * x = mu * x - (-mu * x) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hm)

theorem marked_primary_sign_orthogonal {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (beta : V →ₗ[F] V →ₗ[F] F) (T : V →ₗ[F] V)
    (mu : F) (x y : V) (h2 : (2 : F) ≠ 0) (hm : mu ≠ 0)
    (hs : ∀ u v, beta (T u) v = beta u (T v))
    (hx : T x = mu • x) (hy : T y = (-mu) • y) :
    beta x y = 0 := by
  apply marked_sign_pairing_zero mu (beta x y) h2 hm
  simpa only [hx, hy, map_smul, LinearMap.smul_apply, smul_eq_mul] using hs x y

theorem marked_sign_interval (b t dp rp dm rm : ℕ)
    (hp : dp + rp ≤ t) (hn : dm + rm ≤ b - t)
    (ht : t ≤ b) : dp + rp ≤ t ∧ t ≤ b - (dm + rm) := by
  omega

theorem marked_sign_capacity (b t dp rp dm rm : ℕ)
    (hp : dp + rp ≤ t) (hn : t ≤ b - (dm + rm))
    (hc : dm + rm ≤ b) : dp + rp + dm + rm ≤ b := by
  omega

theorem marked_sign_trace_regular_five (t : ℕ) (ht : t ≤ 2) :
    (4 : ZMod 5) + 2 * (t : ZMod 5) - 2 ≠ 0 := by
  interval_cases t <;> decide

theorem marked_sign_trace_irregular_five (t : ℕ) (hl : 1 ≤ t) (hu : t ≤ 3) :
    (4 : ZMod 5) + 2 * (t : ZMod 5) - 4 ≠ 0 := by
  interval_cases t <;> decide

end Erdos552

#print axioms Erdos552.marked_sign_pairing_zero
#print axioms Erdos552.marked_primary_sign_orthogonal
#print axioms Erdos552.marked_sign_interval
#print axioms Erdos552.marked_sign_capacity
#print axioms Erdos552.marked_sign_trace_regular_five
#print axioms Erdos552.marked_sign_trace_irregular_five
