import Mathlib

namespace BealCM.FiveFibre.InertiaRealTrace

variable {R : Type*} [Ring R]

/-- The fifth cyclotomic relation already forces exact fifth-order action. -/
theorem fifth_power (T : R) (hn : T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0) :
    T ^ 5 = 1 := by
  calc
    T ^ 5 = (T ^ 4 + T ^ 3 + T ^ 2 + T + 1) * T -
        (T ^ 4 + T ^ 3 + T ^ 2 + T + 1) + 1 := by noncomm_ring
    _ = 1 := by rw [hn]; simp

/-- The trace of the wild fifth root satisfies the real quadratic equation
whose discriminant is five. -/
theorem trace_polynomial (T : R) (hn : T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0) :
    (T + T ^ 4) ^ 2 + (T + T ^ 4) = 1 := by
  have h5 := fifth_power T hn
  have h8 : T ^ 8 = T ^ 3 := by
    calc
      T ^ 8 = T ^ 5 * T ^ 3 := by noncomm_ring
      _ = T ^ 3 := by rw [h5, one_mul]
  calc
    (T + T ^ 4) ^ 2 + (T + T ^ 4) =
        T ^ 8 + 2 * T ^ 5 + T ^ 4 + T ^ 2 + T := by noncomm_ring
    _ = (T ^ 4 + T ^ 3 + T ^ 2 + T + 1) + 1 := by
      rw [h8, h5]
      noncomm_ring
    _ = 1 := by rw [hn]; simp

/-- Both local inertia generators commute with the real wild trace. -/
theorem trace_commutes (T Q : R)
    (hn : T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0) (hr : T * Q * T = Q) :
    (T + T ^ 4) * T = T * (T + T ^ 4) ∧
    (T + T ^ 4) * Q = Q * (T + T ^ 4) := by
  have h5 := fifth_power T hn
  have left : Q * T = T ^ 4 * Q := by
    calc
      Q * T = (T ^ 5) * Q * T := by rw [h5]; simp
      _ = T ^ 4 * (T * Q * T) := by noncomm_ring
      _ = T ^ 4 * Q := by rw [hr]
  have right : T * Q = Q * T ^ 4 := by
    calc
      T * Q = T * Q * T ^ 5 := by rw [h5, mul_one]
      _ = (T * Q * T) * T ^ 4 := by noncomm_ring
      _ = Q * T ^ 4 := by rw [hr]
  constructor
  · noncomm_ring
  · rw [add_mul, right, ← left, mul_add]
    abel

section LinearQuotients

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Commuting with a linear operator preserves the image defining every
one of its scalar residual quotients. -/
theorem stable_scalar_quotient (S U : Module.End K V) (a : K)
    (hSU : S * U = U * S) :
    ∀ v ∈ LinearMap.range (S - a • LinearMap.id), U v ∈ LinearMap.range (S - a • LinearMap.id) := by
  rintro v ⟨w, rfl⟩
  refine ⟨U w, ?_⟩
  have hc := LinearMap.congr_fun hSU w
  change S (U w) = U (S w) at hc
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
  rw [hc]

/-- The specific scalar quotient of the real wild trace is stable under
both actual linear inertia operators. -/
theorem trace_quotient_stable (T Q : Module.End K V) (a : K)
    (hn : T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0) (hr : T * Q * T = Q) :
    (∀ v ∈ LinearMap.range (T + T ^ 4 - a • LinearMap.id),
      T v ∈ LinearMap.range (T + T ^ 4 - a • LinearMap.id)) ∧
    (∀ v ∈ LinearMap.range (T + T ^ 4 - a • LinearMap.id),
      Q v ∈ LinearMap.range (T + T ^ 4 - a • LinearMap.id)) := by
  obtain ⟨ht, hq⟩ := trace_commutes T Q hn hr
  exact ⟨stable_scalar_quotient _ _ _ ht, stable_scalar_quotient _ _ _ hq⟩

end LinearQuotients

#print axioms fifth_power
#print axioms trace_polynomial
#print axioms trace_commutes
#print axioms trace_quotient_stable
end BealCM.FiveFibre.InertiaRealTrace
