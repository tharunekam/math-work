import Mathlib

/-!
Pointwise calculus for the dense rectangular matching saddle.  The parameter is
real, the fields are complex, and b is the complex time density at the point.
For physical time take b = 1; for the quantile coordinate take b = β(r).
-/

namespace WastlundDenseSaddle

noncomputable section

/-- The four-field ODE after a common reparametrization of time. -/
structure FlowAt (v b : ℂ) (X Y E D : ℝ → ℂ) (t : ℝ) : Prop where
  dX : HasDerivAt X (-b * Y t * E t) t
  dY : HasDerivAt Y (b * X t * D t) t
  dE : HasDerivAt E (b * (v - Y t) * E t) t
  dD : HasDerivAt D (b * (X t - v) * D t) t

/-- Differentiate the fixed-interval saddle identity y = ξ + v f g when
ξ' = 1, f' = -1/Y and g' = y'/X, and solve for y'. -/
theorem quantile_slope
    (ξ y f g : ℝ → ℂ) (t : ℝ) (X Y v p : ℂ)
    (hξ : HasDerivAt ξ 1 t) (hy : HasDerivAt y p t)
    (hf : HasDerivAt f (-1 / Y) t) (hg : HasDerivAt g (p / X) t)
    (hfix : y = fun s => ξ s + v * (f s * g s))
    (hX : X ≠ 0) (hY : Y ≠ 0) (hE : X - v * f t ≠ 0) :
    p = X * (Y - v * g t) / (Y * (X - v * f t)) := by
  have hc : HasDerivAt y (1 + v * ((-1 / Y) * g t + f t * (p / X))) t := by
    rw [hfix]
    exact hξ.add (HasDerivAt.const_mul v (hf.mul hg))
  have hp := hy.unique hc
  apply (eq_div_iff (mul_ne_zero hY hE)).2
  field_simp [hX, hY] at hp
  linear_combination hp

/-- The potential derivatives give the missing two equations for
E = X - v f and D = Y - v g. -/
theorem flow_of_potentials
    (v b : ℂ) (X Y f g : ℝ → ℂ) (t : ℝ)
    (hX : HasDerivAt X (-b * Y t * (X t - v * f t)) t)
    (hY : HasDerivAt Y (b * X t * (Y t - v * g t)) t)
    (hf : HasDerivAt f (-b * (X t - v * f t)) t)
    (hg : HasDerivAt g (b * (Y t - v * g t)) t) :
    FlowAt v b X Y (fun s => X s - v * f s) (fun s => Y s - v * g s) t := by
  constructor
  · exact hX
  · exact hY
  · have hv : -b * Y t * (X t - v * f t) - v * (-b * (X t - v * f t)) =
        b * (v - Y t) * (X t - v * f t) := by ring
    change HasDerivAt (fun s => X s - v * f s) (b * (v - Y t) * (X t - v * f t)) t
    rw [← hv]
    exact hX.sub (HasDerivAt.const_mul v hf)
  · have hv : b * X t * (Y t - v * g t) - v * (b * (Y t - v * g t)) =
        b * (X t - v) * (Y t - v * g t) := by ring
    change HasDerivAt (fun s => Y s - v * g s) (b * (X t - v) * (Y t - v * g t)) t
    rw [← hv]
    exact hY.sub (HasDerivAt.const_mul v hg)

/-- Differentiated left and right gap identities along the saddle. -/
theorem gap_derivatives
    {v b : ℂ} {X Y E D : ℝ → ℂ} {t : ℝ} (flow : FlowAt v b X Y E D t) :
    HasDerivAt (fun s => X s - E s) (-b * v * E t) t ∧
    HasDerivAt (fun s => Y s - D s) (b * v * D t) t := by
  constructor
  · have hv : -b * Y t * E t - b * (v - Y t) * E t = -b * v * E t := by ring
    rw [← hv]
    exact flow.dX.sub flow.dE
  · have hv : b * X t * D t - b * (X t - v) * D t = b * v * D t := by ring
    rw [← hv]
    exact flow.dY.sub flow.dD

/-- The derivative of the pressure first integral vanishes for every time
density, including at complex spectral parameters. -/
theorem first_integral_derivative
    {v b : ℂ} {X Y E D : ℝ → ℂ} {t : ℝ} (τ h : ℂ)
    (flow : FlowAt v b X Y E D t) :
    HasDerivAt
      (fun s => (X s - E s) * (Y s - D s) - v * (X s + Y s - τ - h)) 0 t := by
  obtain ⟨hp, hq⟩ := gap_derivatives flow
  have hl := ((flow.dX.add flow.dY).sub_const τ).sub_const h
  have hv : (-b * v * E t) * (Y t - D t) + (X t - E t) * (b * v * D t) -
      v * (-b * Y t * E t + b * X t * D t) = 0 := by ring
  rw [← hv]
  exact (hp.mul hq).sub (HasDerivAt.const_mul v hl)

/-- The quotient of the Y and D fields satisfies the physical age equation. -/
theorem age_quotient_derivative
    {v b : ℂ} {X Y E D : ℝ → ℂ} {t : ℝ} (flow : FlowAt v b X Y E D t)
    (hD : D t ≠ 0) :
    HasDerivAt (fun s => Y s / D s)
      (b * (X t - (X t - v) * (Y t / D t))) t := by
  have hv : ((b * X t * D t) * D t - Y t * (b * (X t - v) * D t)) / D t ^ 2 =
      b * (X t - (X t - v) * (Y t / D t)) := by
    field_simp [hD] <;> ring
  rw [← hv]
  exact flow.dY.div flow.dD hD

/-- The spatial first-variation coefficient, after division by β, with
J = Y/D and Z = D f/λ. -/
theorem spatial_stationarity
    (v τ h lam X Y D A f g : ℂ) (hlam : lam ≠ 0) (hDn : D ≠ 0)
    (hA : lam * A = X - τ) (hD : D = Y - v * g)
    (hI : v * f * g = X + Y - τ - h) :
    Y - X + (X - h + lam * A + lam * (1 - Y / D) * (D * f / lam)) = 0 := by
  have hc : lam * (1 - Y / D) * (D * f / lam) = (D - Y) * f := by
    field_simp [hDn, hlam]
  rw [hc, hA, hD]
  linear_combination -hI

/-- The scalar cutoff first variation with 1/β = Y E/λ, A = (X-τ)/λ,
J = Y/D and Z = D f/λ. -/
theorem cutoff_stationarity
    (v τ h lam X Y E D f g : ℂ) (hlam : lam ≠ 0) (hDn : D ≠ 0)
    (hshape : lam = τ * h) (hE : E = X - v * f) (hD : D = Y - v * g)
    (hI : v * f * g = X + Y - τ - h) :
    -1 + Y * E / lam + ((X - τ) / lam) * (X - h) +
      (D * f / lam) * (X - (X - v) * (Y / D)) = 0 := by
  have hz : D * f * (X - (X - v) * (Y / D)) =
      -X * (v * f * g) + Y * (X - E) := by
    calc
      D * f * (X - (X - v) * (Y / D)) = f * (D * X - (X - v) * Y) := by
        field_simp [hDn]
      _ = _ := by rw [hD, hE]; ring
  have hm : lam * (-1 + Y * E / lam + ((X - τ) / lam) * (X - h) +
      (D * f / lam) * (X - (X - v) * (Y / D))) = 0 := by
    calc
      _ = -lam + Y * E + (X - τ) * (X - h) +
            D * f * (X - (X - v) * (Y / D)) := by
        field_simp [hlam, hDn]
      _ = 0 := by rw [hz, hI, hshape]; ring
  exact (mul_eq_zero.mp hm).resolve_left hlam

end

end WastlundDenseSaddle
