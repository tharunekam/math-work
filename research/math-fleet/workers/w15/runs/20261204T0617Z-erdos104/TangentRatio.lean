import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# A moving simple zero of a function of two real variables

A local product `R u v = f u * g v` satisfies a determinant identity for
its partial derivatives. A simple zero on `u = β v` violates the identity
at a point where `β` has nonzero derivative. The proof uses ordinary
derivatives on the two coordinate slices of a neighborhood rectangle.
-/

namespace W15TangentRatio

open scoped Topology

/-- A factorization on a rectangle, with a derivative of each factor at the
coordinate of the point. The two sets need only be neighborhoods. -/
def HasLocalProduct (R : ℝ → ℝ → ℝ) (x h : ℝ) : Prop :=
  ∃ (f g : ℝ → ℝ) (s t : Set ℝ) (df dg : ℝ),
    s ∈ 𝓝 x ∧ t ∈ 𝓝 h ∧ HasDerivAt f df x ∧ HasDerivAt g dg h ∧
      ∀ u ∈ s, ∀ v ∈ t, R u v = f u * g v

/-- Local coordinatewise factorization forces `R * R_xh - R_x * R_h = 0`.
Here `R_xh` differentiates first in the first coordinate, then in the second. -/
theorem determinant_eq_zero_of_local_product {R : ℝ → ℝ → ℝ} {x h : ℝ}
    (hprod : HasLocalProduct R x h) :
    R x h * deriv (fun v => deriv (fun u => R u v) x) h -
      deriv (fun u => R u h) x * deriv (R x) h = 0 := by
  obtain ⟨f, g, s, t, df, dg, hs, ht, hf, hg, hfg⟩ := hprod
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hh : h ∈ t := mem_of_mem_nhds ht
  have hxslice : ∀ v ∈ t, HasDerivAt (fun u => R u v) (df * g v) x := by
    intro v hv
    apply (hf.mul_const (g v)).congr_of_eventuallyEq
    exact Filter.Eventually.mono hs (fun u hu => hfg u hu v hv)
  have hhslice : HasDerivAt (R x) (f x * dg) h := by
    apply (hg.const_mul (f x)).congr_of_eventuallyEq
    exact Filter.Eventually.mono ht (fun v hv => hfg x hx v hv)
  have hmixed : HasDerivAt (fun v => deriv (fun u => R u v) x) (df * dg) h := by
    apply (hg.const_mul df).congr_of_eventuallyEq
    exact Filter.Eventually.mono ht (fun v hv => (hxslice v hv).deriv)
  rw [hfg x hx h hh, hmixed.deriv, (hxslice h hh).deriv, hhslice.deriv]
  ring

/-- At a zero of a local product, at least one of the two first partial
derivatives vanishes, expressed as a product equal to zero. -/
theorem partial_product_eq_zero_at_zero {R : ℝ → ℝ → ℝ} {x h : ℝ}
    (hprod : HasLocalProduct R x h) (hzero : R x h = 0) :
    deriv (fun u => R u h) x * deriv (R x) h = 0 := by
  simpa only [hzero, zero_mul, zero_sub, neg_eq_zero] using
    determinant_eq_zero_of_local_product hprod

/-- At the root `u = β h`, differentiate `(u - β v) * K u v` along each
coordinate. Only the derivatives of the two slices of `K` are assumed. -/
theorem moving_factor_partials {β : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {h b kx kh : ℝ}
    (hβ : HasDerivAt β b h)
    (hKx : HasDerivAt (fun u => K u h) kx (β h))
    (hKh : HasDerivAt (K (β h)) kh h) :
    HasDerivAt (fun u => (u - β h) * K u h) (K (β h) h) (β h) ∧
      HasDerivAt (fun v => (β h - β v) * K (β h) v) ((-b) * K (β h) h) h := by
  have hx : HasDerivAt (fun u : ℝ => u - β h) 1 (β h) :=
    (hasDerivAt_id' (β h)).sub_const (β h)
  have hv : HasDerivAt (fun v => β h - β v) (-b) h := hβ.const_sub (β h)
  constructor
  · simpa only [sub_self, one_mul, zero_mul, add_zero] using! hx.fun_mul hKx
  · simpa only [sub_self, zero_mul, add_zero] using! hv.fun_mul hKh

/-- A moving simple factor excludes any coordinatewise local product wherever
the root has nonzero velocity and its coefficient is nonzero. -/
theorem moving_simple_factor_no_local_product
    {β : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {h b kx kh : ℝ}
    (hβ : HasDerivAt β b h) (hb : b ≠ 0)
    (hKx : HasDerivAt (fun u => K u h) kx (β h))
    (hKh : HasDerivAt (K (β h)) kh h) (hK : K (β h) h ≠ 0) :
    ¬ HasLocalProduct (fun u v => (u - β v) * K u v) (β h) h := by
  intro hprod
  have hzero : (β h - β h) * K (β h) h = 0 := by rw [sub_self, zero_mul]
  have hpartials := partial_product_eq_zero_at_zero hprod hzero
  obtain ⟨hx, hv⟩ := moving_factor_partials hβ hKx hKh
  change deriv (fun u => (u - β h) * K u h) (β h) *
    deriv (fun v => (β h - β v) * K (β h) v) h = 0 at hpartials
  rw [hx.deriv, hv.deriv] at hpartials
  exact (mul_ne_zero hK (mul_ne_zero (neg_ne_zero.mpr hb) hK)) hpartials

/-- The linear root `u = a * h` gives a slanted simple-zero obstruction
when `a ≠ 0` and `K (a * h) h ≠ 0`. -/
theorem slanted_simple_factor_no_local_product
    {K : ℝ → ℝ → ℝ} {a h kx kh : ℝ} (ha : a ≠ 0)
    (hKx : HasDerivAt (fun u => K u h) kx (a * h))
    (hKh : HasDerivAt (K (a * h)) kh h) (hK : K (a * h) h ≠ 0) :
    ¬ HasLocalProduct (fun u v => (u - a * v) * K u v) (a * h) h := by
  exact moving_simple_factor_no_local_product (β := fun v : ℝ => a * v)
    (hasDerivAt_const_mul a : HasDerivAt (fun v : ℝ => a * v) a h) ha hKx hKh hK

end W15TangentRatio

#print axioms W15TangentRatio.determinant_eq_zero_of_local_product
#print axioms W15TangentRatio.partial_product_eq_zero_at_zero
#print axioms W15TangentRatio.moving_factor_partials
#print axioms W15TangentRatio.moving_simple_factor_no_local_product
#print axioms W15TangentRatio.slanted_simple_factor_no_local_product
