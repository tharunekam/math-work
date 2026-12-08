import FourCoefficientReal
import SpectrumFieldList
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Group.Irreducible.Lemmas

namespace Erdos132.FourCoefficient
open Polynomial

noncomputable def modulusPoly : Modulus → ℚ[X]
  | .linear p => X+C (p:ℚ)
  | .quadratic p q => X^2+C (q:ℚ)*X+C (p:ℚ)
  | .cubic p q r => X^3+C (r:ℚ)*X^2+C (q:ℚ)*X+C (p:ℚ)
  | .quartic p q r s => X^4+C (s:ℚ)*X^3+C (r:ℚ)*X^2+C (q:ℚ)*X+C (p:ℚ)

theorem evaluate_modulus (m : Modulus) (t : ℝ) :
    aeval t (modulusPoly m)=equation m t := by
  cases m <;> simp [modulusPoly,equation]

/-- An invertible affine substitution and a nonzero rational constant preserve
irreducibility. This accounts for every change of generator in the small charts. -/
theorem affine_irreducible {p q : ℚ[X]} (hp : Irreducible p) (a b k : ℚ) (ha : a≠0) (hk : k≠0)
    (identity : aeval (C a*X+C b) p = q*C k) : Irreducible q := by
  let : Invertible a := invertibleOfNonzero ha
  have hi := (MulEquiv.irreducible_iff (algEquivCMulXAddC a b)).2 hp
  change Irreducible (aeval (C a*X+C b) p) at hi
  rw [identity] at hi
  exact (irreducible_mul_isUnit ((isUnit_iff_ne_zero.mpr hk).map (C : ℚ →+* ℚ[X]))).1 hi

private theorem degree_add_term {f : ℚ[X]} {n k : ℕ} (hf : f.natDegree = n)
    (x : ℚ) (hk : k < n) : (f + C x * X^k).natDegree = n := by
  have bound : (C x * X^k : ℚ[X]).natDegree ≤ k := by
    calc
      _ ≤ (C x).natDegree + (X^k : ℚ[X]).natDegree := natDegree_mul_le
      _ = k := by rw [natDegree_C, natDegree_X_pow, Nat.zero_add]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hf

private theorem degree_add_linear {f : ℚ[X]} {n : ℕ} (hf : f.natDegree = n)
    (x : ℚ) (hk : 1 < n) : (f + C x * X).natDegree = n := by
  simpa only [pow_one] using degree_add_term (k := 1) hf x hk

theorem degree_lt {m : Modulus} {v : V} (h : Closed m v) :
    (poly v).natDegree<(modulusPoly m).natDegree := by
  obtain ⟨a,b,c,d⟩ := v
  cases m with
  | linear p =>
    change b=0 ∧ c=0 ∧ d=0 at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have high : (modulusPoly (.linear p)).natDegree=1 := by
      exact natDegree_X_add_C _
    have low : (poly ⟨a,0,0,0⟩).natDegree≤0 := by
      simp [poly]
      <;> compute_degree
    rw [high]
    omega
  | quadratic p q =>
    change c=0 ∧ d=0 at h
    obtain ⟨rfl,rfl⟩ := h
    have high : (modulusPoly (.quadratic p q)).natDegree=2 := by
      simp only [modulusPoly, natDegree_add_C]
      exact degree_add_linear (show (X^2 : ℚ[X]).natDegree = 2 by simp) _ (by decide)
    have low : (poly ⟨a,b,0,0⟩).natDegree≤1 := by
      simp [poly]
      <;> compute_degree
    rw [high]
    omega
  | cubic p q r =>
    change d=0 at h
    subst d
    have high : (modulusPoly (.cubic p q r)).natDegree=3 := by
      simp only [modulusPoly, natDegree_add_C]
      apply degree_add_linear _ _ (by decide)
      exact degree_add_term (show (X^3 : ℚ[X]).natDegree = 3 by simp) _ (by decide)
    have low : (poly ⟨a,b,c,0⟩).natDegree≤2 := by
      simp [poly]
      <;> compute_degree
    rw [high]
    omega
  | quartic p q r s =>
    have high : (modulusPoly (.quartic p q r s)).natDegree=4 := by
      simp only [modulusPoly, natDegree_add_C]
      apply degree_add_linear _ _ (by decide)
      apply degree_add_term _ _ (by decide)
      exact degree_add_term (show (X^4 : ℚ[X]).natDegree = 4 by simp) _ (by decide)
    have low : (poly ⟨a,b,c,d⟩).natDegree≤3 := by
      simp [poly]
      <;> compute_degree
    rw [high]
    omega

private theorem sub_zero {u v : V} (e : sub u v=constant 0) : u=v := by
  cases u
  cases v
  simpa [sub,constant,sub_eq_zero] using e

theorem eval_injective {m : Modulus} {t : ℝ} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    {u v : V} (hu : Closed m u) (hv : Closed m v) (eq : eval u t=eval v t) : u=v := by
  by_contra ne
  have root : aeval t (modulusPoly m)=0 := (evaluate_modulus m t).trans hr
  have non := nonzero_at root irr (degree_lt (sub_closed hu hv)) (fun h => ne (sub_zero h))
  exact non ((eval_sub u v t).trans (sub_eq_zero.mpr eq))

end Erdos132.FourCoefficient
#print axioms Erdos132.FourCoefficient.eval_injective
