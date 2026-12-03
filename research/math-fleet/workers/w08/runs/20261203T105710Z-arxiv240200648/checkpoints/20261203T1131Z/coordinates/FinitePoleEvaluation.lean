import generic.CompiledGeneric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace MobiusAlignment

open Polynomial Finset
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

def poleU (x : Fin n → K) (t : K) (i : Fin n) : K := (x i-t)⁻¹

def poleA (u y : Fin n → K) : K :=
  (n : K)*(∑ i, y i*u i) - (∑ i, y i)*(∑ i, u i)

def poleC (u : Fin n → K) : K :=
  (n : K)*(∑ i, u i^2) - (∑ i, u i)^2

def poleE (u y : Fin n → K) : K :=
  (n : K)*(∑ i, y i*u i^2) - (∑ i, y i)*(∑ i, u i^2)

def poleD (u : Fin n → K) : K :=
  (n : K)*(∑ i, u i^3) - (∑ i, u i)*(∑ i, u i^2)

theorem nodePoly_eval_ne_zero_of_ne (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (nodePoly x).eval t ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun i _ => (ht i).symm

theorem eval_omitPoly_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) (i : Fin n) :
    (omitPoly x i).eval t = -(nodePoly x).eval t * poleU x t i := by
  have h := congrArg (Polynomial.eval t) (nodePoly_factor x i)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  unfold poleU
  field_simp [sub_ne_zero.mpr (ht i)]
  linear_combination h

theorem eval_nodePoly_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (nodePoly x).derivative.eval t = -(nodePoly x).eval t * ∑ i, poleU x t i := by
  simp only [nodePoly_derivative, eval_finsetSum, eval_omitPoly_at_pole x t ht, mul_sum]

theorem eval_omitPoly_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t)
    (i : Fin n) :
    (omitPoly x i).derivative.eval t =
      (nodePoly x).eval t * poleU x t i * ((∑ j, poleU x t j) - poleU x t i) := by
  have he := congrArg (Polynomial.eval t) (node_mul_omit_derivative x i)
  simp only [eval_mul, eval_sub, eval_pow, eval_nodePoly_derivative_at_pole x t ht,
    eval_omitPoly_at_pole x t ht] at he
  apply mul_left_cancel₀ (nodePoly_eval_ne_zero_of_ne x t ht)
  rw [he]
  ring

private theorem pole_sum_difference (f g v : Fin n → K) (a b : K)
    (h : ∀ i, v i = a * f i - b * g i) :
    ∑ i, v i = a * (∑ i, f i) - b * (∑ i, g i) := by
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => h i)

private theorem pole_sum_scale (f v : Fin n → K) (a : K) (h : ∀ i, v i = a * f i) :
    ∑ i, v i = a * ∑ i, f i := by
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => h i)

private theorem pole_centered_moment (v y : Fin n → K) :
    (∑ i, ((n : K)*y i-∑ j, y j)*v i) =
     (n : K)*(∑ i, y i*v i)-(∑ i, y i)*(∑ i, v i) :=
  pole_sum_difference _ _ _ _ _ (fun _ => by ring)

theorem eval_centeredNumer_at_pole (x y : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (centeredNumer x y).eval t = -(nodePoly x).eval t * poleA (poleU x t) y := by
  simp only [centeredNumer, eval_finsetSum, eval_mul, eval_C, eval_omitPoly_at_pole x t ht]
  rw [poleA, ← pole_centered_moment]
  apply pole_sum_scale
  intro _
  ring

theorem eval_gram_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (gram x).eval t = ((nodePoly x).eval t)^2 * poleC (poleU x t) := by
  let p := (nodePoly x).eval t
  let u := poleU x t
  have he : ∑ i, (-p*u i)^2 = p^2 * ∑ i, u i^2 :=
    pole_sum_scale _ _ _ (fun _ => by ring)
  simp only [gram, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_omitPoly_at_pole x t ht]
  change (n : K) * (∑ i, (-p*u i)^2) - (∑ i, -p*u i)^2 = p^2*poleC u
  rw [he, ← mul_sum]
  unfold poleC
  ring

theorem eval_centeredNumer_derivative_at_pole (x y : Fin n → K) (t : K)
    (ht : ∀ i, x i ≠ t) :
    (centeredNumer x y).derivative.eval t = (nodePoly x).eval t *
      ((∑ i, poleU x t i)*poleA (poleU x t) y - poleE (poleU x t) y) := by
  let u := poleU x t
  let p := (nodePoly x).eval t
  let s := ∑ i, u i
  let w := fun i => (n : K)*y i-∑ j, y j
  simp only [centeredNumer, map_sum, derivative_C_mul, eval_finsetSum, eval_mul,
    eval_C, eval_omitPoly_derivative_at_pole x t ht]
  change ∑ i, w i * (p * u i * (s-u i)) = p*(s*poleA u y-poleE u y)
  have h1 : (∑ i, w i*u i) = poleA u y := pole_centered_moment u y
  have h2 : (∑ i, w i*u i^2) = poleE u y := pole_centered_moment (fun i => u i^2) y
  calc
    _ = (p*s)*(∑ i, w i*u i) - p*(∑ i, w i*u i^2) :=
      pole_sum_difference _ _ _ _ _ (fun _ => by ring)
    _ = _ := by rw [h1,h2]; ring

theorem eval_gram_derivative_at_pole (x : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (gram x).derivative.eval t = 2 * ((nodePoly x).eval t)^2 *
      (poleD (poleU x t) - (∑ i, poleU x t i)*poleC (poleU x t)) := by
  let u := poleU x t
  let p := (nodePoly x).eval t
  let s := ∑ i, u i
  let sq := ∑ i, u i^2
  let cu := ∑ i, u i^3
  have hs : ∑ i, p*u i*(s-u i) = (p*s)*s-p*sq :=
    pole_sum_difference (fun i => u i) (fun i => u i^2) _ _ _ (fun _ => by ring)
  have hp : ∑ i, 2*(-p*u i)*(p*u i*(s-u i)) = (2*p^2)*cu-(2*p^2*s)*sq :=
    pole_sum_difference (fun i => u i^3) (fun i => u i^2) _ _ _ (fun _ => by ring)
  have hsum : ∑ i, -p*u i = -p*s := by rw [←mul_sum]
  simp only [gram, map_sub, derivative_C_mul, map_sum, derivative_sq,
    eval_sub, eval_mul, eval_finsetSum, eval_C, eval_omitPoly_at_pole x t ht,
    eval_omitPoly_derivative_at_pole x t ht]
  change (n : K) * (∑ i, 2*(-p*u i)*(p*u i*(s-u i))) -
    (2*(∑ i, -p*u i))*(∑ i, p*u i*(s-u i)) = 2*p^2*(poleD u - s*poleC u)
  rw [hs,hp,hsum]
  change _ = 2*p^2*((n*cu-s*sq)-s*(n*sq-s^2))
  ring

theorem eval_criticalPoly_at_pole (x y : Fin n → K) (t : K) (ht : ∀ i, x i ≠ t) :
    (criticalPoly x y).eval t = 2 * ((nodePoly x).eval t)^3 *
      (poleA (poleU x t) y * poleD (poleU x t) - poleE (poleU x t) y * poleC (poleU x t)) := by
  simp only [criticalPoly, eval_sub, eval_mul, eval_C, eval_centeredNumer_at_pole x y t ht,
    eval_gram_at_pole x t ht, eval_centeredNumer_derivative_at_pole x y t ht,
    eval_gram_derivative_at_pole x t ht]
  ring

end
end MobiusAlignment
