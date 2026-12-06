import W863PolynomialClosure
import W863NearestRepresentatives

/-! # Finite polynomial sign descriptions for the real nearest-point conditions -/

namespace W863NearestCoordinateFormula

open OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open MvPolynomial W863PolynomialPullback W863PolynomialClosure

variable {σ : Type*} {n j m : ℕ}

def locus (P : Finset (MvPolynomial (Index n) ℝ)) (b : Index n → ℝ) : Prop :=
  ∀ f ∈ P, eval b f = 0

noncomputable def query (v : Fin (j+1) → HSpace n) (t : Fin (j+1) → ℝ) (i : Index n) :
    ℝ := ∑ h, t h * realCoordinates (v h) i

noncomputable def distance (u b : Index n → ℝ) : ℝ := ∑ i, (u i - b i)^2

def minimum (P : Finset (MvPolynomial (Index n) ℝ)) (u b : Index n → ℝ) : Prop :=
  ∀ c : Index n → ℝ, locus P c → distance u b ≤ distance u c

def columnIndex (p : Fin (n+1)) (a : Bool × Fin (n+1)) : Index n := (a.1, a.2, p)

def feasible (P : Finset (MvPolynomial (Index n) ℝ)) (v : Fin (j+1) → HSpace n)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) (x : Fin m → ℝ)
    (t : Fin (j+1) → ℝ) (b : Index n → ℝ) (l : ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧ locus P b ∧ minimum P (query v t) b ∧
    ∀ i, x i = l * b (columnIndex p (a i))

theorem locus_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (b : Index n → MvPolynomial σ ℝ) :
    Presented (fun x => locus P (fun i => eval x (b i))) := by
  have one (f : MvPolynomial (Index n) ℝ) :
      Presented (fun z => eval z f = 0) :=
    (equal f 0).congr fun z => by rw [map_zero]
  exact preimage (all_finset P (fun f z => eval z f = 0) (fun f _ => one f)) b

private noncomputable def squared (u b : Index n → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := ∑ i, (u i - b i)^2

private theorem eval_squared (u b : Index n → MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (squared u b) = distance (fun i => eval x (u i)) (fun i => eval x (b i)) := by
  simp only [squared, distance, map_sum, map_pow, map_sub]

theorem minimum_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (u b : Index n → MvPolynomial σ ℝ) :
    Presented (fun x => minimum P (fun i => eval x (u i)) (fun i => eval x (b i))) := by
  let extend (f : MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ Index n) ℝ := rename Sum.inl f
  let c : Index n → MvPolynomial (σ ⊕ Index n) ℝ := fun i => X (.inr i)
  have ineq := W863PolynomialClosure.le (squared (extend ∘ u) (extend ∘ b))
    (squared (extend ∘ u) c)
  apply (forall_finiteCoordinates ((locus_presented P c).imp ineq)).congr
  intro x
  unfold minimum
  apply forall_congr'
  intro z
  simp only [eval_squared, extend, c, Function.comp_apply, eval_rename, eval_X, Sum.elim_inr,
    Function.comp_def, Sum.elim_inl]

theorem feasible_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (v : Fin (j+1) → HSpace n) (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1))
    (x : Fin m → MvPolynomial σ ℝ) (t : Fin (j+1) → MvPolynomial σ ℝ)
    (b : Index n → MvPolynomial σ ℝ) (l : MvPolynomial σ ℝ) :
    Presented (fun z => feasible P v p a (fun i => eval z (x i))
      (fun i => eval z (t i)) (fun i => eval z (b i)) (eval z l)) := by
  let u (h : Index n) : MvPolynomial σ ℝ := ∑ i, t i * C (realCoordinates (v i) h)
  have q (z : σ → ℝ) (h : Index n) : eval z (u h) = query v (fun i => eval z (t i)) h := by
    simp only [u, query, map_sum, map_mul, eval_C]
  have positive := all_finite _ (fun i => W863PolynomialClosure.le (0 : MvPolynomial σ ℝ) (t i))
  have total := equal (∑ i, t i) (1 : MvPolynomial σ ℝ)
  have scaled := all_finite _ (fun i => equal (x i) (l * b (columnIndex p (a i))))
  apply (conjunction positive (conjunction total (conjunction (locus_presented P b)
    (conjunction (minimum_presented P u b) scaled)))).congr
  intro z
  simp only [feasible, map_zero, map_sum, map_one, map_mul, q]

end W863NearestCoordinateFormula
