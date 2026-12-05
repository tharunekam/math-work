import HermiteNodes
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! Polynomial coefficient interface for the four-node Hermite calculation. -/

namespace W91.HermitePolynomial

open Polynomial
open W91.HermiteNodes

variable {K : Type*} [Field K]

noncomputable def denominator : List K → K[X]
  | [] => 1
  | a::l => (1-C a*X)*denominator l

noncomputable def plusDen (l : List K) : K[X] :=
  (l.map (fun a => (1+C a*X : K[X]))).prod

theorem plusDen_eq (l : List K) : denominator (l.map Neg.neg) = plusDen l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (1-C (-a)*X)*denominator (l.map Neg.neg) = (1+C a*X)*plusDen l
    rw [ih,map_neg,neg_mul,sub_neg_eq_add]

private theorem recover_one (a : K) (P : K[X]) (n : ℕ) :
    P.coeff n = adjoin a (fun m => ((1-C a*X)*P).coeff m) n := by
  have heq : (1-C a*X)*P = P-(C a*P)*X := by ring
  induction n with
  | zero => simp [adjoin,heq]
  | succ n ih =>
    rw [adjoin,← ih,heq,coeff_sub,coeff_mul_X,coeff_C_mul]
    ring

private theorem adjoin_congr (a : K) (f g : ℕ → K) (n : ℕ)
    (h : ∀ m ≤ n, f m = g m) : adjoin a f n = adjoin a g n := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [adjoin,adjoin,h (n+1) le_rfl, ih (fun m hm => h m (by omega))]

theorem recover (l : List K) (P : K[X]) (n : ℕ)
    (h : ∀ m ≤ n, (P*denominator l).coeff m = (1 : K[X]).coeff m) :
    P.coeff n = homogeneous l n := by
  induction l generalizing P n with
  | nil =>
    simpa [denominator,homogeneous,coeff_one] using h n le_rfl
  | cons a l ih =>
    rw [recover_one a P n]
    apply adjoin_congr
    intro m hm
    apply ih
    intro k hk
    have hpoly : (1-C a*X)*P*denominator l = P*denominator (a::l) := by
      rw [denominator]
      ring
    rw [hpoly]
    exact h k (by omega)

private theorem adjoin_neg (a : K) (f : ℕ → K) (n : ℕ) :
    adjoin (-a) (fun k => (-1:K)^k*f k) n = (-1:K)^n*adjoin a f n := by
  induction n with
  | zero => simp [adjoin]
  | succ n ih =>
    rw [adjoin,adjoin,ih,pow_succ]
    ring

theorem homogeneous_neg (l : List K) (n : ℕ) :
    homogeneous (l.map Neg.neg) n = (-1:K)^n * homogeneous l n := by
  induction l generalizing n with
  | nil => cases n <;> simp [homogeneous]
  | cons a l ih =>
    change adjoin (-a) (homogeneous (l.map Neg.neg)) n = (-1:K)^n*adjoin a (homogeneous l) n
    rw [show homogeneous (l.map Neg.neg) = fun k => (-1:K)^k*homogeneous l k from funext ih]
    exact adjoin_neg a _ n

/-- Knowing the full shifted product through degree n recovers its coefficient. -/
theorem coeff_of_truncated_product (P : K[X]) (l : List K) (n : ℕ)
    (h : X^(n+1) ∣ P*plusDen l - 1) :
    P.coeff n = (-1:K)^n * homogeneous l n := by
  rw [← homogeneous_neg]
  apply recover
  intro m hm
  rw [plusDen_eq]
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using
    (X_pow_dvd_iff.mp h m (by omega)))

/-- Two completed direction cycles match the constant polynomial below degree n+2. -/
theorem coeff_of_cycle_square (P : K[X]) (l : List K) (n : ℕ) (c : K)
    (h : P*plusDen l = (1-C c*X^(n+2))^2) :
    P.coeff n = (-1:K)^n * homogeneous l n := by
  apply coeff_of_truncated_product
  refine ⟨-(C c)*X*(2-C c*X^(n+2)), ?_⟩
  rw [h,show (X:K[X])^(n+2) = X^(n+1)*X by rw [pow_succ]]
  ring

end W91.HermitePolynomial
