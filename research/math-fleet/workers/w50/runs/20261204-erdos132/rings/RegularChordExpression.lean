import RegularChordPolynomial
import PolygonPolynomial

namespace Erdos132.RegularChordExpression

open Erdos132.PolygonPolynomial (Expr)
open Erdos132.RegularCyclotomicCosine (zeta theta coefficient atRoot evaluate_coefficient)
open Erdos132.RegularChordOrder (angle sqChord)
open Erdos132.RegularFoldWeights (foldExponent folded_exponent_eq)
open Erdos132.RegularChordPolynomial (homogeneous_square normalized_internal folded_exponent_le)

/-- This is the literal expression constructor used by the residue witness rows. -/
def doubledCosine (n e : ℕ) : Expr := .add (.power e) (.power (2*n-e))

def internalTerm (n e : ℕ) : Expr := .sub (.lit 2) (doubledCosine n e)

theorem expression_polynomial (n e : ℕ) : (doubledCosine n e).poly = coefficient n e := rfl

theorem expression_value {K : Type*} [CommRing K] (w : K) (n e : ℕ) :
    (doubledCosine n e).value w = w^e+w^(2*n-e) := rfl

theorem expression_at_root (n e : ℕ) :
    (doubledCosine n e).value (zeta n) = atRoot n (coefficient n e) := by
  simp [expression_value,atRoot,coefficient]

theorem cross_term {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k<n) (r s : ℝ) :
    ((sqChord n p r s k : ℝ):ℂ) = (r:ℂ)^2+(s:ℂ)^2-
      (r:ℂ)*(s:ℂ)*(doubledCosine n (foldExponent n p k)).value (zeta n) := by
  rw [homogeneous_square hn hp hk,expression_at_root]
  ring

theorem internal_term {n k : ℕ} (hn : 2 ≤ n) (hk : k<n) :
    ((sqChord n 0 1 1 k : ℝ):ℂ) = (internalTerm n (foldExponent n 0 k)).value (zeta n) := by
  rw [normalized_internal hn hk]
  change _ = (2:ℂ)-(doubledCosine n (foldExponent n 0 k)).value (zeta n)
  rw [expression_at_root]

/-- A smaller polygon of order m dividing n uses the very same primitive
2n-th root after multiplying the folded exponent by n/m. -/
theorem theta_divisor {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) (e : ℕ) :
    theta m e = theta n ((n/m)*e) := by
  have eqR : ((n/m:ℕ):ℝ)*(m:ℝ) = (n:ℝ) := by exact_mod_cast Nat.div_mul_cancel hmn
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold theta
  apply (div_eq_div_iff hmR hnR).mpr
  push_cast
  rw [←eqR]
  ring

theorem divisor_coefficient {m n p k : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hmn : m ∣ n)
    (hp : p ≤ 1) (hk : k<m) :
    (doubledCosine n ((n/m)*foldExponent m p k)).value (zeta n) =
      ((2*Real.cos (angle m p k) : ℝ):ℂ) := by
  have bound : (n/m)*foldExponent m p k ≤ n := by
    calc
      _ ≤ (n/m)*m := Nat.mul_le_mul_left _ (folded_exponent_le hp hk)
      _ = n := Nat.div_mul_cancel hmn
  rw [expression_at_root,evaluate_coefficient (n := n) (e := (n/m)*foldExponent m p k) hn (by omega),
    ←theta_divisor (by omega : 0<m) hn hmn,folded_exponent_eq hp hk]
  change ((2*Real.cos (angle m p (min k (m-(k+p)))) : ℝ):ℂ) = _
  rw [(Erdos132.RegularChordOrder.folded_cosine hm hp hk).2]

theorem inner_term_at_outer_root {m n k : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hmn : m ∣ n)
    (hk : k<m) :
    ((sqChord m 0 1 1 k : ℝ):ℂ) =
      (internalTerm n ((n/m)*foldExponent m 0 k)).value (zeta n) := by
  change _ = (2:ℂ)-(doubledCosine n ((n/m)*foldExponent m 0 k)).value (zeta n)
  rw [divisor_coefficient (p := 0) hm hn hmn (by decide) hk]
  unfold sqChord
  push_cast
  ring

end Erdos132.RegularChordExpression

#print axioms Erdos132.RegularChordExpression.expression_polynomial
#print axioms Erdos132.RegularChordExpression.expression_value
#print axioms Erdos132.RegularChordExpression.expression_at_root
#print axioms Erdos132.RegularChordExpression.cross_term
#print axioms Erdos132.RegularChordExpression.internal_term
#print axioms Erdos132.RegularChordExpression.theta_divisor
#print axioms Erdos132.RegularChordExpression.divisor_coefficient
#print axioms Erdos132.RegularChordExpression.inner_term_at_outer_root
