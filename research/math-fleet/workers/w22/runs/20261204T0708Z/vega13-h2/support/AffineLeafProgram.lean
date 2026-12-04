import FactorPullback
import AffineCapacity

/-! One proof shared by all concrete affine leaves. Factored tables and row
certificates are verified independently; arbitrary supplied tables cannot
change the graph energy. -/
namespace W22Vega13.AffineLeafProgram

open scoped BigOperators
open QuadraticCertificate AffineSelectors AffineEnergy FactorPullback AffineCapacity

def total {K : Type*} [Fintype K] {n : ℕ} (b D : K → ℕ) (Q : K → Quadratic n) :
    Quadratic n := sumMatrices Finset.univ (fun k => scale (b k) (fastMargin (D k) (Q k)))

theorem sound {K : Type*} [Fintype K] [Nonempty K] {n m : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R]
    (forms : Fin m → Linear n) (D b : K → ℕ) (A B Q : K → Quadratic n)
    (lo hi : K → Fin n → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n)) (d : ℕ) (den : Quadratic n)
    (hb : ∀ k, 0 < b k)
    (hrow : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hB : ∀ k i j, B k i j = neighborTable R (A k) i j)
    (hQ : ∀ k i j, Q k i j = contract (A k) (B k) i j)
    (hc : check (total b D Q) forms pt st d den = true)
    (x : Fin n → ℝ) (hs : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have row (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hrow k)
  apply half_of_integer_margins R x hs A D b (fun k => (row k).1) hb (fun k => (row k).2.1)
    (fun k => (row k).2.2)
  have h := check_sound (total b D Q) forms pt st d den x hx hf hd hc
  have he (k : K) := valid R (D k) (A k) (B k) (Q k) (hB k) (hQ k)
  simpa only [total, eval_sumMatrices, eval_scale, he] using h

#print axioms sound
end W22Vega13.AffineLeafProgram
