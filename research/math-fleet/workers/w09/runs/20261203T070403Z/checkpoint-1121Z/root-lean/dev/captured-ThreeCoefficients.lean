import CoefficientKernel
import TopKernel
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace MO121687.ThreeCoefficients
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.Full

abbrev P3 := MvPolynomial (Fin 3) ℚ

noncomputable def index (k j l : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))

@[simp] theorem index_zero (k j l : ℕ) : index k j l 0 = k := by simp [index]
@[simp] theorem index_one (k j l : ℕ) : index k j l 1 = j := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (0:Fin 2).succ = j
  rw [Finsupp.cons_succ,Finsupp.cons_zero]
@[simp] theorem index_two (k j l : ℕ) : index k j l 2 = l := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (1:Fin 2).succ = l
  rw [Finsupp.cons_succ]
  change (Finsupp.cons j (Finsupp.cons l 0)) (0:Fin 1).succ = l
  rw [Finsupp.cons_succ,Finsupp.cons_zero]

theorem index_eq (m : Fin 3 →₀ ℕ) : index (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i <;> simp

theorem degree_eq (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]

theorem homogeneous_tower (n : ℕ) (e : Fin n → ℕ) :
    (tower n e).IsHomogeneous (∑ i,e i) := by
  induction n with
  | zero => simpa [tower] using (isHomogeneous_one (σ:=Fin 0) (R:=ℚ))
  | succ n ih =>
    have hs : (sumVars (n+1)).IsHomogeneous 1 :=
      IsHomogeneous.sum univ _ 1 (fun i _ => isHomogeneous_X ℚ i)
    simpa [tower,Fin.sum_univ_succ] using
      (hs.pow (e 0)).mul ((ih (fun i => e i.succ)).rename_isHomogeneous (f:=Fin.succ))

theorem tower_three (a b c : ℕ) :
    tower 3 ![c,b,a] =
      (X (0:Fin 3)+X 1+X 2)^c * (X 1+X 2)^b * X 2^a := by
  simp [tower,sumVars,Fin.sum_univ_succ,map_sum,map_pow,mul_assoc,add_assoc]

/-- The triangular coefficient formula, including infeasible first and second
gap exponents, uses only two binomial values. -/
theorem coeff_tower_three (a b c : ℕ) (m : Fin 3 →₀ ℕ)
    (ht : m 0+m 1+m 2 = a+b+c) :
    (tower 3 ![c,b,a]).coeff m =
      (c.choose (m 0):ℚ) * ((c-m 0+b).choose (m 1):ℚ) := by
  have h := coefficient_correct 3 0 ![c,b,a] m
  simp only [pow_zero,one_mul] at h
  rw [h]
  by_cases hk : m 0 ≤ c
  · by_cases hj : m 1 ≤ c-m 0+b
    · have hr : c-m 0+b-m 1+a = m 2 := by omega
      simp [coefficient,Finsupp.tail_apply,hr,Nat.cast_mul]
    · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
      simp [coefficient,Finsupp.tail_apply,hz]
  · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    simp [coefficient,Finsupp.tail_apply,hz]

private theorem multinomial_three (m : Fin 3 →₀ ℕ) :
    m.multinomial = (m 0+m 1+m 2).choose (m 0) * (m 1+m 2).choose (m 1) := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ m.support)]
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [hu,Nat.multinomial_insert (by decide),Nat.binomial_eq_choose (by decide)]
  simp [add_assoc]

noncomputable def linear (a b c : ℚ) : P3 := C a*X 0+C b*X 1+C c*X 2

/-- Coefficients of a homogeneous weighted sum in the same gap order. -/
theorem coeff_linear (a b c : ℚ) (r : ℕ) (m : Fin 3 →₀ ℕ)
    (ht : m 0+m 1+m 2=r) :
    ((linear a b c)^r).coeff m =
      ((r.choose (m 0) * (r-m 0).choose (m 1):ℕ):ℚ) *
        a^(m 0)*b^(m 1)*c^(m 2) := by
  have hl : linear a b c = ∑ i : Fin 3, (![a,b,c] i) • X i := by
    simp [linear,Fin.sum_univ_three,smul_eq_C_mul]
  have hsum : m.sum (fun _ k => k) = r := by
    rw [m.sum_fintype (fun _ k => k) (by simp),Fin.sum_univ_three]
    omega
  rw [hl,coeff_linearCombination_X_pow_of_fintype,if_pos hsum,multinomial_three,
    m.prod_fintype (fun i k => (![a,b,c] i)^k) (by simp),Fin.prod_univ_three]
  have hj : r-m 0=m 1+m 2 := by omega
  rw [hj]
  simp [←ht,mul_assoc]

theorem homogeneous_linear (a b c : ℚ) (r : ℕ) :
    ((linear a b c)^r).IsHomogeneous r := by
  simpa only [linear,one_mul] using
    (((isHomogeneous_C_mul_X a (0:Fin 3)).add
      (isHomogeneous_C_mul_X b (1:Fin 3))).add
      (isHomogeneous_C_mul_X c (2:Fin 3))).pow r

/-- A homogeneous three-variable polynomial needs only the triangular list
of coefficients checked by the executable endpoint verifier. -/
theorem positive_of_triangle {p : P3} {r : ℕ} (hp : p.IsHomogeneous r)
    (h : ∀ k ≤ r, ∀ j ≤ r-k, 0 ≤ p.coeff (index k j (r-k-j))) : Positive p := by
  intro m
  by_cases hm : m.degree=r
  · have ht : m 0+m 1+m 2=r := by rwa [degree_eq] at hm
    have hk : m 0 ≤ r := by omega
    have hj : m 1 ≤ r-m 0 := by omega
    have hl : r-m 0-m 1=m 2 := by omega
    have H := h (m 0) hk (m 1) hj
    simpa [hl,index_eq] using H
  · rw [hp.coeff_eq_zero hm]

#print axioms coeff_tower_three
#print axioms coeff_linear
#print axioms positive_of_triangle
end MO121687.ThreeCoefficients
