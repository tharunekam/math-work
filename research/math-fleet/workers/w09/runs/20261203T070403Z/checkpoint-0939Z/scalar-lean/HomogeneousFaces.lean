import ScalarBase
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The two homogeneous bivariate specializations over the rationals

The variable with index zero is the increment u. The variable with index
one is the common base z. Both orientations of the exceptional input are
included, with every monomial of every degree.
-/

namespace MO121687.Scalar

open MvPolynomial

/-- Specialized form of the original power minus product on one input P
and m identical inputs Q. The two arguments may themselves be polynomials. -/
noncomputable def rationalFace {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (P Q : A) : A :=
  (algebraMap ℚ A (1/((m:ℚ)+1))*(P^(m+1)+algebraMap ℚ A (m:ℚ)*Q^(m+1)))^(2*m) -
  algebraMap ℚ A (1/2:ℚ)*(P^(2*m)+Q^(2*m)) *
    (algebraMap ℚ A (1/2:ℚ)*(P^2*Q^(2*(m-1))+Q^(2*m)))^m

private theorem map_rationalFace (m : ℕ) (P Q : Polynomial ℚ) :
    (rationalFace m P Q).map (Rat.castHom ℝ) =
      oneExceptional m (P.map (Rat.castHom ℝ)) (Q.map (Rat.castHom ℝ)) := by
  simp [rationalFace,oneExceptional]

private theorem rational_normalized_coeff {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    0 ≤ (rationalFace m (Polynomial.X+1 : Polynomial ℚ) 1).coeff k ∧
    0 ≤ (rationalFace m 1 (Polynomial.X+1 : Polynomial ℚ)).coeff k := by
  obtain ⟨hh,hl⟩ := oneExceptional_coeff_nonneg hm k
  have f := map_rationalFace m (Polynomial.X+1) 1
  have g := map_rationalFace m 1 (Polynomial.X+1)
  simp only [Polynomial.map_add,Polynomial.map_X,Polynomial.map_one] at f g
  rw [← f, Polynomial.coeff_map] at hh
  rw [← g, Polynomial.coeff_map] at hl
  change 0 ≤ (((rationalFace m (Polynomial.X+1 : Polynomial ℚ) 1).coeff k : ℚ) : ℝ) at hh
  change 0 ≤ (((rationalFace m 1 (Polynomial.X+1 : Polynomial ℚ)).coeff k : ℚ) : ℝ) at hl
  exact ⟨by exact_mod_cast hh, by exact_mod_cast hl⟩

private theorem face_homogeneous {m : ℕ} (hm : 1 ≤ m)
    {P Q : MvPolynomial (Fin 2) ℚ} (hp : P.IsHomogeneous 1) (hq : Q.IsHomogeneous 1) :
    (rationalFace m P Q).IsHomogeneous ((m+1)*(2*m)) := by
  have hp' (j : ℕ) : (P^j).IsHomogeneous j := by simpa only [one_mul] using hp.pow j
  have hq' (j : ℕ) : (Q^j).IsHomogeneous j := by simpa only [one_mul] using hq.pow j
  have hmixed : (P^2*Q^(2*(m-1))).IsHomogeneous (2*m) := by
    convert (hp' 2).mul (hq' (2*(m-1))) using 1
    omega
  have hleft := (((hp' (m+1)).add ((hq' (m+1)).C_mul (m:ℚ))).C_mul (1/((m:ℚ)+1))).pow (2*m)
  have hfirst := ((hp' (2*m)).add (hq' (2*m))).C_mul (1/2:ℚ)
  have hrest := ((hmixed.add (hq' (2*m))).C_mul (1/2:ℚ)).pow m
  have hright := hfirst.mul hrest
  rw [show 2*m+(2*m)*m = (m+1)*(2*m) by ring] at hright
  exact hleft.sub hright

private theorem dehom_eval (m : ℕ) (P Q : MvPolynomial (Fin 2) ℚ) :
    aeval ![Polynomial.X, (1:Polynomial ℚ)] (rationalFace m P Q) =
    rationalFace m (aeval ![Polynomial.X, (1:Polynomial ℚ)] P)
      (aeval ![Polynomial.X, (1:Polynomial ℚ)] Q) := by
  simp [rationalFace]

/-- All rational coefficients are nonnegative after setting one input to z+u
and all remaining inputs to z, or one input to z and all remaining inputs
to z+u, for every n=m+1≥4. -/
theorem both_homogeneous_faces {m : ℕ} (hm : 3 ≤ m) (d : Fin 2 →₀ ℕ) :
    0 ≤ (rationalFace m (X 0+X 1 : MvPolynomial (Fin 2) ℚ) (X 1)).coeff d ∧
    0 ≤ (rationalFace m (X 1) (X 0+X 1 : MvPolynomial (Fin 2) ℚ)).coeff d := by
  have hx := isHomogeneous_X ℚ (0 : Fin 2)
  have hz := isHomogeneous_X ℚ (1 : Fin 2)
  have hh := face_homogeneous (m := m) (by omega) (hx.add hz) hz
  have hl := face_homogeneous (m := m) (by omega) hz (hx.add hz)
  have eh : (rationalFace m (Polynomial.X+1 : Polynomial ℚ) 1).homogenize ((m+1)*(2*m)) =
      rationalFace m (X 0+X 1 : MvPolynomial (Fin 2) ℚ) (X 1) :=
    Polynomial.homogenize_eq_of_isHomogeneous hh (by rw [dehom_eval]; simp)
  have el : (rationalFace m 1 (Polynomial.X+1 : Polynomial ℚ)).homogenize ((m+1)*(2*m)) =
      rationalFace m (X 1) (X 0+X 1 : MvPolynomial (Fin 2) ℚ) :=
    Polynomial.homogenize_eq_of_isHomogeneous hl (by rw [dehom_eval]; simp)
  rw [← eh,← el, Polynomial.coeff_homogenize,Polynomial.coeff_homogenize]
  split
  · exact rational_normalized_coeff hm _
  · exact ⟨le_refl _,le_refl _⟩

/-- The power-minus-product expression with all n=m+1 inputs indexed
explicitly. Products over the other n-1 coordinates are represented by erase. -/
noncomputable def indexedExpression {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (x : Fin (m+1) → A) : A :=
  (algebraMap ℚ A (1/((m:ℚ)+1))*(∑ i, (x i)^(m+1)))^(2*m) -
  ∏ i, algebraMap ℚ A (1/2:ℚ)*((x i)^(2*m)+(∏ j ∈ Finset.univ.erase i, x j)^2)

private theorem prod_exception {A : Type*} [CommMonoid A] {m : ℕ}
    (s : Finset (Fin (m+1))) (P Q : A) :
    (∏ j ∈ s, if j=0 then P else Q) =
      if 0 ∈ s then P*Q^(s.card-1) else Q^s.card := by
  by_cases h : 0 ∈ s
  · rw [if_pos h,← Finset.mul_prod_erase s (fun j => if j=0 then P else Q) h,if_pos rfl]
    congr 1
    calc
      _ = ∏ _j ∈ s.erase 0, Q := Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      _ = _ := by simp [Finset.card_erase_of_mem h]
  · rw [if_neg h]
    calc
      _ = ∏ _j ∈ s, Q := Finset.prod_congr rfl fun j hj => if_neg (fun e : j=0 => h (e ▸ hj))
      _ = _ := by simp

theorem indexed_single_coordinate {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (P Q : A) :
    indexedExpression m (fun j => if j=0 then P else Q) = rationalFace m P Q := by
  unfold indexedExpression rationalFace
  simp_rw [prod_exception]
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp [Finset.card_erase_of_mem, nsmul_eq_mul,mul_pow, Ne.symm (Fin.succ_ne_zero _),← pow_mul]
  ring

/-- The homogeneous face result stated on the indexed sum and product,
for both choices of which value occurs once. -/
theorem indexed_face_coeff_nonneg {m : ℕ} (hm : 3 ≤ m) (d : Fin 2 →₀ ℕ) :
    0 ≤ (indexedExpression m (fun i => if i=0 then
      (X 0+X 1 : MvPolynomial (Fin 2) ℚ) else X 1)).coeff d ∧
    0 ≤ (indexedExpression m (fun i => if i=0 then
      (X 1 : MvPolynomial (Fin 2) ℚ) else X 0+X 1)).coeff d := by
  rw [indexed_single_coordinate,indexed_single_coordinate]
  exact both_homogeneous_faces hm d

#print axioms both_homogeneous_faces
#print axioms indexed_single_coordinate
#print axioms indexed_face_coeff_nonneg
end MO121687.Scalar
