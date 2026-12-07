import NoTwoDegree

/-! Symmetric pair projection and the actual cube face-vacancy covariance.
The arbitrary finite symmetric-array projection is the algebra used at each
Walsh support in vacancy_symmetric_walsh_budget.md. -/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.VacancySymmetricBudget

def potential {α : Type*} (a : α → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else a i + a j

theorem potential_symm {α : Type*} (a : α → ℝ) (i j : α) :
    potential a i j = potential a j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [potential, h, Ne.symm h, add_comm]

/-- Pairing a symmetric array with an additive pair potential depends only
on the row sums. -/
theorem symmetric_pairing {α : Type*} [Fintype α]
    (A : α → α → ℝ) (a : α → ℝ)
    (hsymm : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j * (a i + a j)) =
      2 * ∑ i, a i * (∑ j, A i j) := by
  have hl : (∑ i, ∑ j, A i j * a i) =
      ∑ i, a i * (∑ j, A i j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hr : (∑ i, ∑ j, A i j * a j) =
      ∑ i, a i * (∑ j, A i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsymm j i, mul_comm]
  calc
    _ = (∑ i, ∑ j, A i j * a i) + (∑ i, ∑ j, A i j * a j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hl, hr]; ring

/-- The zero-diagonal potential is orthogonal to every symmetric
zero-diagonal array with zero row sums. -/
theorem residual_orthogonal {α : Type*} [Fintype α]
    (R : α → α → ℝ) (a : α → ℝ)
    (hsymm : ∀ i j, R i j = R j i)
    (hdiag : ∀ i, R i i = 0)
    (hrow : ∀ i, (∑ j, R i j) = 0) :
    (∑ i, ∑ j, R i j * potential a i j) = 0 := by
  have hterm (i j : α) : R i j * potential a i j = R i j * (a i + a j) := by
    by_cases h : i = j
    · subst j
      simp [potential, hdiag]
    · simp [potential, h]
  calc
    _ = ∑ i, ∑ j, R i j * (a i + a j) := by simp only [hterm]
    _ = 2 * ∑ i, a i * (∑ j, R i j) := symmetric_pairing R a hsymm
    _ = 0 := by simp [hrow]

/-- The exact Pythagorean decomposition when the additive pair potential
has the prescribed row sums. -/
theorem projection_identity {α : Type*} [Fintype α]
    (A : α → α → ℝ) (a : α → ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, (∑ j, A i j) = ∑ j, potential a i j) :
    (∑ i, ∑ j, (A i j)^2) =
      (∑ i, ∑ j, (potential a i j)^2) +
      (∑ i, ∑ j, (A i j - potential a i j)^2) := by
  let R : α → α → ℝ := fun i j => A i j - potential a i j
  have hrs (i j : α) : R i j = R j i := by
    dsimp [R]
    rw [hsymm i j, potential_symm a i j]
  have hrd (i : α) : R i i = 0 := by simp [R, potential, hdiag]
  have hrr (i : α) : (∑ j, R i j) = 0 := by
    simp only [R, Finset.sum_sub_distrib, hrow i, sub_self]
  have hc := residual_orthogonal R a hrs hrd hrr
  have hp (i j : α) : (A i j)^2 =
      (potential a i j)^2 + (R i j)^2 + 2 * (R i j * potential a i j) := by
    dsimp [R]
    ring
  calc
    _ = ∑ i, ∑ j, ((potential a i j)^2 + (R i j)^2 +
          2 * (R i j * potential a i j)) := by simp only [hp]
    _ = (∑ i, ∑ j, (potential a i j)^2) + (∑ i, ∑ j, (R i j)^2) +
          2 * (∑ i, ∑ j, R i j * potential a i j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hc, mul_zero, add_zero]

theorem potential_row {α : Type*} [Fintype α] (a : α → ℝ) (i : α) :
    (∑ j, potential a i j) =
      ((Fintype.card α : ℝ) - 2) * a i + ∑ j, a j := by
  have ht (j : α) : potential a i j = a i + a j - (if j = i then 2*a i else 0) := by
    by_cases h : j = i
    · subst j
      simp [potential]; ring
    · simp [potential, h, Ne.symm h]
  simp [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, nsmul_eq_mul]; ring

def rowPotential {α : Type*} [Fintype α] (r : α → ℝ) (i : α) : ℝ :=
  r i / ((Fintype.card α : ℝ) - 2) -
    (∑ j, r j) / (2 * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))

theorem rowPotential_rows {α : Type*} [Fintype α] (r : α → ℝ)
    (hcard : 3 ≤ Fintype.card α) (i : α) :
    (∑ j, potential (rowPotential r) i j) = r i := by
  have hsize : (3 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have h1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card α : ℝ) - 2 ≠ 0 := by linarith
  have hs : (∑ j, rowPotential r j) =
      (∑ j, r j) / ((Fintype.card α : ℝ) - 2) -
        (Fintype.card α : ℝ) *
          ((∑ j, r j) / (2 * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 2))) := by
    simp only [rowPotential, Finset.sum_sub_distrib]
    rw [← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [potential_row, hs]
  unfold rowPotential
  field_simp [h1, h2]
  ring

/-- The explicit least-energy pair potential gives the orthogonal
decomposition for every symmetric zero-diagonal finite array. -/
theorem least_energy_decomposition {α : Type*} [Fintype α]
    (A : α → α → ℝ) (hcard : 3 ≤ Fintype.card α)
    (hsymm : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0) :
    let a := rowPotential (fun i => ∑ j, A i j)
    (∑ i, ∑ j, (A i j)^2) =
      (∑ i, ∑ j, (potential a i j)^2) +
      (∑ i, ∑ j, (A i j - potential a i j)^2) := by
  dsimp only
  apply projection_identity _ _ hsymm hdiag
  intro i
  exact (rowPotential_rows (fun k => ∑ j, A k j) hcard i).symm

/-- Centering two disjoint finite flags gives their exact negative covariance. -/
theorem centered_disjoint_covariance {α : Type*} [Fintype α]
    (a b : α → ℝ) (u v : ℝ)
    (ha : (∑ x, a x) = (Fintype.card α : ℝ) * u)
    (hb : (∑ x, b x) = (Fintype.card α : ℝ) * v)
    (hab : ∀ x, a x * b x = 0) :
    (∑ x, (a x - u) * (b x - v)) = -((Fintype.card α : ℝ) * u * v) := by
  have hp (x : α) : (a x - u) * (b x - v) =
      u*v - u*b x - a x*v := by
    nlinarith only [hab x]
  calc
    _ = ∑ x, (u*v - u*b x - a x*v) := Finset.sum_congr rfl (fun x _ => hp x)
    _ = (Fintype.card α : ℝ)*(u*v) - u*(∑ x, b x) - (∑ x, a x)*v := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ = _ := by rw [ha, hb]; ring

open NoTwoDegree

abbrev Vertex (n : ℕ) := Fin n → Bool

def emptyFlag {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ face H x i j = 0 then 1 else 0

def faceMean {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℝ :=
  if i = j then 0 else (face H x i j : ℝ) / 4

theorem empty_times_face {n : ℕ} (H : SimpleGraph (Vertex n))
    (x : Vertex n) (i j : Fin n) :
    emptyFlag H x i j * faceMean H x i j = 0 := by
  by_cases h : i ≠ j ∧ face H x i j = 0
  · simp [emptyFlag, faceMean, h]
  · simp [emptyFlag, h]

private theorem sum_flip {n : ℕ} (f : Vertex n → ℝ) (i : Fin n) :
    (∑ x, f (NoTwoDegree.flip x i)) = ∑ x, f x := by
  let e : Equiv.Perm (Vertex n) :=
    { toFun := fun x => NoTwoDegree.flip x i
      invFun := fun x => NoTwoDegree.flip x i
      left_inv := fun x => flip_twice x i
      right_inv := fun x => flip_twice x i }
  exact Equiv.sum_comp e f

theorem face_mean_sum {n : ℕ} (H : SimpleGraph (Vertex n)) {i j : Fin n} (hne : i ≠ j) :
    (∑ x, faceMean H x i j) =
      ((∑ x, (edge H x i : ℝ)) + (∑ x, (edge H x j : ℝ))) / 2 := by
  simp only [faceMean, if_neg hne, face, Nat.cast_add]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib]
  rw [sum_flip (fun x => (edge H x j : ℝ)) i, sum_flip (fun x => (edge H x i : ℝ)) j]
  ring

/-- Physical-space dual covariance bound on the actual geometric face
occupancies, with no square-freeness hypothesis. The pair mean is the
average of the two directional edge means by face_mean_sum. -/
theorem actual_pair_cauchy {n : ℕ} (H : SimpleGraph (Vertex n))
    (i j : Fin n) (q u : ℝ)
    (hq : (∑ x, emptyFlag H x i j) = (Fintype.card (Vertex n) : ℝ)*q)
    (hu : (∑ x, faceMean H x i j) = (Fintype.card (Vertex n) : ℝ)*u) :
    ((Fintype.card (Vertex n) : ℝ)*q*u)^2 ≤
      (∑ x, (emptyFlag H x i j-q)^2) *
      (∑ x, (faceMean H x i j-u)^2) := by
  have hc := centered_disjoint_covariance
    (fun x => emptyFlag H x i j) (fun x => faceMean H x i j) q u hq hu
    (fun x => empty_times_face H x i j)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Vertex n))
    (fun x => emptyFlag H x i j - q) (fun x => faceMean H x i j - u)
  rw [hc, neg_sq] at hs
  exact hs

#print axioms symmetric_pairing
#print axioms residual_orthogonal
#print axioms projection_identity
#print axioms potential_row
#print axioms rowPotential_rows
#print axioms least_energy_decomposition
#print axioms centered_disjoint_covariance
#print axioms empty_times_face
#print axioms face_mean_sum
#print axioms actual_pair_cauchy

end MathFleet.W58.VacancySymmetricBudget
