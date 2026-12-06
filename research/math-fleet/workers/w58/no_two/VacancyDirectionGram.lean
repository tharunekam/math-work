import NoTwoDegree

/-! The directional Gram entries are geometric face frequencies. -/

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.VacancyDirectionGram

open MathFleet.W58.NoTwoDegree

abbrev Vertex (n : ℕ) := Fin n → Bool

private def sgn (a : ℕ) : ℤ := 2 * (a : ℤ) - 1

def row {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i : Fin n) : ℤ :=
  sgn (edge H x i)

private def flags (a b c d : ℕ) : ℤ :=
  if a+b+c+d = 0 ∨ a+b+c+d = 4 then 1
  else if a = d ∧ b = c ∧ a ≠ b then -1 else 0

def faceGram {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℤ :=
  flags (edge H x i) (edge H x j) (edge H (flip x i) j) (edge H (flip x j) i)

private lemma four_flags (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    sgn a * sgn b + sgn a * sgn c + sgn d * sgn b + sgn d * sgn c =
      4 * flags a b c d := by
  have h₁ : a = 0 ∨ a = 1 := by omega
  have h₂ : b = 0 ∨ b = 1 := by omega
  have h₃ : c = 0 ∨ c = 1 := by omega
  have h₄ : d = 0 ∨ d = 1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> decide

def prod {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℤ :=
  row H x i * row H x j

theorem four_corners {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n)
    {i j : Fin n} (hne : i ≠ j) :
    prod H x i j + prod H (flip x i) i j + prod H (flip x j) i j +
      prod H (flip (flip x i) j) i j = 4 * faceGram H x i j := by
  simp only [prod, row, faceGram, edge_flip, edge_pair_flip H x hne]
  exact four_flags _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
    (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i)

private lemma sum_flip {n : ℕ} (f : Vertex n → ℤ) (i : Fin n) :
    (∑ x, f (NoTwoDegree.flip x i)) = ∑ x, f x := by
  let e : Equiv.Perm (Vertex n) :=
    { toFun := fun x => NoTwoDegree.flip x i
      invFun := fun x => NoTwoDegree.flip x i
      left_inv := fun x => flip_twice x i
      right_inv := fun x => flip_twice x i }
  exact Equiv.sum_comp e f

theorem pair_sum {n : ℕ} (H : SimpleGraph (Vertex n)) {i j : Fin n}
    (hne : i ≠ j) :
    (∑ x, row H x i * row H x j) = ∑ x, faceGram H x i j := by
  have h : 4 * (∑ x, prod H x i j) = 4 * (∑ x, faceGram H x i j) := by
    calc
      _ = ∑ x, (prod H x i j + prod H (flip x i) i j + prod H (flip x j) i j +
          prod H (flip (flip x i) j) i j) := by
        simp only [Finset.sum_add_distrib]
        rw [sum_flip (fun x => prod H x i j) i, sum_flip (fun x => prod H x i j) j,
          sum_flip (fun x => prod H (flip x j) i j) i, sum_flip (fun x => prod H x i j) j]
        ring
      _ = ∑ x, 4 * faceGram H x i j :=
        Finset.sum_congr rfl (fun x _ => four_corners H x hne)
      _ = _ := (Finset.mul_sum ..).symm
  change (∑ x, prod H x i j) = _
  omega

def pairMass {n : ℕ} (H : SimpleGraph (Vertex n)) (i j : Fin n) : ℤ :=
  if i = j then (Fintype.card (Vertex n) : ℤ) else ∑ x, faceGram H x i j

private theorem pair_mass_eq {n : ℕ} (H : SimpleGraph (Vertex n)) (i j : Fin n) :
    (∑ x, row H x i * row H x j) = pairMass H i j := by
  by_cases heq : i = j
  · subst j
    have hone (x : Vertex n) : row H x i * row H x i = 1 := by
      have hb := edge_le_one H x i
      have hz : edge H x i = 0 ∨ edge H x i = 1 := by omega
      rcases hz with hz | hz <;> norm_num [row, sgn, hz]
    simp [hone, pairMass]
  · simpa only [pairMass, if_neg heq] using pair_sum H heq

/-- Signed, unnormalized weighted Gram expansion on the whole cube. -/
theorem weighted_form {n : ℕ} (H : SimpleGraph (Vertex n)) (w : Fin n → ℤ) :
    (∑ x, (∑ i, w i * row H x i)^2) =
      ∑ i, ∑ j, (w i * w j) * pairMass H i j := by
  have expand (x : Vertex n) :
      (∑ i, w i * row H x i)^2 =
        ∑ i, ∑ j, (w i*w j) * (row H x i*row H x j) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pair_mass_eq H i j, Finset.mul_sum]

/-- A square-free off-diagonal entry is bounded above by its vacancy. -/
theorem gram_le_empty {n : ℕ} (H : SimpleGraph (Vertex n)) (hfree : ¬cycleGraph 4 ⊑ H)
    (x : Vertex n) {i j : Fin n} (hne : i ≠ j) :
    faceGram H x i j ≤ (if face H x i j = 0 then (1 : ℤ) else 0) := by
  have h := face_le_three H hfree x hne
  unfold face at h ⊢
  unfold faceGram flags
  split_ifs <;> omega

#print axioms four_corners
#print axioms pair_sum
#print axioms weighted_form
#print axioms gram_le_empty

end MathFleet.W58.VacancyDirectionGram
