import NoTwoDegree

/-! Changes in transverse flags along missing cube edges. -/

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.MissingStepVariation

open MathFleet.W58.NoTwoDegree

abbrev Vertex (n : ℕ) := Fin n → Bool

private def changeBit (a b c : ℕ) : ℕ := if a = 0 ∧ b ≠ c then 1 else 0

private def exceptional (a b c d : ℕ) : ℕ :=
  if a+b+c+d = 1 ∨ (a ≠ d ∧ b ≠ c) then 1 else 0

def changed {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℕ :=
  changeBit (edge H x i) (edge H x j) (edge H (flip x i) j)

def bad {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n) (i j : Fin n) : ℕ :=
  exceptional (edge H x i) (edge H x j) (edge H (flip x i) j) (edge H (flip x j) i)

private lemma four_tests (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    changeBit a b c + changeBit d b c + changeBit b a d + changeBit c a d =
      2 * exceptional a b c d := by
  have h₁ : a = 0 ∨ a = 1 := by omega
  have h₂ : b = 0 ∨ b = 1 := by omega
  have h₃ : c = 0 ∨ c = 1 := by omega
  have h₄ : d = 0 ∨ d = 1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> decide

theorem four_sides {n : ℕ} (H : SimpleGraph (Vertex n)) (x : Vertex n)
    {i j : Fin n} (hne : i ≠ j) :
    changed H x i j + changed H (flip x j) i j +
      changed H x j i + changed H (flip x i) j i = 2 * bad H x i j := by
  simp only [changed, bad, edge_flip, edge_pair_flip H x hne, edge_pair_flip H x hne.symm]
  exact four_tests _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
    (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i)

private lemma sum_flip {n : ℕ} (f : Vertex n → ℕ) (i : Fin n) :
    (∑ x, f (NoTwoDegree.flip x i)) = ∑ x, f x := by
  let e : Equiv.Perm (Vertex n) :=
    { toFun := fun x => NoTwoDegree.flip x i
      invFun := fun x => NoTwoDegree.flip x i
      left_inv := fun x => flip_twice x i
      right_inv := fun x => flip_twice x i }
  exact Equiv.sum_comp e f

/-- Summed over an ordered pair and its reverse, missing-step changes count
the singleton and adjacent-two square events with their actual multiplicity. -/
theorem pair_sum {n : ℕ} (H : SimpleGraph (Vertex n)) {i j : Fin n} (hne : i ≠ j) :
    (∑ x, (changed H x i j + changed H x j i)) = ∑ x, bad H x i j := by
  have h : 2 * (∑ x, (changed H x i j + changed H x j i)) =
      2 * (∑ x, bad H x i j) := by
    calc
      _ = ∑ x, (changed H x i j + changed H (flip x j) i j +
          changed H x j i + changed H (flip x i) j i) := by
        simp only [Finset.sum_add_distrib]
        rw [sum_flip (fun x => changed H x i j) j, sum_flip (fun x => changed H x j i) i]
        omega
      _ = ∑ x, 2 * bad H x i j := Finset.sum_congr rfl (fun x _ => four_sides H x hne)
      _ = _ := (Finset.mul_sum ..).symm
  omega

#print axioms four_sides
#print axioms pair_sum

end MathFleet.W58.MissingStepVariation
