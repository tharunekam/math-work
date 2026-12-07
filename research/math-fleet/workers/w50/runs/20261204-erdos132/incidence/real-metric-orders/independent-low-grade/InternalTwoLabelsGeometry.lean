import InternalTwoLabels
import PlanarGram
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.InternalTwoLabels

open Erdos132.PlanarGram

private theorem integral_gram (p q r s : Plane) {a b c d e f : Bool}
    (ab : sqDist p q=(level a:ℝ)) (ac : sqDist p r=(level b:ℝ))
    (ad : sqDist p s=(level c:ℝ)) (bc : sqDist q r=(level d:ℝ))
    (bd : sqDist q s=(level e:ℝ)) (cd : sqDist r s=(level f:ℝ)) :
    gram a b c d e f=0 := by
  have h := gram_eq_zero p q r s
  rw [ab,ac,ad,bc,bd,cd] at h
  unfold gramPolynomial at h
  unfold gram
  exact_mod_cast h

theorem no_five (p : Fin 5 → Plane)
    (pal : ∀ i j, i≠j → sqDist (p i) (p j)=1 ∨ sqDist (p i) (p j)=3) : False := by
  classical
  let code (i j : Fin 5) := decide (sqDist (p i) (p j)=3)
  have eval (i j : Fin 5) (ne : i≠j) :
      sqDist (p i) (p j)=(level (code i j):ℝ) := by
    rcases pal i j ne with h|h <;> norm_num [code,h,level]
  have G (i j k l : Fin 5) (ij : i<j) (jk : j<k) (kl : k<l) :
      gram (code i j) (code i k) (code i l)
        (code j k) (code j l) (code k l)=0 :=
    integral_gram (p i) (p j) (p k) (p l)
      (eval i j (ne_of_lt ij)) (eval i k (ne_of_lt (ij.trans jk)))
      (eval i l (ne_of_lt ((ij.trans jk).trans kl)))
      (eval j k (ne_of_lt jk)) (eval j l (ne_of_lt (jk.trans kl))) (eval k l (ne_of_lt kl))
  exact no_five_patterns _ _ _ _ _ _ _ _ _ _
    (G 0 1 2 3 (by decide) (by decide) (by decide))
    (G 0 1 2 4 (by decide) (by decide) (by decide))
    (G 0 1 3 4 (by decide) (by decide) (by decide))
    (G 0 2 3 4 (by decide) (by decide) (by decide))
    (G 1 2 3 4 (by decide) (by decide) (by decide))

theorem card_le_four (A : Finset Plane)
    (pal : ∀ x∈A, ∀ y∈A, x≠y → sqDist x y=1 ∨ sqDist x y=3) : A.card≤4 := by
  classical
  by_contra bad
  have many : Fintype.card (Fin 5) ≤ A.card := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨p,hp⟩ := Function.Embedding.exists_of_card_le_finset many
  apply no_five p
  intro i j ne
  exact pal (p i) (hp ⟨i,rfl⟩) (p j) (hp ⟨j,rfl⟩) (fun eq => ne (p.injective eq))

#print axioms no_five
#print axioms card_le_four
end Erdos132.InternalTwoLabels
