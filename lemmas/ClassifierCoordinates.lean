import ClassifierFiberMoments
import ClassifierSplit

/-! # The matching coordinates lead to the incidence block obstruction.
Session sess-20261210-0059-a615. -/
namespace Cage70.Fiber
open Matrix Finset
open Cage70.ComponentObstruction (N R inc split_impossible)
abbrev Side := Fin 14 ⊕ Fin 21
abbrev Label := Side ≃ V

def coord (p l : Label) (B : Mat) : N := of fun i j => (B (p i) (l j) : ZMod 5)

lemma coord_mul (p l r : Label) (B C : Mat) :
    coord p l B * coord l r C = coord p r (B * C) := by
  ext i j
  simp only [coord, Matrix.mul_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
  exact Equiv.sum_comp l (fun t : V => (B (p i) t : ZMod 5) * (C t (r j) : ZMod 5))

lemma coord_col (p l : Label) (B : Mat) : ComponentObstruction.col (coord p l B) = coord p p (adj B) := by
  have t : (coord p l B)ᵀ = coord l p Bᵀ := rfl
  rw [ComponentObstruction.col, t, coord_mul]
  ext i j
  simp only [coord, adj, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Int.cast_sub]
  by_cases e : i = j
  · subst j
    norm_num [nsmul_eq_mul]
  · simp [e, p.injective.ne e]

theorem cross_coord {B D E : Mat} (h : Frame B D E) (p l : Label)
    (sep : ∀ i j, D (p (.inl i)) (p (.inr j)) = 0) (i : Fin 14) (j : Fin 21) :
    (ComponentObstruction.col (coord p l B) ^ 2) (.inl i) (.inr j) = 1 := by
  rw [coord_col, pow_two, coord_mul, ← pow_two, h.square]
  have neq : p (.inl i) ≠ p (.inr j) := p.injective.ne (by simp)
  simp only [coord, allOne, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, sep, if_neg neq]
  norm_num

def upper (p l : Label) (B : Mat) : R :=
  of fun i j => (B (p (.inl i)) (l (.inr j)) : ZMod 5)

theorem upper_regular {B D E : Mat} (h : Frame B D E) (p l : Label)
    (zero : ∀ i j, B (p (.inl i)) (l (.inl j)) = 0)
    (ident : ∀ i j, B (p (.inr i)) (l (.inr j)) = if i = j then 1 else 0) :
    ComponentObstruction.Regular (upper p l B) := by
  constructor
  · intro i j
    rcases h.binary (p (.inl i)) (l (.inr j)) with e|e <;> simp [upper, e]
  · intro i
    have e := (Equiv.sum_comp l (fun x => B (p (.inl i)) x)).trans (h.rows _)
    rw [Fintype.sum_sum_type] at e
    simp only [zero, sum_const_zero, zero_add] at e
    simp [upper, ← Int.cast_sum, e]
  · intro j
    have e := (Equiv.sum_comp p (fun x => B x (l (.inr j)))).trans (h.cols _)
    rw [Fintype.sum_sum_type] at e
    simp [ident] at e
    have q : ∑ i, B (p (.inl i)) (l (.inr j)) = 2 := by omega
    simp [upper, ← Int.cast_sum, q]

theorem coordinates_impossible {B D E : Mat} (h : Frame B D E) (ht : Frame Bᵀ E D)
    (p l : Label) (zero : ∀ i j, B (p (.inl i)) (l (.inl j)) = 0)
    (ident : ∀ i j, B (p (.inr i)) (l (.inr j)) = if i = j then 1 else 0)
    (sepP : ∀ i j, D (p (.inl i)) (p (.inr j)) = 0)
    (sepL : ∀ i j, E (l (.inl i)) (l (.inr j)) = 0) : False := by
  have hz (i j : Fin 14) : Bᵀ (l (.inl i)) (p (.inl j)) = 0 := zero j i
  have he (i j : Fin 21) : Bᵀ (l (.inr i)) (p (.inr j)) = if i = j then 1 else 0 := by
    rw [Matrix.transpose_apply, ident]
    by_cases e : i = j
    · subst j; simp
    · rw [if_neg e, if_neg (Ne.symm e)]
  have e : inc (upper p l B) (upper l p Bᵀ) = coord p l B := by
    ext (i | i) (j | j) <;> simp [inc, upper, coord, Matrix.one_apply, zero, ident]
  apply split_impossible (upper_regular h p l zero ident) (upper_regular ht l p hz he)
  · rw [e]
    exact cross_coord h p l sepP
  · rw [e]
    exact cross_coord ht l p sepL

end Cage70.Fiber
#print axioms Cage70.Fiber.coordinates_impossible
