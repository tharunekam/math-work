import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MobiusAlignment

noncomputable section

open scoped BigOperators

def affineObstruction {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R :=
  ((n : R) * (∑ i, y i * x i) - (∑ i, y i) * (∑ i, x i)) *
    ((n : R) * (∑ i, x i ^ 3) - (∑ i, x i) * (∑ i, x i ^ 2)) -
  ((n : R) * (∑ i, y i * x i ^ 2) - (∑ i, y i) * (∑ i, x i ^ 2)) *
    ((n : R) * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2)

theorem map_affineObstruction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (x y : Fin n → R) :
    f (affineObstruction x y) =
      affineObstruction (fun i => f (x i)) (fun i => f (y i)) := by
  simp [affineObstruction, map_sum]

def affineFactor (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  affineObstruction (fun i : Fin n => MvPolynomial.X (Sum.inl i))
    (fun i : Fin n => MvPolynomial.X (Sum.inr i))

@[simp] theorem eval_affineFactor {n : ℕ} (x y : Fin n → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (affineFactor n) = affineObstruction x y := by
  simp [affineFactor, map_affineObstruction]

theorem affineFactor_ne_zero {n : ℕ} (hn : 4 ≤ n) : affineFactor n ≠ 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have h : n = k + 4 := by omega
  clear hk
  subst n
  let x : Fin (k+4) → ℝ := Fin.cons 1 (Fin.cons (-1) (fun _ => 0))
  let y : Fin (k+4) → ℝ := Fin.cons 1 (Fin.cons 1 (fun _ => 0))
  intro hz
  have he := eval_affineFactor x y
  rw [hz, map_zero] at he
  simp [affineObstruction, x, y, Fin.sum_univ_succ] at he
  rcases he with he | he <;> linarith [Nat.cast_nonneg (α := ℝ) k]

end
end MobiusAlignment
