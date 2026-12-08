import Mathlib

namespace E138Regularity.Higher

/-- Compose one inherited positive ordinary refinement with its original
cyclic step. The new step has the actual positive product as its field
representative, and the original drift constant survives unchanged. -/
theorem nested_original_physical_step {p C W r L : ℕ} [NeZero p]
    (q : ZMod p) (nz : q ≠ 0) (twice : 2 ≤ C) (rp : 0 < r) (lp : 0 < L)
    (fits : r*L ≤ W) (original : C*(q.val*W) ≤ p) :
    let next := q*(r : ZMod p)
    next ≠ 0 ∧ next.val=q.val*r ∧ C*(next.val*L) ≤ p := by
  intro next
  have qpos : 0 < q.val := Nat.pos_of_ne_zero (fun h => nz (by
    rw [← ZMod.natCast_zmod_val q, h, Nat.cast_zero]))
  have pos : 0 < q.val*r := Nat.mul_pos qpos rp
  have small : q.val*r ≤ q.val*W := by
    apply Nat.mul_le_mul_left
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r lp : r ≤ r*L).trans fits
  have margin := (Nat.mul_le_mul twice small).trans original
  have short : q.val*r < p := by omega
  have repr : next=((q.val*r : ℕ) : ZMod p) := by simp [next]
  have value : next.val=q.val*r := by rw [repr,ZMod.val_natCast_of_lt short]
  refine ⟨fun zero => ?_,value,?_⟩
  · rw [zero,ZMod.val_zero] at value
    omega
  · rw [value,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_left q.val fits)).trans original

/-- All points of a child rectangle share the product physical step.
This is an equality on the original frequency tuple itself, simultaneous
in every axis and independent of the genuine marked subset. -/
theorem nested_original_coordinates {G I : Type*} [AddCommGroup G] (a : I → G)
    (q : G) (s : I → ℕ) (r : ℕ) (j : I → ℕ) :
    (fun i => a i+(s i+r*j i) • q) =
      (fun i => (a i+s i • q)+j i • (r • q)) := by
  funext i
  rw [add_nsmul, Nat.mul_comm r (j i), mul_nsmul]
  exact (add_assoc (a i) ((s i) • q) ((j i) • (r • q))).symm

end E138Regularity.Higher
