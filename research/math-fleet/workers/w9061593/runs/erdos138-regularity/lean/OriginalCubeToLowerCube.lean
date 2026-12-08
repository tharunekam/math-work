import GenuineRealCubeOrderDrop

open Finset
open scoped BigOperators
open OMA.FiniteFourierCubes

namespace E138Regularity.RealOrderDrop

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual normalized average of products over all vertices of a true cube. -/
noncomputable def actualCube (f : G → ℝ) (n : ℕ) : ℝ :=
  𝔼 x : G, 𝔼 t : Fin n → G, multiDerivative f t x

private theorem split_derivative (n : ℕ) (f : G → ℝ) (v x : G) (t : Fin n → G) :
    multiDerivative f (Fin.cons v t) x =
      multiDerivative f t (x+v) * multiDerivative f t x := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type,Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F,multiDerivative,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    if_true,if_false,Bool.false_eq_true,zero_add,add_assoc]

private theorem shifted_mean_square (g : G → ℝ) :
    (𝔼 v : G, 𝔼 x : G, g (x+v) * g x) = (𝔼 x : G, g x)^2 := by
  rw [Finset.expect_comm]
  calc
    _ = 𝔼 x : G, (𝔼 v : G, g v) * g x := by
      apply Finset.expect_congr rfl
      intro x _
      rw [← Finset.expect_mul]
      have shift : (𝔼 v : G, g (x+v)) = 𝔼 v : G, g v :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      rw [shift]
    _ = _ := by rw [← Finset.mul_expect,pow_two]

/-- Removing the final genuine direction is a difference-coordinate bijection. -/
theorem successor_is_section_square (f : G → ℝ) (n : ℕ) :
    actualCube f (n+1) = 𝔼 t : Fin n → G, (𝔼 x : G, multiDerivative f t x)^2 := by
  classical
  unfold actualCube
  calc
    _ = 𝔼 t : Fin (n+1) → G, 𝔼 x : G, multiDerivative f t x := Finset.expect_comm _ _ _
    _ = 𝔼 p : G × (Fin n → G), 𝔼 x : G, multiDerivative f (Fin.cons p.1 p.2) x :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = 𝔼 v : G, 𝔼 t : Fin n → G, 𝔼 x : G,
        multiDerivative f t (x+v) * multiDerivative f t x := by
      rw [expect_pair]
      simp_rw [split_derivative]
    _ = 𝔼 t : Fin n → G, 𝔼 v : G, 𝔼 x : G,
        multiDerivative f t (x+v) * multiDerivative f t x := Finset.expect_comm _ _ _
    _ = _ := Finset.expect_congr rfl fun t _ => shifted_mean_square (multiDerivative f t)

/-- Pointwise squaring commutes with the true product of every derivative section. -/
theorem square_section (f : G → ℝ) {n : ℕ} (t : Fin n → G) (x : G) :
    multiDerivative (fun y => (f y)^2) t x = (multiDerivative f t x)^2 := by
  unfold multiDerivative
  rw [Finset.prod_pow]

/-- Genuine cube order reduction without a frequency-selection assumption. Both terms on
the right are full cube averages of the original f or its pointwise square. -/
theorem genuine_all_degree_half_drop {p : ℕ} [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    (n : ℕ) (f : ZMod p → ℝ) (bounded : ∀ x, |f x| ≤ 1) :
    2 * actualCube f (n+2) ≤ actualCube (fun x => (f x)^2) (n+1) + actualCube f (n+1) := by
  have input := genuine_all_degree_section_drop odd n f
  change 2 * actualCube f (n+2) ≤ _ at input
  rw [successor_is_section_square,successor_is_section_square, ← Finset.expect_add_distrib]
  apply input.trans
  apply Finset.expect_le_expect
  intro t _
  simp_rw [square_section]
  apply add_le_add_left
  let D := multiDerivative f t
  let y := 𝔼 x : ZMod p, D x
  have lo : -1 ≤ y := by
    have b := Finset.expect_le_expect (s := (Finset.univ : Finset (ZMod p)))
      (fun x _ => (abs_le.mp (derivative_bound f bounded t x)).1)
    simpa only [Fintype.expect_const,y,D] using b
  have hi : y ≤ 1 := by
    have b := Finset.expect_le_expect (s := (Finset.univ : Finset (ZMod p)))
      (fun x _ => (abs_le.mp (derivative_bound f bounded t x)).2)
    simpa only [Fintype.expect_const,y,D] using b
  change y^4 ≤ y^2
  have s2 : y^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ y+1 by linarith only [lo])]
  have times := mul_le_mul_of_nonneg_right s2 (sq_nonneg y)
  nlinarith only [times]

end E138Regularity.RealOrderDrop
