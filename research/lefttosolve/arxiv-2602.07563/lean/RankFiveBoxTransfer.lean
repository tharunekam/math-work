import RankFiveBoxArithmetic

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBoxTransfer

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxSeparator

/-- Pair a tensor with independent weights in its three coordinates. -/
def pair {k : ℕ} (f : Dim → Dim → Fin k → ℤ)
    (x y : Dim → ℂ) (w : Fin k → ℂ) : ℂ :=
  ∑ i, x i * ∑ j, y j * ∑ t, w t * (f i j t : ℂ)

def pull {k : ℕ} (m : Block) (x : Fin k → ℂ) (i : Dim) : ℂ :=
  ∑ p, x p * (entry m p i : ℂ)

private theorem swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) (f : ι → κ → ℂ) :
    (∑ i, x i * ∑ j, y j * f i j) =
      ∑ j, y j * ∑ i, x i * f i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (m : ι → κ → ℂ) (a : κ → ℂ) :
    (∑ i, x i * ∑ j, m i j * a j) = ∑ j, (∑ i, x i * m i j) * a j := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]

theorem z_pull (c : Source) (W : Block) (x y : Dim → ℂ) (w : Spec → ℂ) :
    pair (shiftW W c) x y w = pair c x y (pull W w) := by
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [shiftW, Int.cast_sum, Int.cast_mul, pull]
  apply transpose

theorem y_pull (c : Source) (Y : Block) (x y w : Dim → ℂ) :
    pair (shiftY Y c) x y w = pair c x (pull Y y) w := by
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [shiftY, Int.cast_sum, Int.cast_mul, pull]
  calc
    _ = ∑ q, y q * ∑ j, (entry Y q j : ℂ) * ∑ k, w k * (c i j k : ℂ) := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      exact swap w (fun j => (entry Y q j : ℂ)) (fun k j => (c i j k : ℂ))
    _ = _ := transpose _ _ _

theorem x_pull (c : Source) (X : Block) (x y w : Dim → ℂ) :
    pair (shiftX X c) x y w = pair c (pull X x) y w := by
  simp only [pair, shiftX, Int.cast_sum, Int.cast_mul, pull]
  calc
    _ = ∑ p, x p * ∑ j, y j * ∑ i, (entry X p i : ℂ) * ∑ k, w k * (c i j k : ℂ) := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact swap w (fun i => (entry X p i : ℂ)) (fun k i => (c i j k : ℂ))
    _ = ∑ p, x p * ∑ i, (entry X p i : ℂ) * ∑ j, y j * ∑ k, w k * (c i j k : ℂ) := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      apply swap
    _ = _ := transpose _ _ _

theorem transform (c : Source) (X Y W : Block) (x y : Dim → ℂ) (w : Spec → ℂ) :
    pair (shiftW W (shiftY Y (shiftX X c))) x y w =
      pair c (pull X x) (pull Y y) (pull W w) := by
  rw [z_pull, y_pull, x_pull]

private theorem mass_ofFn {n : ℕ} (f : Fin n → ℤ) :
    mass (List.ofFn f) = ∑ i, |f i| := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [List.ofFn_succ, mass, Fin.sum_univ_succ, ih]

private theorem strong_row (c : Spec → ℤ) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (hg : mass (List.ofFn (fun t : Fin 21 => c t.succ)) < c 0) :
    0 < (∑ t, w^t.val * (c t : ℂ)).re := by
  rw [mass_ofFn] at hg
  have hgr : (∑ i : Fin 21, |(c i.succ : ℝ)|) < (c 0 : ℝ) := by exact_mod_cast hg
  let T : ℂ := ∑ i : Fin 21, w^i.succ.val * (c i.succ : ℂ)
  have hbound : ‖T‖ ≤ ∑ i : Fin 21, |(c i.succ : ℝ)| := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, norm_pow]
    have hnorm : ‖(c i.succ : ℂ)‖ = |(c i.succ : ℝ)| := by
      simpa using (Complex.norm_real (c i.succ : ℝ)).trans (Real.norm_eq_abs _)
    rw [hnorm]
    apply mul_le_of_le_one_left (abs_nonneg _)
    simpa using pow_le_pow_left₀ (norm_nonneg w) hw i.succ.val
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm T).trans hbound)).1
  rw [Fin.sum_univ_succ]
  change 0 < (w ^ 0 * (c 0 : ℂ) + T).re
  simp only [pow_zero, one_mul, Complex.add_re, Complex.intCast_re]
  linarith

/-- The arithmetic certificate is sufficient for strict separation of a closed
disk, for any pair of nonnegative dimension weights supported somewhere. -/
theorem concrete_ne_zero {c : Source} {X Y W : Block}
    (h : accepted (shiftW W (shiftY Y (shiftX X c))))
    (x y : Dim → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxp : ∃ i, 0 < x i) (hyp : ∃ j, 0 < y j) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    pair c (pull X (fun i => (x i : ℂ))) (pull Y (fun j => (y j : ℂ)))
      (pull W (fun t : Spec => w^t.val)) ≠ 0 := by
  rw [← transform]
  let f := shiftW W (shiftY Y (shiftX X c))
  have hrow (i j : Dim) : 0 < (∑ t : Spec, w^t.val * (f i j t : ℂ)).re :=
    strong_row _ _ hw (h i j)
  have hmid (i : Dim) : 0 < ∑ j, y j * (∑ t : Spec, w^t.val * (f i j t : ℂ)).re := by
    apply Finset.sum_pos' (fun j _ => mul_nonneg (hy j) (hrow i j).le)
    obtain ⟨j,hj⟩ := hyp
    exact ⟨j, Finset.mem_univ _, mul_pos hj (hrow i j)⟩
  intro he
  have hr := congrArg Complex.re he
  simp only [pair, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hr
  have htotal : 0 < ∑ i, x i * ∑ j, y j * (∑ t : Spec, w^t.val * (f i j t : ℂ)).re := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hx i) (hmid i).le)
    obtain ⟨i,hi⟩ := hxp
    exact ⟨i, Finset.mem_univ _, mul_pos hi (hmid i)⟩
  exact (ne_of_gt htotal) hr

end WastlundRankFiveBoxTransfer
