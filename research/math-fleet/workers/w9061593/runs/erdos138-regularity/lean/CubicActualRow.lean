import CubicClipped
import CubicRowAggregation

namespace E138Regularity.Cubic

open Finset E138Regularity.Straightening E138Regularity.CubicFreezing

private theorem localPhase_norm (A B : ℝ) (j : ℕ) : ‖localPhase A B j‖=1 := by
  apply norm_ph (ph:=phase) (fun _ => rfl)

private theorem supported_sum {V : Type*} [AddCommMonoid V] (F : ℕ → V)
    {a c p M : ℤ} {L r W : ℕ} {t d : ℤ}
    (hp : 0 < p) (hM : M < p) (hr : 0 < r) (hW : 0 < W)
    (eqn : (r:ℤ)*c=t*p+d) (short : |d| * ((W:ℤ)+1) ≤ p)
    (off : ∀ j : ℕ, ¬ (1 ≤ (a+(j:ℤ)*c)%p ∧ (a+(j:ℤ)*c)%p ≤ M) → F j=0) :
    (∑ l ∈ labels L r W, ∑ u ∈ slotPositions a c p d M L r W l,
      F (gridPosition r W (slotCoords l u))) = ∑ j ∈ range L, F j := by
  rw [sum_slots F hp hM hr hW eqn short]
  apply sum_subset (filter_subset _ _)
  intro j hj h
  apply off
  simpa only [mem_filter,hj,true_and] using h

set_option maxHeartbeats 1600000 in
/-- Summing the exact geometrized fibers bounds the correlation and its
signed integer moment on the original, unclipped cyclic row. -/
theorem cyclic_row_bound {M L r W : ℕ} (χ : ℕ → Fin 2) {θ X η : ℝ}
    (hθ : 0 < θ) (half : θ ≤ 1/2) (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X)
    (noWindow : ¬ ∃ V : Window M, θ*X ≤ (V.len:ℝ) ∧
      density χ M+θ ≤ density (V.colour χ) V.len)
    {a c p t d : ℤ} (hd : d ≠ 0) (hp : 0 < p) (hM : (M:ℤ) < p)
    (A B : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hr : 0 < r) (hW : 0 < W) (rW : r ≤ W) (grid : L < (W+1)^2)
    (eqn : (r:ℤ)*c=t*p+d) (small : |d| * ((W:ℤ)+1) ≤ p)
    (hL : (1:ℝ) ≤ L) (hWreal : (W:ℝ) ≤ (L:ℝ)^(1/2:ℝ))
    (enough : 48 ≤ η*(L:ℝ)^(1/4:ℝ)) (pay : 64*θ ≤ η)
    (scale : 2/(η/8) ≤ X) (length : X ≤ (L:ℝ)^(1/(4*(2:ℝ)^64))) :
    let F := orbitDiscrepancy χ M a c p
    ‖∑ j ∈ range L, (F j:ℂ)*localPhase A B j‖ + ∑ j ∈ range L, F j ≤ 3*η*(L:ℝ)/4 := by
  classical
  intro F
  let S := labels L r W
  let pos := slotPositions a c p d M L r W
  let idx (l : SlotLabel) (j : ℕ) := gridPosition r W (slotCoords l j)
  let w (l : SlotLabel) := (pos l).card
  let Z (l : SlotLabel) := ∑ j ∈ pos l, (F (idx l j):ℂ)*localPhase A B (idx l j)
  let D (l : SlotLabel) := ∑ j ∈ pos l, F (idx l j)
  have absF (j : ℕ) : |F j| ≤ 1 := balanced_one_bound χ M _
  have crude (l : SlotLabel) : ‖Z l‖+D l ≤ 2*(w l:ℝ) := by
    have normBound : ‖Z l‖ ≤ (w l:ℝ) := calc
      _ ≤ ∑ j ∈ pos l, ‖(F (idx l j):ℂ)*localPhase A B (idx l j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ pos l, (1:ℝ) := sum_le_sum (fun j _ => by
        simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,localPhase_norm,mul_one]
          using absF (idx l j))
      _ = _ := by simp [w]
    have realBound : D l ≤ (w l:ℝ) := calc
      _ ≤ ∑ _j ∈ pos l, (1:ℝ) := sum_le_sum (fun j _ => (le_abs_self _).trans (absF (idx l j)))
      _ = _ := by simp [w]
    linarith
  have large (l : SlotLabel) (hl : (L:ℝ)^(1/4:ℝ) ≤ (w l:ℝ)) :
      ‖Z l‖+D l ≤ (8*θ+η/8)*(w l:ℝ) := by
    have expo : powerBudget 2 = (1:ℝ)/(2:ℝ)^64 := by norm_num [powerBudget,one_div]
    have len : X ≤ (w l:ℝ)^powerBudget 2 := by
      rw [expo]
      exact length.trans (large_cell_length (zero_le_one.trans hL) hl le_rfl)
    exact estimate_slot χ hθ half hX reserve noWindow hd hM eqn A B
      (by positivity) (by linarith : η/8 ≤ 1) l len scale
  have massBound : (∑ l ∈ S, (w l:ℝ)) ≤ (L:ℝ) := by
    have mass := sum_slots (fun _ => (1:ℝ)) (a:=a) (L:=L) hp hM hr hW eqn small
    simp only [sum_const,nsmul_eq_mul,mul_one] at mass
    apply (le_of_eq mass).trans
    exact_mod_cast (card_filter_le _ _).trans (card_range L).le
  have nSlots : (S.card:ℝ) ≤ 6*(W:ℝ)+6 := by exact_mod_cast labels_bound hW rW grid
  have est := aggregate_row S w Z D hL hWreal hη.le hθ.le enough pay nSlots massBound
    (fun l _ => crude l) (fun l _ h => large l h)
  have off (j : ℕ) (h : ¬(1 ≤ (a+(j:ℤ)*c)%p ∧ (a+(j:ℤ)*c)%p ≤ M)) : F j=0 := by
    have zero := Int.emod_nonneg (a+(j:ℤ)*c) hp.ne'
    have nz : ¬(1 ≤ ((a+(j:ℤ)*c)%p).toNat ∧ ((a+(j:ℤ)*c)%p).toNat ≤ M) := by omega
    exact if_neg nz
  have Zsum : (∑ l ∈ S, Z l) = ∑ j ∈ range L, (F j:ℂ)*localPhase A B j :=
    supported_sum (a:=a) (L:=L) (fun j : ℕ => (F j:ℂ)*localPhase A B j) hp hM hr hW eqn small
      (fun j hj => by rw [off j hj,Complex.ofReal_zero,zero_mul])
  have Dsum : (∑ l ∈ S, D l) = ∑ j ∈ range L, F j := supported_sum (a:=a) (L:=L) F hp hM hr hW eqn small off
  rwa [← Zsum,← Dsum]

end E138Regularity.Cubic
