import CanonicalPhases

/-!
An adjustable finite A-process from the discrete Cauchy–Schwarz inequality
already present in @carterleffen's canonical proof. The weighted and uniform forms
share the same correlation matrix and may be applied successively.
-/

namespace Fleet687.ClassicalPairs
open Finset

private def shiftEntry (W : ℕ → ℝ) (r s : ℕ) : ℝ :=
  if s<r then W (r-s) else if r<s then W (s-r) else 0

private theorem finite_A_rows (φ : ℕ → ℝ) {P a b H : ℕ}
    (hH : 0 < H) (hHP : H ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P)
    (W : ℕ → ℝ) (K : ℝ)
    (corr : ∀ h, 0 < h → h < H →
      ‖∑ n ∈ Icc a (b-h), É.æ (φ (n+h)-φ n)‖ ≤ W h)
    (rows : ∀ r, r<H → ∑ s ∈ range H, shiftEntry W r s ≤ K) :
    ‖∑ n ∈ Icc a b, É.æ (φ n)‖^2 ≤
      2*(P:ℝ)*(2*(P:ℝ)/(H:ℝ)+K/H) := by
  let z := fun n : ℕ ↦ if a ≤ n ∧ n ≤ b then É.æ (φ n) else 0
  have supp (n : ℕ) (hn : n<a ∨ b<n) : z n=0 := by
    simp only [z, if_neg (show ¬(a ≤ n ∧ n ≤ b) by omega)]
  have eqsum : ∑ n ∈ Icc a b, É.æ (φ n) = ∑ n ∈ Icc a b, z n := by
    exact sum_congr rfl fun n hn ↦ by simp [z, mem_Icc.mp hn]
  let C := fun r s : ℕ ↦ ∑ m ∈ Icc (a+1-H) b,
    z (m+r)*(starRingEnd ℂ) (z (m+s))
  have pos (r s : ℕ) (hs : s<r) (hr : r<H) :
      C r s = ∑ n ∈ Icc a (b-(r-s)), É.æ (φ (n+(r-s))-φ n) := by
    let h := r-s
    have reindex : C r s = ∑ m ∈ Icc (a+1-H) b,
        (fun n ↦ z (n+h)*(starRingEnd ℂ) (z n)) (m+s) := by
      refine sum_congr rfl fun m _ ↦ ?_
      simp only
      rw [show m+s+h=m+r by dsimp [h]; omega]
    rw [reindex, É.yx (fun n ↦ z (n+h)*(starRingEnd ℂ) (z n)) (hHP.trans ha)
      (by omega) (fun n hn ↦ by simp [supp n hn])]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · intro n hn
      simp only [mem_sdiff, mem_Icc] at hn
      rw [supp (n+h) (by dsimp [h]; omega), zero_mul]
    · intro n hn
      simp only [mem_Icc] at hn
      simp only [z]
      rw [if_pos (by dsimp [h]; omega), if_pos (by omega), ← É.Θ, ← É.Ř]
      dsimp [h]
      ring_nf
  have symmetry (r s : ℕ) : C r s = (starRingEnd ℂ) (C s r) := by
    simp only [C, map_sum, map_mul, Complex.conj_conj]
    exact sum_congr rfl fun m _ ↦ mul_comm _ _
  have diagonal (r : ℕ) (hr : r<H) : ‖C r r‖ ≤ 2*(P:ℝ) := by
    have eq : C r r = ∑ n ∈ Icc a b, (fun n ↦ z n*(starRingEnd ℂ) (z n)) n := by
      rw [← É.yx (fun n ↦ z n*(starRingEnd ℂ) (z n)) (hHP.trans ha) hr
        (fun n hn ↦ by simp [supp n hn])]
    have card : ((Icc a b).card:ℝ) ≤ 2*(P:ℝ) := by
      exact_mod_cast (show (Icc a b).card ≤ 2*P by rw [Nat.card_Icc]; omega)
    rw [eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc a b, (1:ℝ) := sum_le_sum fun n hn ↦ by
        simp [z, mem_Icc.mp hn, norm_mul, É.Η]
      _ = ((Icc a b).card:ℝ) := by simp
      _ ≤ _ := card
  have entries (r : ℕ) (hr : r<H) (s : ℕ) (hs : s<H) :
      ‖C r s‖ ≤ (if s=r then (2*(P:ℝ)) else 0)+shiftEntry W r s := by
    rcases lt_trichotomy s r with hp | he | hp
    · simp only [if_neg hp.ne, zero_add, shiftEntry, if_pos hp, pos r s hp hr]
      exact corr (r-s) (by omega) (by omega)
    · subst s
      simpa [shiftEntry] using diagonal r hr
    · rw [if_neg hp.ne', zero_add, symmetry, Complex.norm_conj, pos s r hp hs]
      simpa [shiftEntry,hp,hp.not_gt] using corr (s-r) (by omega) (by omega)
  have row (r : ℕ) (hr : r<H) : ∑ s ∈ range H, ‖C r s‖ ≤ 2*(P:ℝ)+K := by
    refine (sum_le_sum (fun s hs ↦ entries r hr s (mem_range.mp hs))).trans ?_
    rw [sum_add_distrib, Finset.sum_ite_eq' (range H) r, if_pos (mem_range.mpr hr)]
    exact add_le_add_left (rows r hr) _
  have total : ∑ r ∈ range H, ∑ s ∈ range H, ‖C r s‖ ≤ (H:ℝ)*(2*(P:ℝ)+K) := by
    refine (sum_le_sum (fun r hr ↦ row r (mem_range.mp hr))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have span : ((b+H-a:ℕ):ℝ) ≤ 2*(P:ℝ) := by
    exact_mod_cast (show b+H-a ≤ 2*P by omega)
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have result := É.arq z (hHP.trans ha) supp
  rw [← eqsum] at result
  have upper : (H:ℝ)^2 * ‖∑ n ∈ Icc a b, É.æ (φ n)‖^2 ≤
      2*(P:ℝ)*(H*(2*(P:ℝ)+K)) := result.trans
    (mul_le_mul span total (sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ norm_nonneg (C r s))
      (by positivity))
  have factor : 2*(P:ℝ)*(H*(2*(P:ℝ)+K)) =
      (H:ℝ)^2*(2*(P:ℝ)*(2*(P:ℝ)/H+K/H)) := by field_simp [hh.ne'] <;> ring
  rw [factor] at upper
  exact le_of_mul_le_mul_left upper (by positivity)

theorem finite_A_of_correlations (φ : ℕ → ℝ) {P a b H : ℕ}
    (hH : 0 < H) (hHP : H ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P)
    {J : ℝ} (hJ : 0 ≤ J)
    (corr : ∀ h, 0 < h → h < H →
      ‖∑ n ∈ Icc a (b-h), É.æ (φ (n+h)-φ n)‖ ≤ J) :
    ‖∑ n ∈ Icc a b, É.æ (φ n)‖^2 ≤
      2*(P:ℝ)*(2*(P:ℝ)/(H:ℝ)+J) := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have rows (r : ℕ) (_ : r<H) : ∑ s ∈ range H, shiftEntry (fun _ ↦ J) r s ≤ (H:ℝ)*J := by
    calc
      _ ≤ ∑ _s ∈ range H, J := sum_le_sum fun s _ ↦ by
        unfold shiftEntry
        split_ifs <;> first | exact le_rfl | exact hJ
      _ = _ := by simp [nsmul_eq_mul]
  have raw := finite_A_rows φ hH hHP ha hb (fun _ ↦ J) ((H:ℝ)*J) corr rows
  have cancel : (H:ℝ)*J/H = J := by field_simp [hh.ne']
  simpa only [cancel] using raw

private theorem weighted_row (W : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ W n)
    {r H : ℕ} (hr : r<H) : ∑ s ∈ range H, shiftEntry W r s ≤ 2*∑ h ∈ Ico 1 H, W h := by
  let L := (range H).filter (fun s ↦ s<r)
  let R := (range H).filter (fun s ↦ r<s)
  have part (S : Finset ℕ) (g : ℕ → ℕ)
      (inside : ∀ s ∈ S, g s ∈ Ico 1 H)
      (inj : ∀ s ∈ S, ∀ t ∈ S, g s=g t → s=t) :
      ∑ s ∈ S, W (g s) ≤ ∑ h ∈ Ico 1 H, W h := by
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro h hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact inside s hs
    · exact fun h _ _ ↦ nonneg h
  have left := part L (fun s ↦ r-s)
    (fun s hs ↦ by simp only [L,mem_filter,mem_range] at hs; simp only [mem_Ico]; omega)
    (fun s hs t ht e ↦ by simp only [L,mem_filter,mem_range] at hs ht; omega)
  have right := part R (fun s ↦ s-r)
    (fun s hs ↦ by simp only [R,mem_filter,mem_range] at hs; simp only [mem_Ico]; omega)
    (fun s hs t ht e ↦ by simp only [R,mem_filter,mem_range] at hs ht; omega)
  have split : ∑ s ∈ range H, shiftEntry W r s = (∑ s ∈ L, W (r-s))+(∑ s ∈ R, W (s-r)) := by
    dsimp only [L,R]
    rw [sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rcases lt_trichotomy s r with h | h | h
    · simp [shiftEntry,h,h.not_gt]
    · simp [shiftEntry,h]
    · simp [shiftEntry,h,h.not_gt]
  rw [split]
  linarith

theorem finite_A_weighted (φ : ℕ → ℝ) {P a b H : ℕ}
    (hH : 0 < H) (hHP : H ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P)
    (W : ℕ → ℝ) (nonneg : ∀ h, 0 ≤ W h)
    (corr : ∀ h, 0 < h → h < H →
      ‖∑ n ∈ Icc a (b-h), É.æ (φ (n+h)-φ n)‖ ≤ W h) :
    ‖∑ n ∈ Icc a b, É.æ (φ n)‖^2 ≤ 2*(P:ℝ)*(2*(P:ℝ)/(H:ℝ)+(2*∑ h ∈ Ico 1 H, W h)/H) :=
  finite_A_rows φ hH hHP ha hb W _ corr (fun _ hr ↦ weighted_row W nonneg hr)

#print axioms finite_A_weighted
#print axioms finite_A_of_correlations
end Fleet687.ClassicalPairs
