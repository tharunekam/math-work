import Mathlib

/-! # Choosing a good edge with low total missing degree -/

namespace W872StabilityAveraging

variable {α : Type*}

/-- At the sparse-defect threshold a distinct compatible pair exists. -/
theorem exists_good_of_sparse {B : Finset α} (bad : α → α → Prop) [DecidableRel bad]
    (hirr : ∀ x, ¬ bad x x) (hm : 2 < B.card)
    (hsmall : ((∑ v ∈ B, (B.filter (bad v)).card : ℕ) : ℝ) / 2 ≤
      ((B.card : ℝ) - 2) ^ 2 / 8) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ bad x y := by
  classical
  by_contra hnone
  have hrow (x : α) (hx : x ∈ B) : (B.filter (bad x)).card + 1 = B.card := by
    have eq : B.filter (bad x) = B.erase x := by
      ext y
      constructor
      · intro h
        obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp h
        exact Finset.mem_erase.mpr ⟨fun he => hirr x (he ▸ hxy), hy⟩
      · intro h
        obtain ⟨hne, hy⟩ := Finset.mem_erase.mp h
        refine Finset.mem_filter.mpr ⟨hy, ?_⟩
        by_contra hbad
        exact hnone ⟨x, hx, y, hy, Ne.symm hne, hbad⟩
    rw [eq]
    exact Finset.card_erase_add_one hx
  have hnat : (∑ v ∈ B, (B.filter (bad v)).card) + B.card = B.card * B.card := by
    calc
      _ = ∑ v ∈ B, ((B.filter (bad v)).card + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ _v ∈ B, B.card := Finset.sum_congr rfl hrow
      _ = _ := by simp
  have hreal : ((∑ v ∈ B, (B.filter (bad v)).card : ℕ) : ℝ) + (B.card : ℝ) =
      (B.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hnat
  have hm' : (2 : ℝ) < B.card := by exact_mod_cast hm
  have hprod := mul_pos (sub_pos.mpr hm') (show (0 : ℝ) < B.card + 2 by positivity)
  nlinarith only [hsmall, hreal, hprod]

/-- The sum of missing degrees counts each unordered missing pair twice. -/
theorem exists_good_edge {B : Finset α} (bad : α → α → Prop) [DecidableRel bad]
    (hsym : ∀ x y, bad x y ↔ bad y x) (hirr : ∀ x, ¬ bad x x)
    (hex : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ bad x y) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ bad x y ∧
      B.card * ((B.filter (bad x)).card + (B.filter (bad y)).card) ≤
        2 * ∑ v ∈ B, (B.filter (bad v)).card := by
  classical
  let d (x : α) := (B.filter (bad x)).card
  let S := ∑ x ∈ B, d x
  let a : ℝ := (S : ℝ) / (B.card : ℝ)
  let good (x y : α) : Prop := x ≠ y ∧ ¬ bad x y
  obtain ⟨p, hp, q, hq, hpq⟩ := hex
  have hmNat := Finset.card_pos.mpr (show B.Nonempty from ⟨p, hp⟩)
  have hm : (0 : ℝ) < B.card := by exact_mod_cast hmNat
  have ha : (B.card : ℝ) * a = S := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hm)]
  have hsum : (S : ℝ) = ∑ x ∈ B, (d x : ℝ) := by simp [S]
  have hcenter : (∑ x ∈ B, ((d x : ℝ) - a)) = 0 := by
    rw [Finset.sum_sub_distrib, ← hsum, Finset.sum_const, nsmul_eq_mul]
    linarith only [ha]
  have symm_good (x y : α) : good x y ↔ good y x := by
    dsimp only [good]
    rw [ne_comm, hsym x y]
  have hdeg (x : α) (hx : x ∈ B) :
      ((B.filter (good x)).card : ℝ) = (B.card : ℝ) - 1 - (d x : ℝ) := by
    have hsub : B.filter (bad x) ⊆ B := Finset.filter_subset _ _
    have hx' : x ∈ B \ B.filter (bad x) := by simp [hx, hirr x]
    have heq : B.filter (good x) = (B \ B.filter (bad x)).erase x := by
      ext y
      simp only [Finset.mem_filter, good, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro ⟨hy, hne, hbad⟩
        exact ⟨Ne.symm hne, hy, fun h => hbad h.2⟩
      · rintro ⟨hne, hy, hbad⟩
        exact ⟨hy, Ne.symm hne, fun h => hbad ⟨hy, h⟩⟩
    have hcard := Finset.card_erase_add_one hx'
    rw [← heq, Finset.card_sdiff_of_subset hsub] at hcard
    have hbound := Finset.card_le_card hsub
    have hint : (B.filter (good x)).card + 1 + d x = B.card := by
      dsimp only [d]; omega
    have hreal : ((B.filter (good x)).card : ℝ) + 1 + (d x : ℝ) = B.card := by
      exact_mod_cast hint
    linarith only [hreal]
  let w (x y : α) : ℝ := if good x y then (d x : ℝ) - a else 0
  have hrow (x : α) (hx : x ∈ B) : (∑ y ∈ B, w x y) =
      ((B.card : ℝ) - 1 - (d x : ℝ)) * ((d x : ℝ) - a) := by
    calc
      (∑ y ∈ B, w x y) = ∑ _y ∈ B.filter (good x), ((d x : ℝ) - a) := by
        simp only [w, Finset.sum_filter]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hdeg x hx]
  have hnonpos : (∑ x ∈ B, ∑ y ∈ B, w x y) ≤ 0 := by
    calc
      (∑ x ∈ B, ∑ y ∈ B, w x y) ≤
          ∑ x ∈ B, ((B.card : ℝ) - 1 - a) * ((d x : ℝ) - a) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [hrow x hx]
        nlinarith only [sq_nonneg ((d x : ℝ) - a)]
      _ = 0 := by rw [← Finset.mul_sum, hcenter, mul_zero]
  by_contra hnone
  have hgt (x : α) (hx : x ∈ B) (y : α) (hy : y ∈ B) (hxy : good x y) :
      2 * a < (d x : ℝ) + d y := by
    have hnat : 2 * S < B.card * (d x + d y) := by
      apply Nat.lt_of_not_ge
      intro hle
      exact hnone ⟨x, hx, y, hy, hxy.1, hxy.2, hle⟩
    have hr : 2 * (S : ℝ) < (B.card : ℝ) * ((d x : ℝ) + d y) := by
      exact_mod_cast hnat
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle hm.le
    nlinarith only [hh, hr, ha]
  have pos_pair (x : α) (hx : x ∈ B) (y : α) (hy : y ∈ B) (hxy : good x y) :
      0 < w x y + w y x := by
    simp only [w, if_pos hxy, if_pos ((symm_good x y).mp hxy)]
    linarith only [hgt x hx y hy hxy]
  have nonneg_pair (x : α) (hx : x ∈ B) (y : α) (hy : y ∈ B) :
      0 ≤ w x y + w y x := by
    by_cases hxy : good x y
    · exact (pos_pair x hx y hy hxy).le
    · have hyx : ¬ good y x := fun h => hxy ((symm_good x y).mpr h)
      simp [w, hxy, hyx]
  have hpos : 0 < ∑ x ∈ B, ∑ y ∈ B, (w x y + w y x) := by
    refine Finset.sum_pos' (fun x hx => Finset.sum_nonneg (nonneg_pair x hx)) ?_
    refine ⟨p, hp, Finset.sum_pos' (nonneg_pair p hp) ?_⟩
    exact ⟨q, hq, pos_pair p hp q hq hpq⟩
  have hswap : (∑ x ∈ B, ∑ y ∈ B, w y x) = ∑ x ∈ B, ∑ y ∈ B, w x y :=
    Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at hpos
  linarith only [hswap, hpos, hnonpos]

/-- Keeping the two endpoints when they qualify costs no extra two-vertex
term: only neighbors missing at one endpoint or the other are discarded. -/
theorem common_neighbors_card (B : Finset α) (bad : α → α → Prop) [DecidableRel bad]
    (x y : α) :
    B.card ≤ (B.filter (fun z => ¬ bad x z ∧ ¬ bad y z)).card +
      (B.filter (bad x)).card + (B.filter (bad y)).card := by
  classical
  let C := B.filter (fun z => ¬ bad x z ∧ ¬ bad y z)
  let X := B.filter (bad x)
  let Y := B.filter (bad y)
  have hsub : B ⊆ (C ∪ X) ∪ Y := by
    intro z hz
    by_cases hx : bad x z
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hx⟩))
    by_cases hy : bad y z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hy⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hx, hy⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le C X) Y.card))

end W872StabilityAveraging
