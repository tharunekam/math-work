import WindowOscillation
import SingerBoundary
import Mathlib.Tactic.LinearCombination

/-! Fourier bounds for actual Sidon sets obtained from translated cyclic windows. -/

open scoped BigOperators

namespace W38.WindowOscillation

variable {M : ℕ} [NeZero M]

private def windowCount (S : Finset (ZMod M)) (L : ℕ) (t : ZMod M) : ℕ :=
  ((Finset.range L).filter fun i => t + (i : ZMod M) ∈ S).card

private theorem window_count_le_extremum (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (L : ℕ) (hL : L ≤ M) (t : ZMod M) :
    windowCount S L t ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 L) := by
  classical
  let A := (Finset.range L).filter (fun i => t + (i : ZMod M) ∈ S)
  let B := A.image Nat.succ
  have htranslate : IsSidon {z : ZMod M | t + z ∈ S} := by
    intro a ha c hc b hb d hd he
    have hadd : (t + a) + (t + b) = (t + c) + (t + d) := by
      calc
        _ = (t + t) + (a + b) := by ac_rfl
        _ = (t + t) + (c + d) := by rw [he]
        _ = _ := by ac_rfl
    rcases hs _ ha _ hc _ hb _ hd hadd with h | h
    · exact Or.inl ⟨add_left_cancel h.1, add_left_cancel h.2⟩
    · exact Or.inr ⟨add_left_cancel h.1, add_left_cancel h.2⟩
  have hA : IsSidon (A : Set ℕ) := by
    apply Set.IsSidon.subset (W38.SingerBoundary.closed_period_isSidon htranslate)
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_filter.mp (show i ∈ A from hi)
    exact ⟨(Finset.mem_range.mp hir).le.trans hL, him⟩
  have hB : IsSidon (B : Set ℕ) := by
    intro a ha c hc b hb d hd he
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rcases hA a' ha' c' hc' b' hb' d' hd' (by omega) with h | h <;> omega
  have hsub : B ⊆ Finset.Icc 1 L := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjL := Finset.mem_range.mp (Finset.mem_filter.mp (show j ∈ A from hj)).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    windowCount S L t = A.card := rfl
    _ = B.card := (Finset.card_image_of_injective A Nat.succ_injective).symm
    _ ≤ _ := by
      unfold Finset.maxSidonSubsetCard
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hB⟩)

/-- The exact absolute Fourier coefficient gives a one-sided lower bound for
the extremal cardinality of a genuine integer Sidon subset of the interval. -/
theorem cyclic_window_fourier_lower (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (χ : AddChar (ZMod M) ℂ) (hχ : χ ≠ 0) (hunit : ∀ t, ‖χ t‖ = 1)
    (L : ℕ) (hL : L ≤ M) :
    (S.card : ℝ) * L + ‖∑ s ∈ S, χ s‖ * ‖∑ i ∈ Finset.range L, χ (-(i : ZMod M))‖ ≤
      (M : ℝ) * (Finset.maxSidonSubsetCard (Finset.Icc 1 L) : ℝ) := by
  classical
  let Y : ZMod M → ℝ := fun t => windowCount S L t
  have hcoeff (ψ : AddChar (ZMod M) ℂ) :
      (∑ t : ZMod M, (Y t : ℂ) * ψ t) =
        (∑ s ∈ S, ψ s) * ∑ i ∈ Finset.range L, ψ (-(i : ZMod M)) := by
    simpa only [Y, windowCount, Complex.ofReal_natCast] using
      shifted_window_count_character_sum ψ S (Finset.range L) (fun i : ℕ => (i : ZMod M))
  have htotal : (∑ t : ZMod M, Y t) = (S.card : ℝ) * L := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, AddChar.zero_apply,
      mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_range] using hcoeff 0
  have hU (t : ZMod M) : Y t ≤ (Finset.maxSidonSubsetCard (Finset.Icc 1 L) : ℝ) := by
    change ((windowCount S L t : ℕ) : ℝ) ≤ _
    exact_mod_cast window_count_le_extremum S hs L hL t
  have h := upper_spectral_defect Y χ (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ)
    (fun t => (hunit t).le) _ hU
  change ‖∑ t : ZMod M, (Y t : ℂ) * χ t‖ ≤
    (Fintype.card (ZMod M) : ℝ) * _ - ∑ t : ZMod M, Y t at h
  rw [hcoeff χ, norm_mul, htotal, ZMod.card] at h
  linarith only [h]

/-- The short interval and its complementary interval have the same nontrivial
coefficient modulus. The complement is a translate of the negative coefficient. -/
theorem complementary_interval_norm (χ : AddChar (ZMod M) ℂ) (hχ : χ ≠ 0)
    (hunit : ∀ t, ‖χ t‖ = 1) (K : ℕ) (hK : K ≤ M) :
    ‖∑ i ∈ Finset.range (M - K), χ (-(i : ZMod M))‖ =
      ‖∑ i ∈ Finset.range K, χ (-(i : ZMod M))‖ := by
  classical
  have hperiod : (∑ i ∈ Finset.range M, χ (-(i : ZMod M))) = 0 := by
    calc
      _ = ∑ t : ZMod M, χ (-t) := by
        apply Finset.sum_bij' (fun i _ => (i : ZMod M)) (fun t _ => t.val)
        · intro i _; exact Finset.mem_univ _
        · intro t _; exact Finset.mem_range.mpr t.val_lt
        · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
        · intro t _; exact ZMod.natCast_zmod_val t
        · intro i _; rfl
      _ = ∑ t : ZMod M, χ t := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
      _ = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  have hwhole : (∑ i ∈ Finset.range K, χ (-(i : ZMod M))) +
      χ (-(K : ZMod M)) * (∑ i ∈ Finset.range (M - K), χ (-(i : ZMod M))) = 0 := by
    calc
      _ = (∑ i ∈ Finset.range K, χ (-(i : ZMod M))) +
          ∑ i ∈ Finset.range (M - K), χ (-((K + i : ℕ) : ZMod M)) := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [Nat.cast_add, neg_add, χ.map_add_eq_mul]
      _ = ∑ i ∈ Finset.range (K + (M - K)), χ (-(i : ZMod M)) := (Finset.sum_range_add ..).symm
      _ = 0 := by
        have hKM : K + (M - K) = M := by omega
        rwa [hKM]
  have heq : (∑ i ∈ Finset.range K, χ (-(i : ZMod M))) =
      -(χ (-(K : ZMod M)) * ∑ i ∈ Finset.range (M - K), χ (-(i : ZMod M))) := by
    linear_combination hwhole
  have he := congrArg (fun z : ℂ => ‖z‖) heq
  simpa only [norm_neg, norm_mul, hunit, one_mul] using he.symm

/-- A lower bound for the short coefficient improves both interval lengths. -/
theorem cyclic_window_complementary_lower (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (χ : AddChar (ZMod M) ℂ) (hχ : χ ≠ 0) (hunit : ∀ t, ‖χ t‖ = 1)
    (K : ℕ) (hK : K ≤ M) (hmarks : ‖∑ s ∈ S, χ s‖ = Real.sqrt (S.card : ℝ))
    (hshort : (K : ℝ) / 2 ≤ ‖∑ i ∈ Finset.range K, χ (-(i : ZMod M))‖) :
    ∀ L ∈ ({K, M - K} : Finset ℕ),
      (S.card : ℝ) * L + Real.sqrt (S.card : ℝ) * ((K : ℝ) / 2) ≤
        (M : ℝ) * (Finset.maxSidonSubsetCard (Finset.Icc 1 L) : ℝ) := by
  intro L hL
  have hcases : L = K ∨ L = M - K := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hL
  have hLK : L ≤ M := by
    rcases hcases with rfl | rfl
    · exact hK
    · exact Nat.sub_le ..
  have hnorm : (K : ℝ) / 2 ≤ ‖∑ i ∈ Finset.range L, χ (-(i : ZMod M))‖ := by
    rcases hcases with rfl | rfl
    · exact hshort
    · rwa [complementary_interval_norm χ hχ hunit K hK]
  have h := cyclic_window_fourier_lower S hs χ hχ hunit L hLK
  rw [hmarks] at h
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)) _) h

/-- For the Bose period, the complement of an rb-window gives a growing
additive gain over b-r when r/sqrt(b) grows in the short-window regime. -/
theorem complementary_gap_gain (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (χ : AddChar (ZMod M) ℂ) (hχ : χ ≠ 0) (hunit : ∀ t, ‖χ t‖ = 1)
    (r : ℕ) (hM : M + 1 = S.card * S.card) (hK : r * S.card ≤ M)
    (hmarks : ‖∑ s ∈ S, χ s‖ = Real.sqrt (S.card : ℝ))
    (hshort : ((r * S.card : ℕ) : ℝ) / 2 ≤ ‖∑ i ∈ Finset.range (r * S.card), χ (-(i : ZMod M))‖) :
    (M : ℝ) * ((S.card : ℝ) - r) + r * ((S.card : ℝ) * Real.sqrt (S.card : ℝ) / 2 - 1) ≤
      (M : ℝ) * (Finset.maxSidonSubsetCard (Finset.Icc 1 (M - r * S.card)) : ℝ) := by
  have h := cyclic_window_complementary_lower S hs χ hχ hunit (r * S.card) hK hmarks hshort
    (M - r * S.card) (by simp)
  rw [Nat.cast_sub hK, Nat.cast_mul] at h
  have he : (M : ℝ) + 1 = (S.card : ℝ) * S.card := by exact_mod_cast hM
  calc
    _ = (S.card : ℝ) * ((M : ℝ) - r * S.card) + Real.sqrt (S.card : ℝ) * (r * S.card / 2) := by
      linear_combination -(r : ℝ) * he
    _ ≤ _ := h

end W38.WindowOscillation
