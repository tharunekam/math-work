import FormalConjectures.ErdosProblems.«30»

/-! Exact finite endpoint tests for the two-sided normalized error in Erdős 30. -/

namespace W65.PlateauEndpoints

open Erdos30

private theorem monotone_h : Monotone h := by
  classical
  intro m n hmn
  apply Finset.sup_mono
  intro s hs
  obtain ⟨sub, sidon⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, sidon⟩
  intro a ha
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp sub ha)
  exact Finset.mem_Icc.mpr ⟨lo, hi.trans hmn⟩

private theorem attainable (B k : ℕ) : ∃ n : ℕ, n = B + 1 ∨ k ≤ h n :=
  ⟨B + 1, Or.inl rfl⟩

/-- First interval large enough for k marks, capped at B+1. -/
noncomputable def entry (B k : ℕ) : ℕ := by
  classical
  exact Nat.find (attainable B k)

theorem entry_le_cap (B k : ℕ) : entry B k ≤ B + 1 := by
  classical
  exact Nat.find_min' (attainable B k) (Or.inl rfl)

theorem entry_le_iff {N B k : ℕ} (hN : N ≤ B) : entry B k ≤ N ↔ k ≤ h N := by
  classical
  constructor
  · intro he
    have hs : entry B k = B + 1 ∨ k ≤ h (entry B k) := Nat.find_spec (attainable B k)
    rcases hs with hs | hs
    · omega
    · exact hs.trans (monotone_h he)
  · intro hk
    exact Nat.find_min' (attainable B k) (Or.inr hk)

theorem plateau_iff {N B k : ℕ} (hN : N ≤ B) :
    h N = k ↔ entry B k ≤ N ∧ N < entry B (k+1) := by
  have hl := entry_le_iff (k := k) hN
  have hr := entry_le_iff (k := k+1) hN
  omega

/-- The signed error divided by N^ε, written as a difference of powers. -/
noncomputable def normalized (k N : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * (N : ℝ) ^ (-ε) - (N : ℝ) ^ ((1:ℝ)/2-ε)

theorem normalized_eq {k N : ℕ} (hN : 0 < N) (ε : ℝ) :
    normalized k N ε = ((k : ℝ) - Real.sqrt N) / (N : ℝ)^ε := by
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [normalized, Real.rpow_neg pos.le, Real.rpow_sub pos, Real.sqrt_eq_rpow]
  ring

theorem normalized_antitone {a b : ℕ} (k : ℕ) (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ} (he : 0 ≤ ε) (hhalf : ε ≤ 1/2) :
    normalized k b ε ≤ normalized k a ε := by
  have pos : (0:ℝ) < a := by exact_mod_cast ha
  have leab : (a:ℝ) ≤ b := by exact_mod_cast hab
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos pos leab (by linarith)) (by positivity)
  · exact Real.rpow_le_rpow pos.le leab (by linarith)

/-- For each N in [L,B], its two-sided error is bounded by the two endpoint
errors on the same plateau clipped to [L,B]. This includes a plateau still
in progress at B. Both endpoint errors are evaluated at actual interval sizes. -/
theorem normalized_error_le_endpoints {L N B : ℕ} (hL : 0 < L) (lo : L ≤ N) (hi : N ≤ B)
    {ε : ℝ} (he : 0 ≤ ε) (hhalf : ε ≤ 1/2) :
    let a := max L (entry B (h N))
    let b := entry B (h N + 1) - 1
    L ≤ a ∧ a ≤ N ∧ N ≤ b ∧ b ≤ B ∧ h a = h N ∧ h b = h N ∧
      |normalized (h N) N ε| ≤ max |normalized (h a) a ε| |normalized (h b) b ε| := by
  dsimp only
  let a := max L (entry B (h N))
  let b := entry B (h N + 1) - 1
  have ⟨left, right⟩ := (plateau_iff (k := h N) hi).mp rfl
  have cap := entry_le_cap B (h N + 1)
  have La : L ≤ a := le_max_left _ _
  have first : entry B (h N) ≤ a := le_max_right _ _
  have aN : a ≤ N := max_le lo left
  have Nb : N ≤ b := by dsimp [b]; omega
  have bB : b ≤ B := by dsimp [b]; omega
  have before : b < entry B (h N + 1) := by dsimp [b]; omega
  have ha : h a = h N := (plateau_iff (aN.trans hi)).2 ⟨first, aN.trans_lt right⟩
  have hb : h b = h N := (plateau_iff bB).2 ⟨left.trans Nb, before⟩
  change L ≤ a ∧ a ≤ N ∧ N ≤ b ∧ b ≤ B ∧ h a = h N ∧ h b = h N ∧ _
  refine ⟨La, aN, Nb, bB, ha, hb, ?_⟩
  change |normalized (h N) N ε| ≤ max |normalized (h a) a ε| |normalized (h b) b ε|
  rw [ha, hb]
  have up := normalized_antitone (h N) (hL.trans_le La) aN he hhalf
  have down := normalized_antitone (h N) (hL.trans_le lo) Nb he hhalf
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans down)
  · exact up.trans ((le_abs_self _).trans (le_max_left _ _))

#print axioms entry_le_cap
#print axioms entry_le_iff
#print axioms plateau_iff
#print axioms normalized_eq
#print axioms normalized_antitone
#print axioms normalized_error_le_endpoints

private theorem enough_marks (k : ℕ) : ∃ A : Finset ℕ, A.Nonempty ∧
    (∀ a ∈ A, 0 < a) ∧ IsSidon (A : Set ℕ) ∧ A.card = k + 1 := by
  classical
  induction k with
  | zero => exact ⟨{1}, by simp, by simp, by simp [IsSidon], by simp⟩
  | succ k ih =>
    obtain ⟨A, hn, hp, hs, hc⟩ := ih
    obtain ⟨m, hm, fresh, extended⟩ := Finset.IsSidon.exists_insert_ge hn hs 1
    refine ⟨insert m A, ⟨m, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · omega
      · exact hp a ha
    · simpa [Finset.union_comm] using extended
    · simp [fresh, hc]

private theorem reach_level (k : ℕ) : ∃ N, k ≤ h N := by
  classical
  obtain ⟨A, hn, hp, hs, hc⟩ := enough_marks k
  have sub : A ⊆ Finset.Icc 1 (A.max' hn) := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨hp a ha, A.le_max' a ha⟩
  have bound : A.card ≤ h (A.max' hn) := by
    unfold Erdos30.h Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, hs⟩)
  exact ⟨A.max' hn, by omega⟩

/-- The least interval length with a Sidon ruler of at least k marks. -/
noncomputable def first (k : ℕ) : ℕ := by
  classical
  exact Nat.find (reach_level k)

theorem first_le_iff {N k : ℕ} : first k ≤ N ↔ k ≤ h N := by
  classical
  constructor
  · intro he
    exact (Nat.find_spec (reach_level k)).trans (monotone_h he)
  · exact Nat.find_min' (reach_level k)

theorem first_plateau {N k : ℕ} : h N = k ↔ first k ≤ N ∧ N < first (k + 1) := by
  have lower := @first_le_iff N k
  have upper := @first_le_iff N (k+1)
  omega

/-- For a positive cutoff L, a uniform error bound on *all* N ≥ L is equivalent
to testing just the actual first and last N of each plateau beyond the cutoff.
The bound C is identical on both sides, for every exponent in [0,1/2]. -/
theorem uniform_iff_plateau_endpoints {L : ℕ} (positive : 0 < L) {ε C : ℝ}
    (he : 0 ≤ ε) (hhalf : ε ≤ 1/2) :
    (∀ N ≥ L, |normalized (h N) N ε| ≤ C) ↔
      ∀ k : ℕ,
        (h (max L (first k)) = k → |normalized k (max L (first k)) ε| ≤ C) ∧
        (L ≤ first (k+1) - 1 → h (first (k+1) - 1) = k →
          |normalized k (first (k+1) - 1) ε| ≤ C) := by
  constructor
  · intro all k
    constructor
    · intro equality
      simpa only [equality] using all (max L (first k)) (le_max_left _ _)
    · intro inside equality
      simpa only [equality] using all _ inside
  · intro checked N lo
    let k := h N
    let a := max L (first k)
    let b := first (k+1) - 1
    have ⟨left,right⟩ := (first_plateau (N := N) (k := k)).mp rfl
    have aN : a ≤ N := max_le lo left
    have La : L ≤ a := le_max_left _ _
    have Nb : N ≤ b := by dsimp [b]; omega
    have before : b < first (k+1) := by dsimp [b]; omega
    have ha : h a = k := first_plateau.mpr ⟨le_max_right _ _, aN.trans_lt right⟩
    have hb : h b = k := first_plateau.mpr ⟨left.trans Nb, before⟩
    obtain ⟨at_left, at_right⟩ := checked k
    have up : |normalized k a ε| ≤ C := at_left ha
    have down : |normalized k b ε| ≤ C := at_right (lo.trans Nb) hb
    apply abs_le.mpr
    exact ⟨(abs_le.mp down).1.trans (normalized_antitone k (positive.trans_le lo) Nb he hhalf),
      (normalized_antitone k (positive.trans_le La) aN he hhalf).trans (abs_le.mp up).2⟩

#print axioms first_le_iff
#print axioms first_plateau
#print axioms uniform_iff_plateau_endpoints

/-- The root is equivalent to checking the normalized errors at the first and
last lengths admitting each extremal cardinality. No unboundedness hypothesis
on the Sidon numbers is required. -/
theorem root_iff_endpoints :
    (type_of% @Erdos30.erdos_30) ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ 0 < L ∧
        ∀ k : ℕ,
          (h (max L (first k)) = k → |normalized k (max L (first k)) ε| ≤ C) ∧
          (L ≤ first (k+1) - 1 → h (first (k+1) - 1) = k →
            |normalized k (first (k+1) - 1) ε| ≤ C) := by
  constructor
  · intro root ε pos small
    obtain ⟨C, bound⟩ := Asymptotics.isBigO_iff.mp (root ε pos)
    obtain ⟨L, tail⟩ := Filter.eventually_atTop.mp bound
    let L' := max 1 L
    have pL : 0 < L' := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
    refine ⟨max C 0, L', le_max_right _ _, pL, (uniform_iff_plateau_endpoints pL pos.le small).mp ?_⟩
    intro N hN
    have pN := pL.trans_le hN
    have hp : 0 < (N:ℝ)^ε := Real.rpow_pos_of_pos (by exact_mod_cast pN) _
    have t := tail N ((le_max_right 1 L).trans hN)
    simp only [Real.norm_eq_abs, abs_of_nonneg hp.le] at t
    rw [normalized_eq pN, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · intro endpoints ε pos
    let δ := min ε (1/2 : ℝ)
    have pδ : 0 < δ := lt_min pos (by norm_num)
    have sδ : δ ≤ 1/2 := min_le_right _ _
    obtain ⟨C, L, hC, pL, ends⟩ := endpoints δ pδ sδ
    have uniform := (uniform_iff_plateau_endpoints pL pδ.le sδ).mpr ends
    apply Asymptotics.IsBigO.of_bound C
    refine Filter.eventually_atTop.mpr ⟨L, fun N hN => ?_⟩
    have pN := pL.trans_le hN
    have hp : 0 < (N:ℝ)^δ := Real.rpow_pos_of_pos (by exact_mod_cast pN) _
    have t := uniform N hN
    rw [normalized_eq pN, abs_div, abs_of_pos hp, div_le_iff₀ hp] at t
    have one : (1:ℝ) ≤ N := by exact_mod_cast pN
    have grow := Real.rpow_le_rpow_of_exponent_le one (min_le_left ε (1/2:ℝ))
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε)]
    exact t.trans (mul_le_mul_of_nonneg_left grow hC)

#print axioms root_iff_endpoints

/-- At most one new mark is gained by extending the allowable interval by one. -/
theorem h_succ_le (N : ℕ) : h (N+1) ≤ h N + 1 := by
  classical
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  obtain ⟨sub, sid⟩ := Finset.mem_filter.mp hA
  have inside : A.erase (N+1) ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨hne, ham⟩ := Finset.mem_erase.mp ha
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp sub ham)
    exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  have keep : IsSidon ((A.erase (N+1) : Finset ℕ) : Set ℕ) :=
    Set.IsSidon.subset sid (fun _ ha => Finset.mem_of_mem_erase ha)
  have bound : (A.erase (N+1)).card ≤ h N := by
    unfold Erdos30.h Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inside, keep⟩)
  change A.card ≤ h N + 1
  by_cases last : N+1 ∈ A
  · rw [Finset.card_erase_of_mem last] at bound
    omega
  · simpa [Finset.erase_eq_of_notMem last] using bound.trans (Nat.le_succ _)

/-- Every positive cardinality is reached exactly at its first possible length. -/
theorem h_first (k : ℕ) : h (first k) = k := by
  have reached : k ≤ h (first k) := first_le_iff.mp le_rfl
  by_cases z : first k = 0
  · have h0 : h 0 = 0 := by simp [Erdos30.h, Finset.maxSidonSubsetCard]
    rw [z, h0] at reached ⊢
    omega
  · have small : ¬ k ≤ h (first k-1) := by
      intro bad
      have := first_le_iff.mpr bad
      omega
    have step := h_succ_le (first k-1)
    rw [show first k-1+1 = first k by omega] at step
    omega

#print axioms h_succ_le
#print axioms h_first

end W65.PlateauEndpoints

namespace W65.PlateauEndpoints

open Erdos30

private theorem normalized_succ_level (k N : ℕ) (ε : ℝ) :
    normalized (k + 1) N ε = normalized k N ε + (N : ℝ) ^ (-ε) := by
  simp only [normalized, Nat.cast_add, Nat.cast_one]
  ring

/-- Bounds at first entries alone control the two-sided error throughout the
tail. Passing from the next first entry back to the old level costs at most one. -/
theorem uniform_of_first_entries {L N : ℕ} {ε C : ℝ}
    (he : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (checked : ∀ k : ℕ, L ≤ first k → |normalized k (first k) ε| ≤ C)
    (late : first (h L + 1) ≤ N) :
    |normalized (h N) N ε| ≤ C + 1 := by
  have cutoff : L < first (h L + 1) := ((first_plateau (N := L) (k := h L)).mp rfl).2
  have grew : h L + 1 ≤ h N := first_le_iff.mp late
  have afterCut : first (h L + 1) ≤ first (h N) :=
    first_le_iff.mpr (by simpa only [h_first] using grew)
  have leftCut : L < first (h N) := cutoff.trans_le afterCut
  obtain ⟨left, right⟩ := (first_plateau (N := N) (k := h N)).mp rfl
  have posLeft : 0 < first (h N) := (Nat.zero_le L).trans_lt leftCut
  have posN : 0 < N := posLeft.trans_le left
  have posNext : 0 < first (h N + 1) := posN.trans right
  have one : (1 : ℝ) ≤ (first (h N + 1) : ℝ) := by exact_mod_cast posNext
  have cost : (first (h N + 1) : ℝ) ^ (-ε) ≤ 1 := by
    calc
      _ ≤ (first (h N + 1) : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ = 1 := Real.rpow_zero _
  have upper := (abs_le.mp (checked (h N) leftCut.le)).2
  have lower := (abs_le.mp (checked (h N + 1) (leftCut.le.trans (left.trans right.le)))).1
  rw [normalized_succ_level] at lower
  have leftMono := normalized_antitone (h N) posLeft left he hhalf
  have rightMono := normalized_antitone (h N) posN right.le he hhalf
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The full Erdős 30 assertion is equivalent to subpower two-sided error
evaluated only at the first interval length that accommodates each cardinality. -/
theorem root_iff_first_entries :
    (type_of% @Erdos30.erdos_30) ↔
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ 0 < L ∧
        ∀ k : ℕ, L ≤ first k → |normalized k (first k) ε| ≤ C := by
  constructor
  · intro root ε pos small
    obtain ⟨C, L, nonneg, positive, endpoints⟩ := root_iff_endpoints.mp root ε pos small
    have uniform := (uniform_iff_plateau_endpoints positive pos.le small).mpr endpoints
    refine ⟨C, L, nonneg, positive, ?_⟩
    intro k hk
    simpa only [h_first] using uniform (first k) hk
  · intro entries
    apply root_iff_endpoints.mpr
    intro ε pos small
    obtain ⟨C, L, nonneg, positive, checked⟩ := entries ε pos small
    have cutoff : L < first (h L + 1) := ((first_plateau (N := L) (k := h L)).mp rfl).2
    have positiveCut : 0 < first (h L + 1) := positive.trans cutoff
    refine ⟨C + 1, first (h L + 1), by linarith, positiveCut, ?_⟩
    apply (uniform_iff_plateau_endpoints positiveCut pos.le small).mp
    intro N late
    exact uniform_of_first_entries pos.le small checked late

#print axioms uniform_of_first_entries
#print axioms root_iff_first_entries

end W65.PlateauEndpoints
