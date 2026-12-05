import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1

/-!
Harmonic averaging on the upper dyadic window in Erdős Problem 142.

The AP-free translation and weighted averaging proof below is from the accepted
R12.H2.R3.H2 source in lefttosolve2/open-math-agents, Git blob
7cabead5b60bf4ba2199e58294b17cae8488d6df (Apache-2.0).
Its statement is expanded here so the target needs only its required import.
-/

namespace OMAStep142R12
open Finset
open scoped BigOperators Classical

private lemma ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hc, heq⟩ := h
  refine ⟨a + c, d, by rw [← hc]; exact (add_left_injective c).encard_image t, ?_⟩
  rw [heq]; ext x; simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by ring⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨a + n * d, ⟨n, hn, rfl⟩, by ring⟩

private lemma free_shift {S : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l) :
    ((· + c) '' S).IsAPOfLengthFree l := by
  intro u hu ⟨a, d, hc, heq⟩
  by_contra hl; rw [not_le] at hl
  have hge : ∀ x ∈ u, c ≤ x := fun x hx => by obtain ⟨y, -, rfl⟩ := hu hx; dsimp; omega
  have hac := hge a (heq ▸ ⟨0, lt_trans (by norm_num : ((0 : ℕ) : ℕ∞) < 1) hl, by simp⟩)
  have hinj : Set.InjOn (· - c) u := fun x hx y hy h => by have := hge x hx; have := hge y hy; dsimp at h; omega
  refine absurd (hS ((· - c) '' u) (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, rfl⟩ := hu hx; simpa using hy)
    ⟨a - c, d, hc ▸ hinj.encard_image, ?_⟩) (not_le.mpr hl)
  rw [heq]; ext x; simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by generalize n * d = m; omega⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨a + n * d, ⟨n, hn, rfl⟩, by generalize n * d = m; omega⟩

private lemma free_of_shift {A : Set ℕ} {l : ℕ∞} (c : ℕ) (h : ((· + c) '' A).IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun _ hu hap => h _ (Set.image_mono hu) (ap_shift c hap)

private lemma r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} :=
    ⟨0, ∅, empty_subset _, fun t ht ⟨_, _, hc, _⟩ => by
      have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht); subst h0; rw [← hc]; simp, rfl⟩
  have hb : BddAbove {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} :=
    ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb; exact ⟨S, hS, hf, h⟩

theorem leaf :
    ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ, ∃ B : Finset ℕ,
      B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
        (2 * (N : ℝ)) * (∑ n ∈ B, w n) := fun k N hN w => by
  obtain ⟨S, hS, hf, hc⟩ := r_mem k N
  let w' : ℕ → ℝ := fun n => w (n - 1)
  let At : ℕ → Finset ℕ := fun t => (S.filter fun s => N < s + t ∧ s + t ≤ 2 * N).image fun s => s + t - N
  have hsumA : ∀ t, ∑ n ∈ At t, w' n = ∑ s ∈ S, if N < s + t ∧ s + t ≤ 2 * N then w' (s + t - N) else 0 := fun t => by
    rw [sum_image fun a ha b hb h => by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega, sum_filter]
  have hinner : ∀ s ∈ S, ∑ t ∈ range (2 * N), (if N < s + t ∧ s + t ≤ 2 * N then w' (s + t - N) else 0) =
      ∑ n ∈ Icc 1 N, w' n := fun s hs => by
    have := mem_Icc.mp (hS hs); rw [← sum_filter]
    exact sum_nbij' (fun t => s + t - N) (fun n => n + N - s)
      (fun t ht => by simp at ht ⊢; omega) (fun n hn => by simp at hn ⊢; omega)
      (fun t ht => by simp at ht; omega) (fun n hn => by simp at hn; omega) (fun _ _ => rfl)
  have htotal : ∑ t ∈ range (2 * N), ∑ n ∈ At t, w' n = (Erdos142.r k N : ℝ) * ∑ n ∈ Icc 1 N, w' n := by
    rw [sum_congr rfl fun t _ => hsumA t, sum_comm, sum_congr rfl hinner, sum_const, nsmul_eq_mul, hc]
  obtain ⟨t, _, hmax⟩ := exists_max_image (range (2 * N)) (fun t => ∑ n ∈ At t, w' n) ⟨0, mem_range.mpr (by omega)⟩
  have hA : At t ⊆ Icc 1 N := fun y hy => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy; have := (mem_filter.mp hs).2; rw [mem_Icc]; omega
  have hAf : ((At t : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) :=
    free_of_shift N fun u hu => free_shift t hf u <| hu.trans <| by
      rintro _ ⟨x, hx, rfl⟩; obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have h := mem_filter.mp hs; exact ⟨s, h.1, by dsimp; omega⟩
  have hineq : (Erdos142.r k N : ℝ) * ∑ n ∈ Icc 1 N, w' n ≤ (2 * N : ℝ) * ∑ n ∈ At t, w' n := by
    calc _ = ∑ t' ∈ range (2 * N), ∑ n ∈ At t', w' n := htotal.symm
      _ ≤ ∑ _ ∈ range (2 * N), ∑ n ∈ At t, w' n := sum_le_sum hmax
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h1 : ∑ n ∈ Icc 1 N, w' n = ∑ n ∈ range N, w n :=
    sum_nbij' (· - 1) (· + 1) (fun a ha => by simp at ha ⊢; omega) (fun a ha => by simp at ha ⊢; omega)
      (fun a ha => by simp at ha; omega) (fun _ _ => by omega) (fun _ _ => rfl)
  refine ⟨(At t).image (· - 1), fun y hy => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hy; have := mem_Icc.mp (hA hm); rw [mem_range]; omega,
    free_of_shift 1 fun u hu => hAf u <| hu.trans <| by
      rintro _ ⟨x, hx, rfl⟩; obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have := (mem_Icc.mp (hA hm)).1; simpa [Nat.sub_add_cancel this] using hm, ?_⟩
  rw [sum_image fun a ha b hb h => by have := (mem_Icc.mp (hA ha)).1; have := (mem_Icc.mp (hA hb)).1; omega, ← h1]
  exact hineq

end OMAStep142R12

namespace OMAHarmonic

open Finset

/-- Each complete dyadic block from the starting exponent contributes at least one half. -/
private theorem block_sum_lower (m d : ℕ) :
    (d : ℝ) / 2 ≤ ∑ n ∈ range (2 ^ (m + d)),
      (if 2 ^ m ≤ n then (n : ℝ)⁻¹ else 0) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
  | succ d ih =>
    let b : ℕ := 2 ^ (m + d)
    have hb : 0 < b := by dsimp [b]; positivity
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    have hm : 2 ^ m ≤ b := by
      change 2 ^ m ≤ 2 ^ (m + d)
      rw [pow_add]
      have hpower : 1 ≤ 2 ^ d := Nat.succ_le_of_lt (by positivity : 0 < 2 ^ d)
      simpa using Nat.mul_le_mul_left (2 ^ m) hpower
    have hpow : 2 ^ (m + (d + 1)) = b + b := by
      change 2 ^ ((m + d) + 1) = b + b
      rw [pow_succ]
      change b * 2 = b + b
      omega
    have hsum : (1 : ℝ) / 2 ≤ ∑ i ∈ range b,
        (if 2 ^ m ≤ b + i then ((b + i : ℕ) : ℝ)⁻¹ else 0) := by
      calc
        (1 : ℝ) / 2 = ∑ _i ∈ range b, (2 * (b : ℝ))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hbR] <;> ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < b := Finset.mem_range.mp hi
          rw [if_pos (show 2 ^ m ≤ b + i by omega)]
          simp only [← one_div]
          apply one_div_le_one_div_of_le
          · exact_mod_cast (show 0 < b + i by omega)
          · exact_mod_cast (show b + i ≤ 2 * b by omega)
    rw [hpow, Finset.sum_range_add]
    calc
      ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 := by push_cast; ring
      _ ≤ _ := add_le_add ih hsum

/-- The harmonic sum over the upper half of the dyadic scales has mass at least `j / 4`. -/
theorem window_lower (j : ℕ) :
    (j : ℝ) / 4 ≤ ∑ n ∈ Finset.range (2 ^ j),
      (if 2 ^ (j / 2) ≤ n then (n : ℝ)⁻¹ else 0) := by
  have h := block_sum_lower (j / 2) (j - j / 2)
  rw [show j / 2 + (j - j / 2) = j by omega] at h
  refine le_trans ?_ h
  have hc : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 2 * (j - j / 2) by omega)
  linarith

end OMAHarmonic

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1.H1 := by
  classical
  intro k _
  apply Filter.Eventually.of_forall
  intro j
  let w : ℕ → ℝ := fun n => if 2 ^ (j / 2) ≤ n then (n : ℝ)⁻¹ else 0
  obtain ⟨B, hB, hfree, haverage⟩ :=
    OMAStep142R12.leaf k (2 ^ j) (by positivity) w
  let A := B.filter fun n => 2 ^ (j / 2) ≤ n
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnB, hnlo⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨hnlo, (Finset.mem_range.mp (hB hnB)).le⟩
  · intro U hU hAP
    apply hfree U _ hAP
    intro n hn
    exact (Finset.mem_filter.mp (hU hn)).1
  · have hsum : (∑ n ∈ B, w n) = ∑ n ∈ A, (n : ℝ)⁻¹ := by
      simp only [A, Finset.sum_filter, w]
    rw [hsum] at haverage
    have hwindow : (j : ℝ) / 4 ≤ ∑ n ∈ Finset.range (2 ^ j), w n :=
      OMAHarmonic.window_lower j
    have hbound : (Erdos142.r k (2 ^ j) : ℝ) * ((j : ℝ) / 4) ≤
        (2 * (2 : ℝ) ^ j) * ∑ n ∈ A, (n : ℝ)⁻¹ := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (mul_le_mul_of_nonneg_left hwindow (Nat.cast_nonneg (Erdos142.r k (2 ^ j)))).trans haverage
    have hmass : 0 ≤ ∑ n ∈ A, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun n _ => by positivity
    have hprod : 0 ≤ (2 : ℝ) ^ j * ∑ n ∈ A, (n : ℝ)⁻¹ :=
      mul_nonneg (by positivity) hmass
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
    nlinarith only [hbound, hprod]
