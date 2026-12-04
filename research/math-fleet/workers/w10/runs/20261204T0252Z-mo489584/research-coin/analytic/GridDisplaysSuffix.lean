-- Append after the frozen AnalyticCells.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

/-- Raw ordered numerator words and one denominator coin, all at most X. -/
noncomputable def signedDisplays (D : Set ℕ) (q X W : ℕ) : Finset ((Fin q → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin q => denomPrefix D X)).product (denomPrefix D X)).filter
    (fun e => (∑ i, e.1 i)+W ≤ e.2 ∧ e.2 ≤ (∑ i, e.1 i)+3*W)

theorem mem_signedDisplays {D : Set ℕ} {q X W : ℕ} {w : Fin q → ℕ} {s : ℕ} :
    (w,s) ∈ signedDisplays D q X W ↔
      (∀ i, w i ∈ D ∧ w i ≤ X) ∧ (s ∈ D ∧ s ≤ X) ∧
        (∑ i, w i)+W ≤ s ∧ s ≤ (∑ i, w i)+3*W := by
  constructor
  · intro he
    obtain ⟨hp, hstrip⟩ := Finset.mem_filter.mp he
    obtain ⟨hw, hs⟩ := Finset.mem_product.mp hp
    exact ⟨fun i => mem_denomPrefix.mp (Fintype.mem_piFinset.mp hw i), mem_denomPrefix.mp hs, hstrip⟩
  · rintro ⟨hw, hs, hstrip⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr (hw i)), mem_denomPrefix.mpr hs⟩, hstrip⟩

private noncomputable def gridWords (D : Set ℕ) (q r W : ℕ) : Finset (Fin q → ℕ) :=
  Fintype.piFinset (fun _ => denomBand D r W)

private noncomputable def gridLabels (D : Set ℕ) {q : ℕ} (W : ℕ) (w : Fin q → ℕ) : Finset ℕ :=
  denomCell D ((∑ i, w i)/W + 2) W

private theorem index_of_grid_word {D : Set ℕ} {q r W : ℕ} (hr : 0 < r) (hW : 0 < W)
    {w : Fin q → ℕ} (hw : w ∈ gridWords D q r W) :
    (∑ i, w i)/W + 3 ≤ (2*q+3)*r := by
  exact (grid_target_index hW (fun i => (mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)).2.2)).resolve_right hr.ne'

/-- Word boxes having different dyadic indices cannot encode the same actual
ordered display because their first numerator coordinates are in disjoint bands. -/
theorem sum_grid_words_le_signedDisplays (D : Set ℕ) {q W : ℕ} (hq : 0 < q) (hW : 0 < W)
    (J : ℕ) :
    (∑ j ∈ Finset.range J, ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card) ≤
      (signedDisplays D q ((2*q+3)*2^J*W) W).card := by
  classical
  let rows (j : ℕ) := (gridWords D q (2^j) W).sigma (gridLabels D W)
  have row_card (j : ℕ) : (rows j).card =
      ∑ w ∈ gridWords D q (2^j) W, (gridLabels D W w).card := Finset.card_sigma _ _
  simp_rw [← row_card, ← Finset.card_sigma]
  let encode (z : Σ _j : ℕ, Σ _w : Fin q → ℕ, ℕ) := (z.2.1,z.2.2)
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨j,w,s⟩ hz
    obtain ⟨hj, hrow⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hw, hs⟩ := Finset.mem_sigma.mp hrow
    have hj' : 2^j ≤ 2^J := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj).le
    have hr : 0 < 2^j := by positivity
    have hsize : (2*q+3)*2^j ≤ (2*q+3)*2^J := Nat.mul_le_mul_left _ hj'
    have hden := mem_denomCell.mp hs
    have hspan := grid_target_cell_bounds hW hs
    apply mem_signedDisplays.mpr
    refine ⟨?_, ⟨hden.1, ?_⟩, hspan.2⟩
    · intro i
      obtain ⟨hd, _, ht⟩ := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
      exact ⟨hd, ht.trans (Nat.mul_le_mul_right W
        ((Nat.mul_le_mul_right (2^j) (show 2 ≤ 2*q+3 by omega)).trans hsize))⟩
    · have hi := index_of_grid_word hr hW hw
      exact hden.2.2.trans (Nat.mul_le_mul_right W (hi.trans hsize))
  · rintro ⟨j,w,s⟩ hz ⟨k,w',s'⟩ hz' he
    have ew : w = w' := congrArg Prod.fst he
    have es : s = s' := congrArg Prod.snd he
    subst w'
    subst s'
    have hw := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz).2).1
    have hw' := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz').2).1
    let i : Fin q := ⟨0, hq⟩
    have hj := mem_denomBand.mp (Fintype.mem_piFinset.mp hw i)
    have hk := mem_denomBand.mp (Fintype.mem_piFinset.mp hw' i)
    have hp (l m : ℕ) (h : l < m) : (2 * 2^l)*W ≤ (2^m)*W := by
      apply Nat.mul_le_mul_right
      calc
        2*2^l = 2^(l+1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) h
    have ej : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have hsep := hp j k h
        exact False.elim ((not_lt_of_ge (hj.2.2.trans hsep)) hk.2.1)
      · exact h
      · have hsep := hp k j h
        exact False.elim ((not_lt_of_ge (hk.2.2.trans hsep)) hj.2.1)
    subst k
    rfl

private theorem grid_scale_lower (D : Set ℕ) (q : ℕ) {W r : ℕ} (hW : 0 < W) (hr : 0 < r)
    (K : ℝ) (hK : 0 < K)
    (cells : ∀ i : ℕ, 1 ≤ i → i+1 ≤ (2*q+3)*r →
      K*(W:ℝ)^(((q+1:ℕ):ℝ)⁻¹)*((i:ℝ)+1)^(((q+1:ℕ):ℝ)⁻¹-1) ≤
        (denomCell D i W).card) :
    let α := (((q+1:ℕ):ℝ)⁻¹)
    ((K*(2:ℝ)^(α-1))^q * (K*((2*q+3:ℕ):ℝ)^(α-1))) * W ≤
      ∑ w ∈ gridWords D q r W, ((gridLabels D W w).card : ℝ) := by
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  let u := K*(2:ℝ)^(α-1)
  let v := K*((2*q+3:ℕ):ℝ)^(α-1)
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hα : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show 1 ≤ q+1 by omega)
  have hband : u*(W:ℝ)^α*(r:ℝ)^α ≤ (denomBand D r W).card := by
    apply lower_denomBand D hα hK.le hr
    intro a ha
    have hab := Finset.mem_Ico.mp ha
    exact cells a (hr.trans_le hab.1)
      (hab.2.trans_le (Nat.mul_le_mul_right r (show 2 ≤ 2*q+3 by omega)))
  let T := v*(W:ℝ)^α*(r:ℝ)^(α-1)
  have hT : 0 ≤ T := by dsimp [T,v]; positivity
  have hden (w : Fin q → ℕ) (hw : w ∈ gridWords D q r W) :
      T ≤ ((gridLabels D W w).card : ℝ) := by
    let i := (∑ j, w j)/W + 2
    have hi : i+1 ≤ (2*q+3)*r := index_of_grid_word hr hW hw
    have hie : (i:ℝ)+1 ≤ ((2*q+3:ℕ):ℝ)*(r:ℝ) := by exact_mod_cast hi
    have hd : ((2*q+3:ℕ):ℝ) ≥ 0 := Nat.cast_nonneg _
    have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i:ℝ)+1) hie
      (sub_nonpos.mpr hα)
    calc
      T = K*(W:ℝ)^α * (((2*q+3:ℕ):ℝ)*(r:ℝ))^(α-1) := by
        dsimp only [T,v]
        rw [Real.mul_rpow hd hr'.le]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl
        (mul_nonneg hK.le (Real.rpow_nonneg hW'.le _))).trans (cells i (Nat.succ_le_succ (Nat.zero_le _)) hi)
  change (u^q*v)*(W:ℝ) ≤ _
  calc
    _ = (u*(W:ℝ)^α*(r:ℝ)^α)^q*T := (grid_scale_cancellation q (u := u) (v := v) hW' hr').symm
    _ ≤ ((denomBand D r W).card : ℝ)^q*T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [u]; positivity) hband q) hT
    _ = ∑ _w ∈ gridWords D q r W, T := by
      simp [gridWords]
    _ ≤ _ := Finset.sum_le_sum hden

/-- For any requested incidence rate the signed strip at cutoff X=CW contains
that many actual word displays per unit width, for all sufficiently large W.
The constant integer C is chosen before W tends to infinity. -/
theorem eventual_signedDisplays_lower (D : Set ℕ) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D (q+1) n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ))
    (K : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      K*(n+1) ≤ (signedDisplays D q (C*(n+1)) (n+1)).card := by
  classical
  let α : ℝ := ((q+1:ℕ):ℝ)⁻¹
  obtain ⟨k, hk, hcell⟩ := eventual_denomCell_lower D (H := q+1) (by omega) hc hB
  let v : ℝ := (k*(2:ℝ)^(α-1))^q * (k*((2*q+3:ℕ):ℝ)^(α-1))
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt ((K:ℝ)/v)
  have hslope : (K:ℝ) ≤ J*v := ((div_lt_iff₀ hv).mp hJ).le
  let C := (2*q+3)*2^J
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 C,
      k*((n:ℝ)+1)^α * ((i:ℝ)+1)^(α-1) ≤ (denomCell D i (n+1)).card :=
    (Filter.eventually_all_finset _).mpr (fun i hi => hcell i (Finset.mem_Icc.mp hi).1)
  filter_upwards [hall] with n hn
  let W := n+1
  have hW : 0 < W := by dsimp [W]; omega
  have each (j : ℕ) (hj : j ∈ Finset.range J) : v*(W:ℝ) ≤
      ∑ w ∈ gridWords D q (2^j) W, ((gridLabels D W w).card : ℝ) := by
    apply grid_scale_lower D q hW (by positivity) k hk
    intro i hi hi'
    have hU : (2*q+3)*2^j ≤ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Finset.mem_range.mp hj).le)
    have hmem := Finset.mem_Icc.mpr ⟨hi,(by omega : i ≤ C)⟩
    simpa only [α, W, Nat.cast_succ] using hn i hmem
  have hlast := sum_grid_words_le_signedDisplays D hq hW J
  have hr : (K:ℝ)*(W:ℝ) ≤ ((signedDisplays D q (C*W) W).card : ℝ) := calc
    _ ≤ (J:ℝ)*v*(W:ℝ) := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg _)
    _ = ∑ _j ∈ Finset.range J, v*(W:ℝ) := by simp; ring
    _ ≤ _ := (Finset.sum_le_sum each).trans (by exact_mod_cast hlast)
  exact_mod_cast hr

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_signedDisplays
#print axioms OMA.CoinAnalytic489584.sum_grid_words_le_signedDisplays
#print axioms OMA.CoinAnalytic489584.eventual_signedDisplays_lower
