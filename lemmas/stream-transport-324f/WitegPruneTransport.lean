import PureNumericDefault

namespace WitegPruneTransport
open WitegForest WitegDirective WitegFiniteAbundance WitegRejectedHorizon WitegRejectedDispatch
open WitegRawProducts WitegRawTerminals WitegStrictPools WitegRefinedPrices

private theorem candidate_lower (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) {p : Pair} (h : p ∈ WitegHotRun.cands F c L tags) : L ≤ p.1 := by
  rw [WitegSuperset.cands_eq] at h
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hd
  dsimp only at hi
  split at hi
  next cond =>
    obtain rfl := Option.some.inj hi
    exact cond.2.1
  next => contradiction

theorem floor_le_six (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) (q k : Nat) :
    WitegSuperset.floor F c L tags q k ≤ WitegSuperset.floor F c L tags q 6 := by
  let f := fun j => WitegHotRun.cands F c (L * 2 ^ j) tags
  let before := charges tags (((List.range 6).take k).flatMap f)
  let after := charges tags (((List.range 6).drop k).flatMap f)
  have splitList : before ++ after = charges tags ((List.range 6).flatMap f) := by
    unfold before after charges
    rw [← List.filterMap_append, ← List.flatMap_append, List.take_append_drop]
  have default_le : defaultFloor c L q ≤ L * 2 ^ 6 := by
    change min (64 * L) (2 * q * min L c.Z - 1) ≤ L * 64
    rw [Nat.mul_comm L]
    exact Nat.min_le_left ..
  have take_all : (List.range 6).take 6 = List.range 6 := by decide
  unfold WitegSuperset.floor
  rw [Nat.min_eq_right default_le, take_all]
  change floorFrom q (min (L * 2 ^ k) (defaultFloor c L q)) before ≤
    floorFrom q (defaultFloor c L q) (charges tags ((List.range 6).flatMap f))
  rw [← splitList]
  apply cutoff_le_full
  apply charged_lower
  intro p hp
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hp
  rw [List.range_eq_range', List.drop_range'] at hj
  have ge : k ≤ j := by simpa using (List.mem_range'_1.mp hj).1
  exact Nat.le_trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) ge))
    (candidate_lower F c _ tags hm)

private theorem positive {tags : List Nat} {f : Nat → Nat} (hf : ∀ q ∈ tags, 2 ≤ f q) :
    ∀ x ∈ tags.map (fun q => ceiling (f q)), 0 < x.den := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have := hf q hq
  change 0 < f q - 1
  omega

private theorem product_nonneg (xs : List Fraction) : 0 ≤ Fraction.ratProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.mul_nonneg (WitegRecordedBlock.nonnegative ..) ih

private theorem prices_antitone (tags : List Nat) (f g : Nat → Nat)
    (hf : ∀ q ∈ tags, 2 ≤ f q) (fg : ∀ q ∈ tags, f q ≤ g q) :
    Fraction.value (chargesPrice tags g) ≤ Fraction.value (chargesPrice tags f) := by
  unfold chargesPrice
  rw [Fraction.value_product _ (positive fun q h => Nat.le_trans (hf q h) (fg q h)),
      Fraction.value_product _ (positive hf)]
  induction tags with
  | nil => exact Rat.le_refl
  | cons q qs ih =>
    change Fraction.value (ceiling (g q)) * _ ≤ Fraction.value (ceiling (f q)) * _
    have hcap : Fraction.value (ceiling (g q)) ≤ Fraction.value (ceiling (f q)) := by
      simpa only [Fraction.value_eq_div, ceiling, cap] using
        cap_antitone (hf q (by simp)) (fg q (by simp))
    have rest := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
      (fun p hp => fg p (List.mem_cons_of_mem _ hp))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcap (product_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left rest (WitegRecordedBlock.nonnegative ..))

theorem cap_six_le (F : Nat → Nat → Bool) (c : Config) {L : Nat} (hL : 2 ≤ L)
    (tags : List Nat) (k : Nat) :
    Fraction.value (WitegSuperset.cap F c L tags 6) ≤
      Fraction.value (WitegSuperset.cap F c L tags k) := by
  apply prices_antitone
  · intro q _
    exact Nat.le_trans hL (Nat.le_max_left ..)
  · intro q _
    exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_max_left ..,Nat.le_trans (floor_le_six F c L tags q k) (Nat.le_max_right ..)⟩)
      (Nat.le_max_right ..)⟩

private theorem shortRaw_den (F : Nat → Nat → Bool) (c : Config) {L : Nat}
    (hL : 2 ≤ L) (tags : List Nat) (k : Nat) :
    0 < (WitegHotRun.shortRaw F c L tags k).den := by
  obtain ⟨a, ha, _, hd⟩ := WitegSuperset.raw_cap F c L tags k
  rw [hd]
  apply Nat.mul_pos ha
  apply (Fraction.product_rep _ _).stored_pos
  exact positive (fun _ _ => Nat.le_trans hL (Nat.le_max_left ..))

theorem canPrune_six (F : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (s : State) (L k : Nat) (h : WitegPricesRun.canPrune F price c s L k = true) :
    WitegPricesRun.canPrune F price c s L 6 = true := by
  simp only [WitegPricesRun.canPrune, forceFraction_eq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨guards, under⟩ := h
  obtain ⟨hl, hr, hb, ht⟩ := guards
  refine ⟨⟨hl, hr, hb, ht⟩, ?_⟩
  let factor := raw (raw (raw Fraction.one s.ratio) c.base) (price L)
  have pd : 0 < factor.den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < Fraction.one.den) hr) hb) ht
  have legal (j : Nat) : 0 < (raw factor (WitegHotRun.shortRaw F c L s.tags j)).den :=
    Nat.mul_pos pd (shortRaw_den F c hl s.tags j)
  have prev := (Fraction.value_lt (legal k) (by decide : 0 < target.den)).mp under
  apply (Fraction.value_lt (legal 6) (by decide : 0 < target.den)).mpr
  apply Rat.not_le.mp
  intro back
  apply Rat.not_le.mpr prev
  apply Rat.le_trans back
  simp only [raw_value, scaled_value (WitegSuperset.raw_cap F c L s.tags 6),
    scaled_value (WitegSuperset.raw_cap F c L s.tags k)]
  exact Rat.mul_le_mul_of_nonneg_left (cap_six_le F c hl s.tags k)
    (WitegRecordedBlock.nonnegative ..)

theorem action_done_eight (F : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (s : State) (digit : Nat) (hd : 2 ≤ digit)
    (h : WitegPricesRun.action F price c s digit = .done) :
    WitegPricesRun.action F price c s 8 = .done := by
  have h0 : digit ≠ 0 := by omega
  have h1 : digit ≠ 1 := by omega
  simp only [WitegPricesRun.action, forceNat_eq, if_neg h0, if_neg h1] at h
  cases hit : WitegPricesRun.canPrune F price c s (jumpOf s) (digit - 2) with
  | false => simp [hit] at h
  | true =>
    simp [WitegPricesRun.action, forceNat_eq, canPrune_six F price c s _ _ hit]

#print axioms floor_le_six
#print axioms cap_six_le
#print axioms canPrune_six
#print axioms action_done_eight
end WitegPruneTransport
