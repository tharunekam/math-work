
section
namespace WitegDecodedTransport
open WitegForest

def runDecoded (mode : Mode) (w : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (cut, code) => WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode (2 ^ cut) code

def verifyWith {α : Type} (test : Nat → α → Bool) : List Nat → List α → Bool
  | [], [] => true
  | w :: ws, x :: xs => test w x && verifyWith test ws xs
  | _, _ => false

end WitegDecodedTransport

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

end WitegPruneTransport

namespace StreamRelabel324f
open WitegForest WitegPricesRun WitegDirective

def mark (d : Nat) : Nat := if d < 2 then d else 8

inductive Rel : Nat → Nat → Prop
  | zero : Rel 0 0
  | digit (d : Nat) (hd : d < 9) {a b : Nat} (h : Rel a b) :
      Rel (d + 9*a) (mark d + 9*b)

theorem mark_lt (d : Nat) : mark d < 9 := by
  unfold mark
  split <;> omega

theorem Rel.head {a b : Nat} (h : Rel a b) : b % 9 = mark (a % 9) := by
  cases h with
  | zero => rfl
  | digit d hd t =>
    have hm := mark_lt d
    rw [show (d + 9 * _) % 9 = d by omega]
    omega

theorem Rel.tail {a b : Nat} (h : Rel a b) : Rel (a/9) (b/9) := by
  cases h with
  | zero => exact Rel.zero
  | @digit d hd a b t =>
    have hm := mark_lt d
    simpa only [show (d + 9*a)/9=a by omega, show (mark d + 9*b)/9=b by omega] using t

theorem Rel.zero_right {a b : Nat} (h : Rel a b) (ha : a = 0) : b = 0 := by
  induction h with
  | zero => rfl
  | digit d hd h ih =>
    have dz : d = 0 := by omega
    have bz := ih (by omega)
    simp [dz,bz,mark]

def normalizeAux : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => mark (a%9) + 9 * normalizeAux n (a/9)

theorem rel_of_normalize (n a : Nat) (h : a / 9^n = 0) : Rel a (normalizeAux n a) := by
  induction n generalizing a with
  | zero =>
    have az : a = 0 := by simpa using h
    subst a
    exact Rel.zero
  | succ n ih =>
    have ht : (a/9) / 9^n = 0 := by simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_comm] using h
    have hr := Rel.digit (a%9) (Nat.mod_lt _ (by decide)) (ih (a/9) ht)
    rw [Nat.mod_add_div] at hr
    exact hr



def Sim (f g : State → Nat → Option Nat) : Prop :=
  ∀ s a b z, Rel a b → f s a = some z → ∃ z', Rel z z' ∧ g s b = some z'

theorem mapChildren {f g : State → Nat → Option Nat} (h : Sim f g)
    (xs : List (Option State)) (a b z : Nat) (ab : Rel a b)
    (hx : children f xs a = some z) : ∃ z', Rel z z' ∧ children g xs b = some z' := by
  induction xs generalizing a b with
  | nil =>
    have az : a = z := Option.some.inj hx
    exact ⟨b,az ▸ ab,rfl⟩
  | cons s xs ih =>
    cases s with
    | none => simp [children] at hx
    | some s =>
      cases hf : f s a with
      | none => simp [children,hf] at hx
      | some mid =>
        have rest : children f xs mid = some z := by simpa [children,hf] using hx
        obtain ⟨mid', related, hg⟩ := h s a b mid ab hf
        obtain ⟨z', final, hz⟩ := ih mid mid' related rest
        exact ⟨z',final,by simpa only [children,hg] using hz⟩

theorem decode_sim (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (keep : ∀ s d, d < 9 → action F price c s d ≠ .failed →
        action F price c s (mark d) = action F price c s d)
    (depth : Nat) : Sim (decode F price c depth) (decode F price c depth) := by
  induction depth with
  | zero =>
    intro s a b z ab hx
    change none = some z at hx
    contradiction
  | succ depth ih =>
    intro s a b z ab hx
    let go := decode F price c depth
    have unfold_step (x : Nat) :
        decode F price c (depth+1) s x =
          (match action F price c s (x%9) with
           | .failed => none | .done => some (x/9) | .next xs => children go xs (x/9)) := by
      change WitegStrictPools.forceState s (fun t =>
        WitegStrictPools.forceNat (x/9) fun tail =>
          match action F price c t (x%9) with
          | .failed => none | .done => some tail | .next ys => children go ys tail) = _
      rw [WitegStrictPools.forceState_eq, WitegStrictPools.forceNat_eq]
    rw [unfold_step] at hx
    cases hc : action F price c s (a%9) with
    | failed => simp [hc] at hx
    | done =>
      have hnew := keep s (a%9) (Nat.mod_lt _ (by decide)) (by simp [hc])
      rw [hc,←ab.head] at hnew
      have az : a/9 = z := Option.some.inj (by simpa [hc] using hx)
      exact ⟨b/9,az ▸ ab.tail,by rw [unfold_step,hnew]⟩
    | next xs =>
      have hnew := keep s (a%9) (Nat.mod_lt _ (by decide)) (by simp [hc])
      rw [hc,←ab.head] at hnew
      obtain ⟨z', rel, finish⟩ := mapChildren ih xs (a/9) (b/9) z ab.tail (by simpa [hc] using hx)
      exact ⟨z',rel,by simpa [unfold_step,hnew] using finish⟩

end StreamRelabel324f

namespace StreamRelabel324f
open WitegForest WitegPricesRun WitegDirective

def Widens (F : Nat → Nat → Bool) : Prop :=
  ∀ price c s d, 2 ≤ d → d < 9 → action F price c s d = .done →
    action F price c s 8 = .done

theorem keeps_success (F : Nat → Nat → Bool) (h : Widens F) (price : Nat → Fraction)
    (c : Config) (s : State) (d : Nat) (hd : d < 9) (ok : action F price c s d ≠ .failed) :
    action F price c s (mark d) = action F price c s d := by
  by_cases low : d < 2
  · simp [mark,low]
  · rw [show mark d = 8 by simp [mark,low]]
    have bound : 2 ≤ d := by omega
    cases hc : action F price c s d with
    | failed => exact False.elim (ok hc)
    | done => exact h price c s d bound hd hc
    | next xs =>
      have nz : d ≠ 0 := by omega
      have no : d ≠ 1 := by omega
      simp only [action, if_neg nz, WitegStrictPools.forceNat_eq, if_neg no] at hc
      split at hc <;> contradiction

theorem run_rel {F : Nat → Nat → Bool} (wide : Widens F)
    {w e cut old new : Nat} {m : Mode} (ab : Rel old new)
    (ok : WitegDyadicSingle.run F w e m cut old = true) :
    WitegDyadicSingle.run F w e m cut new = true := by
  simp only [WitegDyadicSingle.run, WitegDyadicDirective.forceConfig_eq,
    WitegDyadicDirective.forcePacket_eq, WitegPriceCache.withTable_eq,
    Bool.and_eq_true, beq_iff_eq] at ok ⊢
  refine ⟨ok.1, ?_⟩
  obtain ⟨z, rz, hz⟩ := decode_sim F _ _ (keeps_success F wide _ _) (e+2) _ old new 0 ab ok.2
  simpa [rz.zero_right rfl] using hz

end StreamRelabel324f

namespace StreamRelabel324f
open WitegForest WitegDecodedTransport WitegNumericInstructions

theorem widens (F : Nat → Nat → Bool) : Widens F :=
  fun price c s d hd _ h => WitegPruneTransport.action_done_eight F price c s d hd h

theorem broaden_run {F : Nat → Nat → Bool} {w e cut old new : Nat} {m : Mode}
    (h : Rel old new) (ok : WitegDyadicSingle.run F w e m cut old = true) :
    WitegDyadicSingle.run F w e m cut new = true := run_rel (widens F) h ok

def Aligned (cell : Nat) (input : Option (Nat × Nat)) : Prop :=
  ∃ old, input = some (cell % 128, old) ∧ Rel old (expand (cell >>> 7))

def PairwiseInputs {α : Type} (decodeInput : α → Option (Nat × Nat)) : List Nat → List α → Prop
  | [], [] => True
  | c :: cs, x :: xs => Aligned c (decodeInput x) ∧ PairwiseInputs decodeInput cs xs
  | _, _ => False

theorem packed_of_accepted (m : Mode) (w cell : Nat) {input : Option (Nat × Nat)}
    (h : Aligned cell input) (ok : runDecoded m w input = true) : test m w cell = true := by
  obtain ⟨old,rfl,rel⟩ := h
  exact broaden_run rel ok

theorem verify_of_accepted {α : Type} (decodeInput : α → Option (Nat × Nat)) (m : Mode)
    (ws cs : List Nat) (xs : List α)
    (h : PairwiseInputs decodeInput cs xs)
    (ok : verifyWith (fun w x => runDecoded m w (decodeInput x)) ws xs = true) :
    verify m ws cs = true := by
  induction ws generalizing cs xs with
  | nil =>
    cases cs <;> cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases cs with
    | nil => cases xs <;> first | contradiction | simp [verifyWith] at ok
    | cons c cs =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        change (_ && _) = true at ok ⊢
        rw [Bool.and_eq_true] at ok ⊢
        exact ⟨packed_of_accepted m w c h.1 ok.1, ih cs xs h.2 ok.2⟩

end StreamRelabel324f
end
