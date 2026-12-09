import WitegDyadicFast
import WitegSupersetPrune
import WitegSingleExceptions
namespace WitegDyadicSingle
open WitegForest WitegRejectedDispatch WitegRawProducts WitegRawTerminals WitegDyadicDirective
open WitegDirective WitegStrictPools WitegRegions
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem nonnegative (x : Fraction) : 0 ≤ Fraction.value x := WitegRecordedBlock.nonnegative ..

private theorem positive_of_lt {x : Fraction} (h : x.lt target = true) : 0 < x.den := by
  apply Nat.pos_of_ne_zero
  intro z
  simp [Fraction.lt,z] at h

theorem prune_sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (c : Config) (s : State) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price)
    (hp : 0 < c.tailCap.den) (d L k : Nat) (j : jumpOf s = L)
    (h : WitegPricesRun.canPrune P price c s L k = true) : (visit c (d+1) s).unresolved=0 := by
  simp only [WitegPricesRun.canPrune,forceFraction_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hL,hr,hb,_⟩,under⟩ := h
  have v := (Fraction.value_lt (positive_of_lt under) (by decide)).mp under
  have unit : Fraction.value Fraction.one = 1 := by decide +kernel
  simp only [raw_value,unit,Rat.one_mul,scaled_value (WitegSuperset.raw_cap P c L s.tags k),Rat.mul_assoc] at v
  apply WitegTerminalTable.prune c s d L k _ j hL hp (up L hL) hr hb
  apply Rat.not_le.mp
  intro reverse
  apply Rat.not_le.mpr v
  apply Rat.le_trans reverse
  apply Rat.mul_le_mul_of_nonneg_left _ (nonnegative _)
  apply Rat.mul_le_mul_of_nonneg_left _ (nonnegative _)
  exact Rat.mul_le_mul_of_nonneg_left (WitegSuperset.cap_bound P cover c L hL s.tags k) (nonnegative _)

theorem act_sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true) (c : Config) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price) (hp : 0 < c.tailCap.den)
    (s : State) (d digit : Nat) : accepts c s d (WitegPricesRun.action P price c s digit) := by
  simp only [WitegPricesRun.action,forceNat_eq,forcePairs_eq]
  split
  · cases h : s.ratio.lt target with
    | false => exact visit_lower _ _ _ (lower_decision c s h)
    | true => trivial
  · split
    · cases h : cutoff c (jumpOf s) with
      | true => trivial
      | false => exact WitegSuperset.expand c s d _ _ rfl h (WitegSuperset.candidates_sub P cover ..)
    · cases h : WitegPricesRun.canPrune P price c s (jumpOf s) (digit-2) with
      | false => trivial
      | true => exact prune_sound P cover c s price up hp d _ _ rfl h

theorem closes (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true) (c : Config) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price) (hp : 0 < c.tailCap.den)
    (d : Nat) (s : State) (a b : Nat) (h : WitegPricesRun.decode P price c d s a = some b) :
    (visit c d s).unresolved=0 := by
  induction d generalizing s a b with
  | zero => change none=some b at h; contradiction
  | succ d ih =>
    change forceState s (fun state => forceNat (a/9) fun tail =>
      match WitegPricesRun.action P price c state (a%9) with
      | .failed => none | .done => some tail
      | .next xs => children (WitegPricesRun.decode P price c d) xs tail) = some b at h
    simp only [forceState_eq,forceNat_eq] at h
    have good := act_sound P cover c price up hp s d (a%9)
    cases hc : WitegPricesRun.action P price c s (a%9) with
    | failed => simp only [hc] at h; contradiction
    | done => simpa only [hc,accepts] using good
    | next xs =>
      rw [hc] at good h
      exact good (children_sound c d _ ih xs _ b h)


def run (P : Nat → Nat → Bool) (w e : Nat) (m : Mode) (cut code : Nat) :=
  forceConfig (makeConfig w e m) fun c => forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
    WitegPriceCache.withTable (valueAt c.tailCap p) 11 (e+2-11) fun price =>
      c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
      (WitegPricesRun.decode P price c (e+2) ⟨2048,[31,223,607],Fraction.one⟩ code == some 0)

theorem sound (P : Nat → Nat → Bool) (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (w e : Nat) (m : Mode) (cut code : Nat) (h : run P w e m cut code = true) :
    (searchMode w e m).unresolved=0 := by
  simp only [run,forceConfig_eq,forcePacket_eq,WitegDyadicFast.table_eq,WitegPriceCache.withTable_eq,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨valid,hw,hc,ht⟩,pass⟩ := h
  apply search_closed rfl valid
  apply closes P cover _ _ _ ht _ _ _ _ pass
  intro L hL
  rw [value_eq]
  exact WitegTerminalTable.table_bound _ _ _ _ _ hw hL hc ht

theorem guarded_sound (w e : Nat) (m : Mode) (cut code : Nat)
    (h : run WitegSingleExceptions.filter w e m cut code = true) :
    (searchMode w e m).unresolved=0 :=
  sound _ WitegSingleExceptions.necessary w e m cut code h

#print axioms sound
#print axioms guarded_sound
end WitegDyadicSingle
