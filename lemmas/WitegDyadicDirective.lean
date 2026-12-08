import WitegRawTerminals
namespace WitegDyadicDirective
open WitegForest WitegRawProducts WitegRawTerminals WitegDirective WitegStrictPools
open WitegRejectedDispatch WitegRejectedHorizon

abbrev Bounds (c : Config) (p : Packet) :=
  ∀ L, 2 ≤ L → Fraction.value (terminalCap c L) ≤ Fraction.value (valueAt c.tailCap p L)

def test (c : Config) (p : Packet) (s : State) (L k : Nat) : Bool :=
  forceFraction (valueAt c.tailCap p L) fun t =>
  forceFraction (shortRaw c L s.tags k) fun a =>
  forceFraction (raw s.ratio (raw c.base (raw t a))) fun z =>
    decide (2 ≤ L ∧ 0 < c.tailCap.den ∧ 0 < s.ratio.den ∧ 0 < c.base.den ∧ 0 < z.den) && z.lt target

theorem test_good (c : Config) (p : Packet) (hp : Bounds c p) (s : State) (d L k : Nat)
    (hj : jumpOf s = L) (h : test c p s L k = true) : (visit c (d+1) s).unresolved=0 := by
  simp only [test,forceFraction_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,ht,hr,hb,hz⟩,hu⟩ := h
  have small := (Fraction.value_lt hz (by decide)).mp hu
  simp only [raw_value,scaled_value (short_scales c L s.tags k)] at small
  exact WitegTerminalTable.prune c s d L k _ hj hl ht (hp L hl) hr hb small

def act (c : Config) (p : Packet) (s : State) (digit : Nat) : Command :=
  if digit<2 then action c s digit else
    forceNat (jumpOf s) fun L => if test c p s L (digit-2) then .done else .failed

theorem act_sound (c : Config) (p : Packet) (hp : Bounds c p) (s : State) (d digit : Nat) :
    accepts c s d (act c p s digit) := by
  simp only [act,forceNat_eq]
  split
  · exact action_sound _ _ _ _
  · cases h : test c p s (jumpOf s) (digit-2) with
    | false => trivial
    | true => exact test_good _ _ hp _ _ _ _ rfl h

def decode (c : Config) (p : Packet) (depth : Nat) : State → Nat → Option Nat :=
  Nat.rec (motive:=fun _ => State → Nat → Option Nat) (fun _ _ => none)
    (fun _ go s bits => forceState s fun state => forceNat (bits/9) fun tail =>
       match act c p state (bits%9) with
       | .failed => none | .done => some tail | .next xs => children go xs tail) depth

theorem closes (c : Config) (p : Packet) (hp : Bounds c p) (d : Nat) (s : State) (a b : Nat)
    (h : decode c p d s a = some b) : (visit c d s).unresolved=0 := by
  induction d generalizing s a b with
  | zero => change none=some b at h; contradiction
  | succ d ih =>
    change forceState s (fun state => forceNat (a/9) fun tail => match act c p state (a%9) with
        | .failed => none | .done => some tail | .next xs => children (decode c p d) xs tail) = some b at h
    simp only [forceState_eq,forceNat_eq] at h
    have good := act_sound c p hp s d (a%9)
    cases hc : act c p s (a%9) with
    | failed => simp only [hc] at h; contradiction
    | done => simpa only [hc,accepts] using good
    | next xs =>
      rw [hc] at good h
      exact good (children_sound c d _ ih xs _ b h)

def forceConfig {α : Type} (c : Config) (f : Config → α) :=
  forceNat c.w fun w => forceNat c.Z fun z => WitegComputedConfig.forceBool c.residue fun residue =>
  forceFraction c.base fun base => forceFraction c.tailCap fun tc =>
    f {c with w:=w,Z:=z,residue:=residue,base:=base,tailCap:=tc}

theorem forceConfig_eq {α : Type} (c : Config) (f : Config → α) : forceConfig c f = f c := by
  simp only [forceConfig,forceNat_eq,forceFraction_eq,WitegComputedConfig.forceBool_eq]

def forcePacket {α : Type} (p : Packet) (f : Packet → α) :=
  forceList p.small fun xs => forceFraction p.major fun b => f ⟨xs,b⟩

theorem forcePacket_eq {α : Type} (p : Packet) (f : Packet → α) : forcePacket p f = f p := by
  simp only [forcePacket,forceList_eq,forceFraction_eq]

def verify (w e : Nat) (m : Mode) (cut bits : Nat) : Bool :=
  forceConfig (makeConfig w e m) fun c =>
  forcePacket (table w e cut) fun p =>
  c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
    (decode c p (e+2) ⟨2048,[31,223,607],Fraction.one⟩ bits == some 0)

theorem sound (w e : Nat) (m : Mode) (cut bits : Nat) (h : verify w e m cut bits = true) :
    (searchMode w e m).unresolved=0 := by
  simp only [verify,forceConfig_eq,forcePacket_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨valid,hw,hc,ht⟩,closed⟩ := h
  apply search_closed rfl valid
  apply closes _ (table w e cut) _ _ _ _ _ closed
  intro L hL
  rw [value_eq]
  exact WitegTerminalTable.table_bound _ _ _ _ _ hw hL hc ht

#print axioms sound
end WitegDyadicDirective
