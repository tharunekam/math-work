import WitegDyadicDirective
import WitegRegions
namespace WitegDyadicRegions
open WitegForest WitegStrictPools WitegDirective WitegRawTerminals WitegDyadicDirective WitegRegions
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def masked (c : Config) (p : Packet) (halt : Nat → State → Option Nat) (depth : Nat) : State → Nat → Option Nat :=
  Nat.rec (motive:=fun _ => State → Nat → Option Nat) (fun _ _ => none)
    (fun d go s bits => forceState s fun state =>
       match halt (d+1) state with
       | some tail => some tail
       | none => forceNat (bits/9) fun tail =>
         match WitegDyadicDirective.act c p state (bits%9) with
         | .failed => none | .done => some tail | .next xs => children go xs tail) depth

theorem masked_sound (c : Config) (p : Packet) (hp : Bounds c p) (halt : Nat → State → Option Nat)
    (halt_ok : ∀d s v, halt d s=some v → (WitegForest.visit c d s).unresolved=0)
    (d : Nat) (s : State) (a b : Nat) (h : masked c p halt d s a = some b) :
    (WitegForest.visit c d s).unresolved=0 := by
  induction d generalizing s a b with
  | zero => change none=some b at h; contradiction
  | succ d ih =>
    change forceState s (fun state => match halt (d+1) state with
       | some tail => some tail | none => forceNat (a/9) fun tail => match WitegDyadicDirective.act c p state (a%9) with
        | .failed => none | .done => some tail | .next xs => children (masked c p halt d) xs tail) = some b at h
    simp only [forceState_eq,forceNat_eq] at h
    cases hh : halt (d+1) s with
    | some finish => exact halt_ok _ _ _ hh
    | none =>
      rw [hh] at h
      have good := act_sound c p hp s d (a%9)
      cases hc : WitegDyadicDirective.act c p s (a%9) with
      | failed => simp only [hc] at h; contradiction
      | done => simpa only [hc,accepts] using good
      | next xs =>
        rw [hc] at good h
        exact good (children_sound c d _ ih xs _ b h)


def verify (c : Config) (p : Packet) (g : Gate) (gs : List Gate) (start : Nat) :=
  forceConfig c fun norm => masked norm p (lookup gs) g.depth g.state start == some g.finish

theorem region (c : Config) (p : Packet) (hp : Bounds c p) (g : Gate) (gs : List Gate) (start : Nat)
    (children : valid c gs) (h : verify c p g gs start = true) : (visit c g.depth g.state).unresolved=0 := by
  simp only [verify,forceConfig_eq,beq_iff_eq] at h
  exact masked_sound c p hp _ (lookup_sound c _ children) _ _ _ _ h

theorem packet_bound (w e cut : Nat) (m : Mode) (p : Packet) (heq : table w e cut = p)
    (hw : 0 < w) (hc : 4 < cut) (ht : 0 < (makeConfig w e m).tailCap.den) :
    Bounds (makeConfig w e m) p := by
  intro L hL
  rw [← heq,value_eq]
  exact WitegTerminalTable.table_bound _ _ _ _ _ hw hL hc ht

def same (a b : Packet) :=
  decide (a.small=b.small ∧ a.major.num=b.major.num ∧ a.major.den=b.major.den)

theorem packet_eq {a b : Packet} (h : same a b = true) : a=b := by
  cases a with | mk xs x =>
    cases b with | mk ys y =>
      cases x
      cases y
      simp only [same,decide_eq_true_eq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl

#print axioms region
#print axioms packet_bound
end WitegDyadicRegions
