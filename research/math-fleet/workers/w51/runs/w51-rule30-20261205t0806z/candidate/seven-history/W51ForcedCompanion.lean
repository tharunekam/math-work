import W51WhiteWallInteger

/-! Under an arbitrary temporal driver, replace the forcing with
an additive pulse on each consecutive black pair. The first time
the two integer rows separate is exactly one tick after the first
violation of Hee-San's black-time law. -/
namespace W51.ForcedCompanion
open W51.ForcedPacked W51.WhiteWallInteger W51.IsolatedDriver

def noise (b c : Bool) (x : Nat) := step x ^^^ (b && c).toNat

def companion (w : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => noise (w t) (w (t+1)) (companion w n t)

private theorem pulse_low (b : Bool) : b.toNat.testBit 0=b := by cases b <;> rfl

private theorem pulse_high (b : Bool) (j : Nat) : b.toNat.testBit (j+1)=false := by
  rw [Nat.testBit_succ]
  cases b <;> exact Nat.zero_testBit j

private theorem gate (a z b c : Bool) :
    (xor a (z || b)=xor (xor a (z || false)) (b && c)) ↔ (b=true → z≠c) := by
  cases a <;> cases z <;> cases b <;> cases c <;> simp_all

theorem same_step (b c : Bool) (x : Nat) :
    tick b x=noise b c x ↔ (b=true → x.testBit 0≠c) := by
  have low : (tick b x).testBit 0=xor (x.testBit 1) (x.testBit 0 || b) :=
    (physical (fun _ => b) x).1 0
  have autonom : (step x).testBit 0=xor (x.testBit 1) (x.testBit 0 || false) :=
    (integer_half x).1.1 0
  have pulsed : (noise b c x).testBit 0=xor (xor (x.testBit 1) (x.testBit 0 || false)) (b && c) := by
    rw [noise,Nat.testBit_xor,pulse_low,autonom]
  constructor
  · intro eq
    apply (gate _ _ _ _).mp
    rw [←low,←pulsed,eq]
  · intro avoids
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [low,pulsed]
      exact (gate _ _ _ _).mpr avoids
    | succ j =>
      have right : (step x).testBit (j+1)=
          xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) := (integer_half x).1.2 0 j
      have left : (tick b x).testBit (j+1)=
          xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) :=
        (physical (fun _ => b) x).2 0 j
      rw [noise,Nat.testBit_xor,pulse_high,left,right,Bool.xor_false]

/-- The two rows agree through time h exactly when every black
driver tick strictly before h obeys the avoidance law. -/
theorem through (w : Nat → Bool) (n h : Nat) :
    (∀ t, t≤h → rows w n t=companion w n t) ↔
      ∀ t, t<h → w t=true → cells w n t 0≠w (t+1) := by
  constructor
  · intro same t early
    have next := same (t+1) (by omega)
    change tick (w t) (rows w n t)=noise (w t) (w (t+1)) (companion w n t) at next
    rw [←same t (by omega)] at next
    exact (same_step _ _ _).mp next
  · intro avoids t early
    induction t with
    | zero => rfl
    | succ t ih =>
      change tick (w t) (rows w n t)=noise (w t) (w (t+1)) (companion w n t)
      rw [←ih (by omega)]
      exact (same_step _ _ _).mpr (avoids t (by omega))

theorem first_separation (w : Nat → Bool) (n h : Nat)
    (before : ∀ t, t<h → w t=true → cells w n t 0≠w (t+1))
    (on : w h=true) (hit : cells w n h 0=w (h+1)) :
    (∀ t, t≤h → rows w n t=companion w n t) ∧ rows w n (h+1)≠companion w n (h+1) := by
  have agreement := (through w n h).mpr before
  refine ⟨agreement,?_⟩
  intro later
  have extended (t : Nat) (early : t≤h+1) : rows w n t=companion w n t := by
    by_cases inside : t≤h
    · exact agreement t inside
    · have last : t=h+1 := by omega
      rw [last]
      exact later
  exact (through w n (h+1)).mp extended h (by omega) on hit

theorem separation_iff (w : Nat → Bool) (n : Nat) :
    (∃ t, rows w n t≠companion w n t) ↔ Witness w (cells w n) := by
  classical
  constructor
  · rintro ⟨h,diff⟩
    apply Classical.byContradiction
    intro no
    have agreement := (through w n h).mpr (fun t _ on eq => no ⟨t,on,eq⟩)
    exact diff (agreement h (Nat.le_refl _))
  · rintro ⟨h,on,hit⟩
    apply Classical.byContradiction
    intro no
    have agreement (t : Nat) (_ : t≤h+1) : rows w n t=companion w n t :=
      Classical.byContradiction (fun bad => no ⟨t,bad⟩)
    exact (through w n (h+1)).mp agreement h (by omega) on hit

#print axioms same_step
#print axioms through
#print axioms first_separation
#print axioms separation_iff
end W51.ForcedCompanion
