import W51ForcedSingleton

namespace W51.ForcedSingletonLedger

open W51.ForcedWordTree

def radius : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 10
  | 7 => 19
  | 8 => 15
  | 9 => 18
  | 10 => 21
  | 11 => 32
  | 12 => 23
  | 13 => 37
  | 14 => 27
  | 15 => 29
  | 16 => 46
  | 17 => 49
  | 18 => 35
  | 19 => 36
  | 20 => 51
  | 21 => 63
  | 22 => 58
  | 23 => 45
  | 24 => 47
  | 25 => 65
  | _ => 0

def representative : Nat → Nat
  | 0 => 0
  | j+1 => 2^j

def horizon (p c : Nat) := if c=0 then radius p else 211

def test (p c : Nat) :=
  W51.ForcedWordTree.check p (representative c) (horizon p c+1-(p-1))

def Interval (p start count : Nat) := ∀ i : Fin count, test p (start+i.val)=true

theorem inside (p start count c : Nat) (ok : Interval p start count)
    (lower : start≤c) (upper : c<start+count) : test p c=true := by
  have pass := ok ⟨c-start,by omega⟩
  simpa only [show start+(c-start)=c by omega] using pass

theorem radii : ∀ p : Fin 26, 0<p.val → p.val-1≤radius p.val ∧ radius p.val≤211 := by
  decide +kernel

/-- Convert closed finite checks for the sentinel empty seed and all
positions inside its light cone to the sharp uniform physical bound. -/
theorem transfer (p : Nat) (pos : 0<p) (limit : p≤25)
    (cert : ∀ c, c≤radius p+1 → test p c=true) (w : Nat → Bool)
    (per : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (j : Nat)
    (X : Nat → Nat → Bool) (ex : W51.ForcedHalf.Evolves w X)
    (initial : ∀ i, X 0 i=(2^j : Nat).testBit i) : ∃ t, t≤211 ∧ w t=true ∧ X t 0=w (t+1) := by
  have h := radii ⟨p,by omega⟩ pos
  have empty := cert 0 (Nat.zero_le _)
  have localRows (i : Nat) (low : i≤radius p) :
      W51.ForcedWordTree.check p (2^i) (211+1-(p-1))=true := by
    have e := cert (i+1) (by omega)
    simpa only [test,representative,horizon,Nat.succ_ne_zero,if_false] using e
  obtain ⟨t,early,on,read⟩ := W51.ForcedSingleton.every_singleton p (radius p) 211 pos h.1 h.2
    empty localRows w per black j
  exact ⟨t,early,on,(W51.ForcedWordReduction.from_initial w X (2^j) ex initial t 0).trans read⟩

private theorem at_211 : tail 23 16 1 211 (W51.ForcedPacked.rows (W51.ForcedWordReduction.digit 23 16) 2 211)=true := by
  decide +kernel

private theorem before_211 : tail 23 16 211 0 2=false := by decide +kernel

/-- The singleton at position one and the phase-four period-23 pulse
first meet at age 211. -/
theorem extremizer : WitnessAt 23 16 2 211 ∧ ∀ t, t<211 → ¬WitnessAt 23 16 2 t := by
  obtain ⟨j,lo,hi,hit⟩ := (tail_iff 23 16 2 1 211).mp at_211
  have eq : j=211 := by omega
  subst j
  refine ⟨hit,?_⟩
  intro t early seen
  have bad := (tail_iff 23 16 2 211 0).mpr ⟨t,Nat.zero_le _,by omega,seen⟩
  change tail 23 16 211 0 2=true at bad
  rw [before_211] at bad
  contradiction

#print axioms inside
#print axioms radii
#print axioms transfer
#print axioms extremizer
end W51.ForcedSingletonLedger
