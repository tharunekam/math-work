import W51EvenWall60Bounds

/-! The zero-wall finite upper bound transfers to Hee-San's R2 forced
western half. Before an isolated-black driver violates the black-time
law its forcing is invisible at index zero. This finite-prefix argument
retains the first witness time. -/
namespace W51.EvenWallR2

open W51.ForcedHalf W51.EvenWall60Bounds W51.EvenWall60Blocks

/-- A driver may be erased through time K whenever its black values
occur at times with a black boundary observation. -/
theorem erase_until {w X} (ex : Evolves w X) (K : Nat)
    (active : ∀ t, t<K → w t=true → X t 0=true) (t j : Nat) (ht : t≤K) :
    simulate (fun _ => false) (X 0) t j=X t j := by
  let Y := simulate (fun _ => false) (X 0)
  have ey := simulate_evolves (fun _ => false) (X 0)
  change Y t j=X t j
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have earlier : t≤K := by omega
    cases j with
    | zero =>
      change Y (t+1) 0=X (t+1) 0
      rw [ey.1,ex.1,ih 1 earlier,ih 0 earlier]
      cases wv : w t with
      | false => rfl
      | true => rw [active t (by omega) wv]
    | succ j =>
      rw [ey.2,ex.2,ih (j+2) earlier,ih (j+1) earlier,ih j earlier]

/-- Among the first 115 observations an isolated driver which is
black on even indices has a genuine R2 witness whenever the initial
western support lies in the first 60 sites. -/
theorem even_witness (all : Chunks 0 4096) {w X} (ex : Evolves w X)
    (finite : ∀ j, 60≤j → X 0 j=false)
    (even : ∀ t, t≤114 → t%2=0 → w t=true)
    (isolated : ∀ t, w t=true → w (t+1)=false) :
    ∃ t, t≤114 ∧ w t=true ∧ X t 0=w (t+1) := by
  apply Classical.byContradiction
  intro no
  have active (t : Nat) (ht : t≤114) (hb : w t=true) : X t 0=true := by
    cases v : X t 0 with
    | false => exact False.elim (no ⟨t,ht,hb,v.trans (isolated t hb).symm⟩)
    | true => rfl
  obtain ⟨t,ht,he,white⟩ := deadline all (simulate_evolves (fun _ => false) (X 0)) finite
  have erase := erase_until ex 114 (fun i hi => active i (by omega)) t 0 ht
  rw [erase,active t ht (even t ht he)] at white
  contradiction

private theorem phase2 {w : Nat → Bool} (period : ∀ t, w (t+2)=w t) (a k : Nat) :
    w (a+2*k)=w a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show a+2*(k+1)=a+2*k+2 by omega,period,ih]

private theorem shifted {w X} (ex : Evolves w X) (a : Nat) :
    Evolves (fun t => w (a+t)) (fun t j => X (a+t) j) :=
  ⟨fun t => by simpa only [Nat.add_assoc] using ex.1 (a+t),
   fun t j => by simpa only [Nat.add_assoc] using ex.2 (a+t) j⟩

/-- One width is spent when the first black phase occurs at time one.
Both possible phases of an isolated period-two driver are included. -/
theorem either_phase (all : Chunks 0 4096) {w X} (ex : Evolves w X)
    (period : ∀ t, w (t+2)=w t) (someBlack : ∃ t, w t=true)
    (isolated : ∀ t, w t=true → w (t+1)=false)
    (finite : ∀ j, 59≤j → X 0 j=false) :
    ∃ t, t≤115 ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨s,hs⟩ := someBlack
  let a := s%2
  have ha : a≤1 := by dsimp [a]; omega
  have start : w a=true := by
    have same := phase2 period a (s/2)
    rw [show a+2*(s/2)=s by dsimp [a]; omega] at same
    exact same.symm.trans hs
  have finiteA (j : Nat) (hj : 60≤j) : X a j=false := by
    by_cases h : a=0
    · rw [h,finite j (by omega)]
    · obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
      rw [show a=0+1 by omega,ex.2,finite (k+2) (by omega),finite (k+1) (by omega),finite k (by omega)] <;> rfl
  have even (t : Nat) (_ : t≤114) (he : t%2=0) : w (a+t)=true := by
    rw [show a+t=a+2*(t/2) by omega,phase2 period,start]
  obtain ⟨t,ht,hb,hit⟩ := even_witness all (shifted ex a) finiteA even
    (fun u h => by simpa only [Nat.add_assoc] using isolated (a+u) h)
  refine ⟨a+t,by omega,hb,?_⟩
  simpa only [Nat.add_assoc] using hit

#print axioms erase_until
#print axioms even_witness
#print axioms either_phase
end W51.EvenWallR2
