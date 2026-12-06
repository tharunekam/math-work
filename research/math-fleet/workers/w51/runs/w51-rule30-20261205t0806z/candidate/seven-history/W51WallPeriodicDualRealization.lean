import W51WallPeriodicDualCount

/-! A temporally periodic ternary state occurs in a full Rule 30
spacetime with that period exactly when it returns under the westward
map. One return suffices: cycle backwards to build all eastern columns
and forwards to build all western ones. The realizing full trajectory
is unique. -/
namespace W51.PeriodicDualRealization

open W51.PeriodicDual W51.PeriodicDualCount W51.WallPeriodicGap

private theorem add (m n : Nat) (q : State) :
    applyN move (m+n) q=applyN move n (applyN move m q) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg move ih

private theorem commute (m n : Nat) (q : State) :
    applyN move m (applyN move n q)=applyN move n (applyN move m q) := by
  rw [←add,←add,Nat.add_comm n m]

def east (d : Nat) (q : State) : Nat → State
  | 0 => q
  | n+1 => applyN move (d-1) (east d q n)

def layer (d : Nat) (q : State) : Int → State
  | .ofNat n => east d q n
  | .negSucc n => applyN move (n+1) q

private theorem eastern_return {d : Nat} {q : State} (back : applyN move d q=q) (n : Nat) :
    applyN move d (east d q n)=east d q n := by
  induction n with
  | zero => exact back
  | succ n ih =>
    change applyN move d (applyN move (d-1) (east d q n))=_
    exact (commute d (d-1) (east d q n)).trans (congrArg (applyN move (d-1)) ih)

theorem layer_orbit {d : Nat} {q : State} (pos : 0<d) (back : applyN move d q=q) :
    Orbit (layer d q) := by
  intro c
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show ((n+1:Nat):Int)-1=(n:Int) by omega]
      change east d q n=applyN move (d-1+1) (east d q n)
      rw [show d-1+1=d by omega]
      exact (eastern_return back n).symm
  | negSucc n =>
    rw [show Int.negSucc n-1=Int.negSucc (n+1) by omega]
    rfl

private theorem propagation {q : State} {p : Nat} (per : Periodic p q) :
    Periodic p (move q) := by
  intro t
  unfold move
  rw [show t+p+1=t+1+p by omega,per (t+1),per t]

private theorem clock_after {q : State} {p : Nat} (per : Periodic p q) (n : Nat) :
    Periodic p (applyN move n q) := by
  induction n with
  | zero => exact per
  | succ n ih => exact propagation ih

private theorem layer_clock {q : State} {p : Nat} (per : Periodic p q) (d : Nat) (c : Int) :
    Periodic p (layer d q c) := by
  cases c with
  | negSucc n => exact clock_after per (n+1)
  | ofNat n =>
    change Periodic p (east d q n)
    induction n with
    | zero => exact per
    | succ n ih => exact clock_after ih (d-1)

theorem realizes (p : Nat) (pos : 0<p) (q : State) :
    (∃ X : SpaceTime, W51.SevenHistory.Evolves X ∧ Clocks p X ∧ label X 0=q) ↔
    Periodic p q ∧ ∃ d, 0<d ∧ applyN move d q=q := by
  constructor
  · rintro ⟨X,ex,cx,rfl⟩
    obtain ⟨d,dp,_,hit⟩ := recurrent ex p pos cx 0
    refine ⟨?_,d,dp,hit⟩
    intro t
    unfold label
    rw [cx 0,cx (0+1)]
  · rintro ⟨per,d,dp,back⟩
    let S := layer d q
    have orb : Orbit S := layer_orbit dp back
    refine ⟨decode S,physical orb,?_,reconstruct orb 0⟩
    intro c t
    exact congrArg center (layer_clock per d c t)

theorem unique {p : Nat} (pos : 0<p) {X Y : SpaceTime}
    (ex : W51.SevenHistory.Evolves X) (ey : W51.SevenHistory.Evolves Y)
    (cx : Clocks p X) (cy : Clocks p Y) (same : label X 0=label Y 0) : X=Y :=
  determined ex ey p pos cx cy (congrArg (fun q => window q 0 p) same)

#print axioms layer_orbit
#print axioms realizes
#print axioms unique
end W51.PeriodicDualRealization
