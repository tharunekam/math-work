import W51BlackWave

/-! Row agreement expands by two cells every two ticks along the moving
white endpoints. The resulting matched row gives a second interval by
the usual right-to-left causal cone argument. This is a core-Lean
formulation of published mathematics in Rule30PulseRelay.EchoGeometry
and Rule30SparseWhitePeriods.stair/determined. Their stated attribution
is preserved in research/black-shield/precedence.json. -/

namespace W51.WaveHorizon
open W51.SevenHistory W51.BlackWave

def Step (u : Nat → Nat → Bool) : Prop :=
  ∀ t p, u (t+1) (p+1)=xor (u t p) (u t (p+1) || u t (p+2))

def window (s : Nat → Int → Bool) (T : Nat) (c : Int) (t p : Nat) : Bool := s (T+t) (c+(p : Int))

theorem window_step (s : Nat → Int → Bool) (update : Evolves s) (T : Nat) (c : Int) :
    Step (window s T c) := by
  intro t p
  unfold window
  rw [show T+(t+1)=(T+t)+1 by omega,update,
    show c+((p+1 : Nat) : Int)-1=c+(p : Int) by omega,
    show c+((p+1 : Nat) : Int)+1=c+((p+2 : Nat) : Int) by omega]

def Pulse (u : Nat → Nat → Bool) (k : Nat) : Prop :=
  u (2*k) (2*k+1)=false ∧ u (2*k) (2*k+2)=true ∧
  u (2*k+1) (2*k+2)=true ∧ u (2*k+2) (2*k+2)=false

theorem pulse_at (s : Nat → Int → Bool) (update : Evolves s) (A r : Nat) (c : Int)
    (run : EndRun s A r c) (j k : Nat) (long : 7*j+2≤r) (hk : k<j) :
    Pulse (window s (A+r) c) k := by
  have h := release s update (A+9*k) (r-7*k) (c+2*(k : Int))
    (cascade s update A r c run k (by omega)) (by omega)
  have a : A+9*k+(r-7*k)=A+r+2*k := by omega
  rw [a,show A+r+2*k+1=A+r+(2*k+1) by omega,show A+r+2*k+2=A+r+(2*k+2) by omega,
    show c+2*(k : Int)+1=c+((2*k+1 : Nat) : Int) by omega,
    show c+2*(k : Int)+2=c+((2*k+2 : Nat) : Int) by omega] at h
  exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

private theorem bounded_step (u v : Nat → Nat → Bool) (hu : Step u) (hv : Step v)
    (wall : ∀ t, u t 0=v t 0) (t w : Nat) (before : ∀ p, p≤w → u t p=v t p)
    (edge : u (t+1) w=v (t+1) w) : ∀ p, p≤w → u (t+1) p=v (t+1) p := by
  intro p hp
  by_cases last : p=w
  · simpa only [last] using edge
  cases p with
  | zero => exact wall _
  | succ p => rw [hu,hv,before p (by omega),before (p+1) (by omega),before (p+2) (by omega)]

private theorem grow (u v : Nat → Nat → Bool) (hu : Step u) (hv : Step v) (wall : ∀ t, u t 0=v t 0)
    (j : Nat) (pu : ∀ k, k<j → Pulse u k) (pv : ∀ k, k<j → Pulse v k)
    (k : Nat) (hk : k≤j) :
    (∀ p, p≤2*k → u (2*k) p=v (2*k) p) ∧ (∀ t, t<2*k → u t 1=v t 1) := by
  induction k with
  | zero =>
    constructor
    · intro p hp
      obtain rfl : p=0 := by omega
      exact wall _
    · omega
  | succ k ih =>
    obtain ⟨old,history⟩ := ih (by omega)
    have a := pu k (by omega)
    have b := pv k (by omega)
    have now (p : Nat) (hp : p≤2*k+2) : u (2*k) p=v (2*k) p := by
      by_cases first : p≤2*k
      · exact old p first
      by_cases next : p=2*k+1
      · simpa only [next] using a.1.trans b.1.symm
      · have end_ : p=2*k+2 := by omega
        simpa only [end_] using a.2.1.trans b.2.1.symm
    have one := bounded_step u v hu hv wall (2*k) (2*k+2) now (a.2.2.1.trans b.2.2.1.symm)
    have two := bounded_step u v hu hv wall (2*k+1) (2*k+2) one (a.2.2.2.trans b.2.2.2.symm)
    rw [show 2*(k+1)=2*k+2 by omega]
    refine ⟨two,?_⟩
    intro t ht
    by_cases earlier : t<2*k
    · exact history t earlier
    by_cases even : t=2*k
    · simpa only [even] using now 1 (by omega)
    · have odd : t=2*k+1 := by omega
      simpa only [odd] using one 1 (by omega)

private theorem cone (u v : Nat → Nat → Bool) (hu : Step u) (hv : Step v) (wall : ∀ t, u t 0=v t 0)
    (T w : Nat) (row : ∀ p, p≤w → u T p=v T p) (a p : Nat) (inside : a+p≤w) :
    u (T+a) p=v (T+a) p := by
  induction a generalizing p with
  | zero => exact row p (by omega)
  | succ a ih =>
    cases p with
    | zero => exact wall _
    | succ p =>
      rw [show T+(a+1)=(T+a)+1 by omega,hu,hv,
        ih p (by omega),ih (p+1) (by omega),ih (p+2) (by omega)]

theorem agreement (u v : Nat → Nat → Bool) (hu : Step u) (hv : Step v) (wall : ∀ t, u t 0=v t 0)
    (j : Nat) (pu : ∀ k, k<j → Pulse u k) (pv : ∀ k, k<j → Pulse v k)
    (t : Nat) (ht : t<4*j) : u t 1=v t 1 := by
  obtain ⟨row,early⟩ := grow u v hu hv wall j pu pv j (by omega)
  by_cases before : t<2*j
  · exact early t before
  · have last := cone u v hu hv wall (2*j) (2*j) row (t-2*j) 1 (by omega)
    rwa [show 2*j+(t-2*j)=t by omega] at last

/-- Two genuine configurations subjected to a common driver after the
white endpoint have the same eastern trace for four ticks per pair. -/
theorem physical (s v : Nat → Int → Bool) (hs : Evolves s) (hv : Evolves v)
    (A B r j : Nat) (c d : Int) (rs : EndRun s A r c) (rv : EndRun v B r d)
    (long : 7*j+2≤r) (common : ∀ t, s (A+r+t) c=v (B+r+t) d)
    (t : Nat) (ht : t<4*j) : s (A+r+t) (c+1)=v (B+r+t) (d+1) := by
  exact agreement (window s (A+r) c) (window v (B+r) d)
    (window_step s hs _ _) (window_step v hv _ _) (fun n => by simpa only [window,Int.natCast_zero,Int.add_zero] using common n)
    j (fun k hk => pulse_at s hs A r c rs j k long hk) (fun k hk => pulse_at v hv B r d rv j k long hk) t ht

#print axioms window_step
#print axioms pulse_at
#print axioms agreement
#print axioms physical
end W51.WaveHorizon
