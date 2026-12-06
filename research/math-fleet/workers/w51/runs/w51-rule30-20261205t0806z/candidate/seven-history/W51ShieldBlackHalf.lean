import W51ShieldIteration
import W51ShieldLightRay

/-! Realize the all-black half-line driver by a stationary alternating
western half. A ten-site block plus the remaining ordinary two-site
blocks gives the uniform full-black deadline 9n−⌊n/5⌋. -/

namespace W51.ShieldBlackHalf
open W51.SevenHistory W51.BlackWave W51.WaveHorizon W51.ShieldLightRay
open W51.ShieldRank W51.ShieldIteration

def full (u : Nat → Nat → Bool) (t : Nat) (i : Int) : Bool :=
  if i<0 then decide (i%2=0) else u t i.toNat

theorem east (u : Nat → Nat → Bool) (t p : Nat) : full u t (p : Int)=u t p := by
  have nonnegative : ¬(p : Int)<0 := by omega
  simp only [full,if_neg nonnegative,Int.toNat_natCast]

private theorem west (u : Nat → Nat → Bool) (wall : ∀ t, u t 0=true) (t : Nat)
    (i : Int) (hi : i≤0) : full u t i=decide (i%2=0) := by
  by_cases neg : i<0
  · simp only [full,if_pos neg]
  · obtain rfl : i=0 := by omega
    simp [full,wall]

private theorem stationary (i : Int) :
    decide (i%2=0)=xor (decide ((i-1)%2=0)) (decide (i%2=0) || decide ((i+1)%2=0)) := by
  by_cases even : i%2=0
  · have l : (i-1)%2≠0 := by omega
    have r : (i+1)%2≠0 := by omega
    simp [even,l,r]
  · have l : (i-1)%2=0 := by omega
    have r : (i+1)%2=0 := by omega
    simp [even,l,r]

theorem full_step (u : Nat → Nat → Bool) (hu : Step u) (wall : ∀ t, u t 0=true) :
    Evolves (full u) := by
  intro t i
  by_cases neg : i<0
  · rw [west u wall (t+1) i (by omega),west u wall t (i-1) (by omega),
      west u wall t i (by omega),west u wall t (i+1) (by omega)]
    exact stationary i
  by_cases z : i=0
  · subst i
    simp [full,wall]
  let p := (i-1).toNat
  have a : ((p : Int)+1)=i := by dsimp [p]; omega
  have l : i-1=(p : Int) := by omega
  have m : i=((p+1 : Nat) : Int) := by omega
  have r : i+1=((p+2 : Nat) : Int) := by omega
  rw [l,r,m,east,east,east,east]
  exact hu t p

theorem nine_chain (s : Nat → Int → Bool) (hs : Evolves s) (A : Nat) (c : Int)
    (wall : ∀ t, A≤t → s t c=true) (k : Nat) (pos : 0<k) (t : Nat) (ht : A+9*k≤t) :
    s t (c+2*(k : Int)-1)=false ∧ s t (c+2*(k : Int))=true := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    have drive (n : Nat) (hn : n<9) : s (t-9+n) (c+2*(k : Int))=true := by
      by_cases z : k=0
      · subst k; simpa using wall (t-9+n) (by omega)
      · exact (ih (by omega) (t-9+n) (by omega)).2
    have p := pair_nine s hs (t-9) (c+2*(k : Int)) drive
    rwa [show t-9+9=t by omega,show c+2*(k : Int)+1=c+2*((k+1 : Nat) : Int)-1 by omega,
      show c+2*(k : Int)+2=c+2*((k+1 : Nat) : Int) by omega] at p

def cost (n : Nat) := 9*n-n/5

/-- Evaluate the shield at the far end of any number of two-cell pairs. -/
theorem counterfactual (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (f : Nat → Bool) (k t : Nat) (late : cost (k+1)≤t) :
    black f t (2*k+1)=false ∧ black f t (2*k+2)=true := by
  let u := black f
  let s := full u
  have evolves : Evolves s := full_step u (black_step f) (black_zero f)
  have origin (t : Nat) : s t 0=true := (east u t 0).trans (black_zero f t)
  let q := (k+1)/5
  let m := (k+1)%5
  have split_ : 5*q+m=k+1 := Nat.div_add_mod _ _
  have enough : 44*q+9*m≤t := by dsimp [q,m,cost] at *; omega
  have base (z : Nat) (hz : 44*q≤z) (i : Nat) (hi : i<10*q) :
      u z (i+1)=(682 : Nat).testBit (i%10) := by
    have p := blocks_of_certificate rank check s evolves 0 0 q z hz
      (fun d _ => by simpa only [Nat.zero_add] using origin d) i hi
    simpa only [s,Nat.zero_add,Int.zero_add,east] using p
  have boundary (z : Nat) (hz : 44*q≤z) : s z ((10*q : Nat) : Int)=true := by
    by_cases zero : q=0
    · rw [zero]
      exact origin z
    · have h := base z hz (10*q-1) (by omega)
      rw [show 10*q-1+1=10*q by omega,show (10*q-1)%10=9 by omega] at h
      exact (east u z (10*q)).trans h
  by_cases empty : m=0
  · have a := base t (by omega) (2*k) (by omega)
    have b := base t (by omega) (2*k+1) (by omega)
    rw [show 2*k%10=8 by omega] at a
    rw [show (2*k+1)%10=9 by omega] at b
    exact ⟨a,b⟩
  · have last := nine_chain s evolves (44*q) ((10*q : Nat) : Int) boundary m (by omega) t enough
    rw [show ((10*q : Nat) : Int)+2*(m : Int)-1=((2*k+1 : Nat) : Int) by omega,
      show ((10*q : Nat) : Int)+2*(m : Int)=((2*k+2 : Nat) : Int) by omega] at last
    simpa only [s,east] using last

#print axioms east
#print axioms full_step
#print axioms nine_chain
#print axioms cost
#print axioms counterfactual
end W51.ShieldBlackHalf
