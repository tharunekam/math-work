import W51MovingPairGrowth
import W51TwentyPotential

/-! The twenty-cell weighted law transfers from a finite certificate to
arbitrary physical Rule 30 evolutions. Successive arrivals use the same
seven-bit delay as the eighteen-cell construction. -/

namespace W51.TwentyTransfer
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.TwentyPotential

def FiniteLaw : Prop :=
  ∀ word, word<2^31 → 11*delay word+potential (reset word)≤95+potential word

theorem weighted (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    11*delay (sample s A c)+potential (snapshot 20 s (A+delay (sample s A c)) (c+2))≤
      95+potential (snapshot 20 s A c) := by
  let initial := snapshot 20 s A c
  let following := snapshot 20 s (A+delay (sample s A c)) (c+2)
  have eq : following%2^20=reset initial%2^20 := next_prefix 20 s update A c black
  have readout : potential following=potential (reset initial) :=
    (potential_mod following).trans ((congrArg potential eq).trans
      (potential_mod (reset initial)).symm)
  have short : initial<2^31 :=
    packed_bound (fun j => s A (c+((j+1 : Nat) : Int))) 31 0
  have step := law initial short
  have clock : delay initial=delay (sample s A c) := snapshot_delay 20 s A c
  rw [clock,←readout] at step
  exact step

theorem deadline (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (wall : ∀ t, A≤t → s t c=true) (n : Nat) :
    arrival s A c n≤A+(95*n+18)/11 := by
  let state (k : Nat) := snapshot 20 s (arrival s A c k) (c+2*(k : Int))
  let waits (k : Nat) := delay (sample s (arrival s A c k) (c+2*(k : Int)))
  have localLaw (k : Nat) :
      11*waits k+potential (state (k+1))≤95+potential (state k) := by
    have step := weighted law s update (arrival s A c k) (c+2*(k : Int))
      (fun h _ => boundary s update A c wall k (arrival s A c k+h) (by omega))
    rw [show c+2*(k : Int)+2=c+2*((k+1 : Nat) : Int) by omega] at step
    exact step
  have clock (k : Nat) : arrival s A c k=A+elapsed waits k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change arrival s A c k+waits k=A+(elapsed waits k+waits k)
      rw [ih,Nat.add_assoc]
  have total := elapsed_bound state waits localLaw n
  rw [clock]
  omega

theorem permanent_pair (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (wall : ∀ t, A≤t → s t c=true) (n t : Nat)
    (late : A+(95*(n+1)+18)/11≤t) :
    s t (c+2*(n : Int)+1)=false ∧ s t (c+2*(n : Int)+2)=true :=
  settled s update A c wall n t (Nat.le_trans (W51.TwentyTransfer.deadline law s update A c wall (n+1)) late)

#print axioms FiniteLaw
#print axioms weighted
#print axioms deadline
#print axioms permanent_pair
end W51.TwentyTransfer
