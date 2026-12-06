import W51MovingPair

/-! A bounded potential controls the total waiting time of successive
white-black pair resets under a permanently black boundary.
The finite transition inequality remains an explicit hypothesis. -/

namespace W51.MovingPairGrowth
open W51.SevenHistory W51.BlackPairDelay W51.PairPotential W51.MovingPair

def arrival (s : Nat → Int → Bool) (A : Nat) (c : Int) : Nat → Nat
  | 0 => A
  | n+1 =>
    let time := arrival s A c n
    time+delay (sample s time (c+2*(n : Int)))

private theorem persists (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (black : ∀ t, A≤t → s t c=true)
    (pair : s A (c+1)=false ∧ s A (c+2)=true) (h : Nat) :
    s (A+h) (c+1)=false ∧ s (A+h) (c+2)=true := by
  induction h with
  | zero => simpa only [Nat.add_zero] using pair
  | succ h ih =>
    constructor
    · rw [show A+(h+1)=A+h+1 by omega,update,
        show c+1-1=c by omega,show c+1+1=c+2 by omega,
        black (A+h) (by omega),ih.1,ih.2] <;> rfl
    · rw [show A+(h+1)=A+h+1 by omega,update,
        show c+2-1=c+1 by omega,ih.1,ih.2] <;> simp

theorem boundary (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (black : ∀ t, A≤t → s t c=true)
    (n t : Nat) (late : arrival s A c n≤t) :
    s t (c+2*(n : Int))=true := by
  induction n generalizing t with
  | zero =>
    simpa only [arrival,Int.natCast_zero,Int.mul_zero,Int.add_zero] using black t late
  | succ n ih =>
    let time := arrival s A c n
    let column := c+2*(n : Int)
    let wait := delay (sample s time column)
    have wall (u : Nat) (hu : time≤u) : s u column=true := ih u hu
    have pair := first_pair s update time column (fun h _ => wall (time+h) (by omega))
    have keep := persists s update (time+wait) column
      (fun u hu => wall u (by omega)) pair (t-(time+wait))
    change time+wait≤t at late
    rw [show time+wait+(t-(time+wait))=t by omega,
      show column+2=c+2*((n+1 : Nat) : Int) by dsimp [column]; omega] at keep
    exact keep.2

theorem settled (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (black : ∀ t, A≤t → s t c=true)
    (n t : Nat) (late : arrival s A c (n+1)≤t) :
    s t (c+2*(n : Int)+1)=false ∧ s t (c+2*(n : Int)+2)=true := by
  let time := arrival s A c n
  let column := c+2*(n : Int)
  let wait := delay (sample s time column)
  have wall (u : Nat) (hu : time≤u) : s u column=true :=
    boundary s update A c black n u hu
  have pair := first_pair s update time column (fun h _ => wall (time+h) (by omega))
  have keep := persists s update (time+wait) column
    (fun u hu => wall u (by omega)) pair (t-(time+wait))
  change time+wait≤t at late
  rwa [show time+wait+(t-(time+wait))=t by omega] at keep

theorem deadline (certificate : FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ t, A≤t → s t c=true) (n : Nat) :
    arrival s A c n≤A+(26*n+4)/3 := by
  let state (k : Nat) := sample s (arrival s A c k) (c+2*(k : Int))
  let waits (k : Nat) := delay (state k)
  have law (k : Nat) :
      3*waits k+potential (state (k+1))≤26+potential (state k) := by
    have step := physical_weighted certificate s update (arrival s A c k) (c+2*(k : Int))
      (fun h _ => boundary s update A c black k (arrival s A c k+h) (by omega))
    rw [show c+2*(k : Int)+2=c+2*((k+1 : Nat) : Int) by omega] at step
    exact step
  have clock (k : Nat) : arrival s A c k=A+elapsed waits k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change arrival s A c k+waits k=A+(elapsed waits k+waits k)
      rw [ih,Nat.add_assoc]
  have total := elapsed_bound state waits law n
  rw [clock]
  omega

/-- Every pair remains formed after the uniform potential deadline. -/
theorem permanent_pair (certificate : FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ t, A≤t → s t c=true) (n t : Nat)
    (late : A+(26*(n+1)+4)/3≤t) :
    s t (c+2*(n : Int)+1)=false ∧ s t (c+2*(n : Int)+2)=true := by
  exact settled s update A c black n t
    (Nat.le_trans (deadline certificate s update A c black (n+1)) late)

#print axioms arrival
#print axioms boundary
#print axioms settled
#print axioms deadline
#print axioms permanent_pair
end W51.MovingPairGrowth
