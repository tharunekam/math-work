import W51MovingPairGrowth

/-! A finite modular score on any retained window gives a deadline
for every physical sequence of pair formations under a black wall. -/

namespace W51.WeightedReset
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth

def Law (width a b : Nat) (value : Nat → Nat) : Prop :=
  ∀ word, word<2^(width+11) →
    a*delay word+value (reset word)≤b+value word

theorem weighted (width a b : Nat) (value : Nat → Nat)
    (modular : ∀ w, value w=value (w%2^width)) (law : Law width a b value)
    (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    a*delay (sample s A c)+value (snapshot width s (A+delay (sample s A c)) (c+2))≤
      b+value (snapshot width s A c) := by
  let initial := snapshot width s A c
  let following := snapshot width s (A+delay (sample s A c)) (c+2)
  have eq : following%2^width=reset initial%2^width := next_prefix width s update A c black
  have readout : value following=value (reset initial) :=
    (modular following).trans ((congrArg value eq).trans (modular (reset initial)).symm)
  have short : initial<2^(width+11) :=
    packed_bound (fun j => s A (c+((j+1 : Nat) : Int))) (width+11) 0
  have step := law initial short
  have clock : delay initial=delay (sample s A c) := snapshot_delay width s A c
  rw [clock,←readout] at step
  exact step

private theorem path (a b : Nat) (value waits : Nat → Nat)
    (step : ∀ k, a*waits k+value (k+1)≤b+value k) (n : Nat) :
    a*W51.PairPotential.elapsed waits n+value n≤b*n+value 0 := by
  induction n with
  | zero => simp [W51.PairPotential.elapsed]
  | succ n ih =>
    have next := step n
    rw [W51.PairPotential.elapsed,Nat.mul_add,Nat.mul_succ]
    omega

theorem deadline (width a b cap : Nat) (apos : 0<a) (value : Nat → Nat)
    (modular : ∀ w, value w=value (w%2^width)) (bounded : ∀ w, value w≤cap)
    (law : Law width a b value) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (n : Nat) :
    arrival s A c n≤A+(b*n+cap)/a := by
  let state (k : Nat) := snapshot width s (arrival s A c k) (c+2*(k : Int))
  let waits (k : Nat) := delay (sample s (arrival s A c k) (c+2*(k : Int)))
  have localLaw (k : Nat) : a*waits k+value (state (k+1))≤b+value (state k) := by
    have step := weighted width a b value modular law s update (arrival s A c k) (c+2*(k : Int))
      (fun h _ => boundary s update A c wall k (arrival s A c k+h) (by omega))
    rw [show c+2*(k : Int)+2=c+2*((k+1 : Nat) : Int) by omega] at step
    exact step
  have clock (k : Nat) : arrival s A c k=A+W51.PairPotential.elapsed waits k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change arrival s A c k+waits k=A+(W51.PairPotential.elapsed waits k+waits k)
      rw [ih,Nat.add_assoc]
  have sum := path a b (fun k => value (state k)) waits localLaw n
  have bound := bounded (state 0)
  change a*W51.PairPotential.elapsed waits n+value (state n)≤b*n+value (state 0) at sum
  have total : a*W51.PairPotential.elapsed waits n≤b*n+cap := by omega
  have div : W51.PairPotential.elapsed waits n≤(b*n+cap)/a :=
    (Nat.le_div_iff_mul_le apos).mpr (by
      rw [Nat.mul_comm (W51.PairPotential.elapsed waits n) a]
      exact total)
  rw [clock]
  exact Nat.add_le_add_left div A

theorem permanent_pair (width a b cap : Nat) (apos : 0<a) (value : Nat → Nat)
    (modular : ∀ w, value w=value (w%2^width)) (bounded : ∀ w, value w≤cap)
    (law : Law width a b value) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (n t : Nat)
    (late : A+(b*(n+1)+cap)/a≤t) :
    s t (c+2*(n : Int)+1)=false ∧ s t (c+2*(n : Int)+2)=true :=
  settled s update A c wall n t
    (Nat.le_trans (W51.WeightedReset.deadline width a b cap apos value modular bounded law s update A c wall (n+1)) late)

#print axioms Law
#print axioms weighted
#print axioms deadline
#print axioms permanent_pair
end W51.WeightedReset
