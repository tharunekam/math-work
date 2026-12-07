module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeCutoffs
public import W51DrivenBlock

@[expose] public section
namespace W51.SevenPhaseClock
open Ruliology.CellularAutomata.Rule30MassCounterexamples (feed feedTable)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (lanes)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs
  (strip advance mask strip_bit local_period localPin localG window)
open W51.DrivenBlock (Common capacity)

private theorem initial_mod (q w : Nat) : strip q w 0=strip (q%2^w) w 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [strip,mask,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  cases decide (2≤j) <;> cases decide (j-2<w) <;> cases q.testBit (j-2) <;> rfl

private theorem same_mod (q w : Nat) : ∀ t, strip q w t=strip (q%2^w) w t
  | 0 => initial_mod q w
  | t+1 => congrArg (advance w t) (same_mod q w t)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem nine_ground : ∀ y : Fin 512, strip y.val 9 448=strip y.val 9 0 := by decide +kernel

private theorem initial_return (q : Nat) : strip q 9 448=strip q 9 0 := by
  have short : q%2^9<512 := Nat.mod_lt _ (by decide)
  exact (same_mod q 9 448).trans ((nine_ground ⟨q%2^9,short⟩).trans (same_mod q 9 0).symm)

theorem nine_period (q t : Nat) : strip q 9 (t+448)=strip q 9 t := by
  induction t with
  | zero => exact initial_return q
  | succ t ih =>
    have step (x : Nat) : advance 9 (t+448) x=advance 9 t x := by
      unfold advance feed
      rw [show (t+448+1)%28=(t+1)%28 by omega]
    change advance 9 (t+448) (strip q 9 (t+448))=advance 9 t (strip q 9 t)
    rw [ih,step]

private theorem earlier_ground : ∀ y : Fin 16, y.val≠0 →
    strip 0 9 (28*y.val)≠strip 0 9 0 := by decide +kernel

/-- The zero-tail example realizes the universal 448-tick strip period on
the stroboscopic 28-tick phase section. -/
theorem sharp_nine (k : Nat) : strip 0 9 (28*k)=strip 0 9 0 ↔ k%16=0 := by
  have mult (t m : Nat) : strip 0 9 (t+448*m)=strip 0 9 t := by
    induction m with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,nine_period,ih]
  have dec := Nat.div_add_mod k 16
  have split : 28*k=28*(k%16)+448*(k/16) := by omega
  rw [split,mult]
  constructor
  · intro same
    by_contra nz
    exact earlier_ground ⟨k%16,Nat.mod_lt _ (by decide)⟩ nz same
  · intro hz
    rw [hz,Nat.mul_zero]

private theorem low_bits (q w t j : Nat) (hj : j<2) :
    (strip q w t).testBit j=(feed t).testBit j := by
  rw [strip_bit q w t j (by omega)]
  rcases (show j=0 ∨ j=1 by omega) with h | h <;> subst j <;> cases t <;> rfl

private theorem feed_primitive : ∀ r : Fin 28, r.val≠0 →
    ∃ s : Fin 28, ∃ j : Fin 2, (feed (s.val+r.val)).testBit j.val≠(feed s.val).testBit j.val := by
  decide +kernel

/-- This is an exact clock without a phase-alignment assumption. The two
physical feed bits force every global period to be divisible by 28. -/
theorem exact_nine (p : Nat) :
    (∀ q t, strip q 9 (t+p)=strip q 9 t) ↔ p%448=0 := by
  constructor
  · intro every
    have aligned : p%28=0 := by
      by_contra wrong
      obtain ⟨s,j,bad⟩ := feed_primitive ⟨p%28,Nat.mod_lt _ (by decide)⟩ wrong
      have eq := congrArg (fun x : Nat => x.testBit j.val) (every 0 s.val)
      change (strip 0 9 (s.val+p)).testBit j.val=(strip 0 9 s.val).testBit j.val at eq
      rw [low_bits _ _ _ _ j.isLt,low_bits _ _ _ _ j.isLt] at eq
      have same : feed (s.val+p)=feed (s.val+p%28) := by
        unfold feed
        rw [show (s.val+p)%28=(s.val+p%28)%28 by omega]
      rw [same] at eq
      exact bad eq
    let k := p/28
    have repr : p=28*k := by have div := Nat.div_add_mod p 28; dsimp [k]; omega
    have zero := every 0 0
    have returned : strip 0 9 (28*k)=strip 0 9 0 := by simpa only [Nat.zero_add,←repr] using zero
    have closed := (sharp_nine k).mp returned
    have mul := Nat.div_add_mod k 16
    omega
  · intro period q t
    have multiple (m : Nat) : strip q 9 (t+448*m)=strip q 9 t := by
      induction m with
      | zero => rw [Nat.mul_zero,Nat.add_zero]
      | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,nine_period,ih]
    have div := Nat.div_add_mod p 448
    have repr : p=448*(p/448) := by omega
    simpa only [←repr] using multiple (p/448)

private def X (q j t : Nat) := lanes q t j

private theorem anchor (q : Nat) : Common 7 (X q) 11 6 := by
  intro j inside t
  change lanes q (t+448) j=lanes q t j
  rw [←strip_bit q 9 _ j inside,←strip_bit q 9 t j inside,nine_period]

/-- Galindo's actual feed has 28 ticks. Nine additional columns universally
close after 448 ticks. From this exact anchor the degree argument controls
each wider moving strip, for every suffix and every starting time. -/
theorem lanes_clock (q s n : Nat) (lo : 6≤n) (hi : n≤capacity 6 s) :
    Common 7 (fun j t => lanes q t j) (2*n-1-s) n := by
  have dynamics : W51.DrivenBlock.Evolves (X q) := by intro j t; rfl
  have driven := W51.DrivenBlock.adaptive 7 (X q) dynamics 6 11 (by decide) (anchor q) s n lo hi
  have span : 11+2*(n-6)-s=2*n-1-s := by omega
  simpa only [span,X] using driven

private theorem high (q w t j : Nat) (hj : w+2≤j) : (strip q w t).testBit j=false := by
  have mz : (mask w).testBit j=false := by
    simp only [mask,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : 2≤j),Bool.true_and,decide_eq_false (by omega : ¬j-2<w)]
  have low : ∀ p : Fin 28, feedTable[p.val]!<4 := by decide +kernel
  have fz (u : Nat) : (feed u).testBit j=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (low ⟨u%28,by omega⟩)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)))
  cases t <;> simp only [strip,advance,Nat.testBit_or,Nat.testBit_and,mz,fz,
    Bool.and_false,Bool.false_or]

theorem strip_clock (q s n w t : Nat) (lo : 6≤n) (hi : n≤capacity 6 s)
    (fit : w+2≤2*n-1-s) : strip q w (t+7*2^n)=strip q w t := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<w+2
  · rw [strip_bit q w _ j inside,strip_bit q w t j inside]
    exact lanes_clock q s n lo hi j (by omega) t
  · rw [high q w _ j (by omega),high q w t j (by omega)]

/-- Spike count changes by 2^n. Both local wall observations are preserved
for every suffix; physical time changes by 7·2^n. -/
theorem tests_repeat (m q s n w : Nat) (onset : 3≤m) (lo : 6≤n)
    (hi : n≤capacity 6 s) (fit : w+2≤2*n-1-s) :
    (localPin (m+2^n) (window (m+2^n) q w)=localPin m (window m q w)) ∧
    (localG (m+2^n) (window (m+2^n) q w)=localG m (window m q w)) := by
  have split : 2^n=8*2^(n-3) := by
    calc
      2^n=2^(3+(n-3)) := congrArg (fun j : Nat => 2^j) (by omega)
      _=8*2^(n-3) := Nat.pow_add 2 3 (n-3)
  apply local_period m q w (2^n) onset
  · rw [split]; omega
  · rw [split]; omega
  · simpa only [Nat.zero_add] using strip_clock q s n w 0 lo hi fit

#print axioms nine_ground
#print axioms nine_period
#print axioms sharp_nine
#print axioms exact_nine
#print axioms lanes_clock
#print axioms strip_clock
#print axioms tests_repeat
end W51.SevenPhaseClock
