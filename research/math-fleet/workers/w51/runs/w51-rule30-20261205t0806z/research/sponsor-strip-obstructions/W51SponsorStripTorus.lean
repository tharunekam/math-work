import Ruliology.CellularAutomata.Rule30LongRunTails

/-! A pair of temporally periodic right-half-line solutions with the same
wall and different values beside a white wall phase obstructs every
instance of the sponsor's cyclic strip certificate, at all positive
widths and after arbitrarily many repeated periods. -/
namespace W51.SponsorStripTorus

open Ruliology.CellularAutomata
open Rule30Jen Rule30StripCertificates Rule30LongRunTails

/-- Temporal periodicity and the Rule 30 update on the right of column zero.
The leftmost column is an externally specified periodic wall. -/
structure Background (w : List Bool) where
  bit : Nat → Nat → Bool
  step : ∀ t i, bit (t+1) (i+1) =
    rule (bit t i) (bit t (i+1)) (bit t (i+2))
  period : ∀ t i, bit (t+w.length) i = bit t i
  wall : ∀ t, t < w.length → bit t 0 = w.getD t false

/-- The sponsor's encRow construction applied to an arbitrary right half-line. -/
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => pack f k ||| ((f k).toNat <<< k)

theorem pack_bit (f : Nat → Bool) :
    ∀ K i, (pack f K).testBit i = (decide (i<K) && f i)
  | 0, i => by simp [pack]
  | k+1, i => by
    rw [pack, Nat.testBit_or, pack_bit f k i, Nat.testBit_shiftLeft, testBit_toNat]
    by_cases hi : i<k
    · simp [hi, show i<k+1 by omega, show ¬k≤i by omega]
    · by_cases eq : i=k
      · subst i
        simp
      · simp [hi, show ¬i<k+1 by omega, show i-k ≠ 0 by omega]

theorem pack_lt (f : Nat → Bool) (K : Nat) : pack f K < 2^K := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [pack_bit]
  simp [show ¬i<K by omega]

private def state {w : List Bool} (g : Background w) (K t : Nat) :=
  pack (fun i => g.bit t (i+1)) K

private theorem state_lt {w : List Bool} (g : Background w) (K t : Nat) :
    state g K t < 2^K := pack_lt _ _

private theorem state_bit {w : List Bool} (g : Background w) (K t i : Nat) (h : i<K) :
    (state g K t).testBit i = g.bit t (i+1) := by
  rw [state,pack_bit,decide_eq_true h,Bool.true_and]

private theorem state_step {w : List Bool} (g : Background w) (K t : Nat) :
    state g K (t+1) = stripStep K (g.bit t 0) (g.bit t (K+1)) (state g K t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<K
  · rw [state_bit g K (t+1) i hi, g.step t i,
      testBit_stripStep K _ _ _ (state_lt g K t) i hi, state_bit g K t i hi]
    have left : (if i=0 then g.bit t 0 else (state g K t).testBit (i-1)) = g.bit t i := by
      cases i with
      | zero => rfl
      | succ i => exact state_bit g K t i (by omega)
    have right : (if i+1=K then g.bit t (K+1) else (state g K t).testBit (i+1)) = g.bit t (i+2) := by
      by_cases edge : i+1=K
      · rw [ite_eq_left edge, ←edge]
      · rw [ite_eq_right edge]
        exact state_bit g K t (i+1) (by omega)
    rw [left,right]
  · have bound : 2^K ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (state_lt g K (t+1)) bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt _ _ _ _) bound)]

private theorem state_round {w : List Bool} (g : Background w) (K : Nat) :
    state g K w.length = state g K 0 := by
  have eq : (fun i => g.bit w.length (i+1)) = (fun i => g.bit 0 (i+1)) := by
    funext i
    simpa only [Nat.zero_add] using g.period 0 (i+1)
  exact congrArg (fun f => pack f K) eq

private theorem reaches {w : List Bool} (g : Background w) (v : List Bool) (K t S : Nat)
    (present : S.testBit (state g K t) = true)
    (reads : ∀ i, i<v.length → g.bit (t+i) 0 = v.getD i false) :
    (applyWord K v S).testBit (state g K (t+v.length)) = true := by
  induction v generalizing t S with
  | nil => simpa only [applyWord,List.length_nil,Nat.add_zero] using present
  | cons a v ih =>
    have ha : g.bit t 0 = a := by simpa using reads 0 (by simp)
    have step : (image K a S).testBit (state g K (t+1)) = true := by
      rw [state_step,ha]
      exact mem_imageAux present (g.bit t (K+1)) (2^K) (state_lt g K t)
    have tail : ∀ i, i<v.length → g.bit (t+1+i) 0 = v.getD i false := by
      intro i hi
      have eq := reads (i+1) (by simpa using hi)
      simpa [show t+(i+1)=t+1+i by omega] using eq
    have result := ih (t+1) (image K a S) step tail
    simpa only [applyWord,List.length_cons,show t+(v.length+1)=t+1+v.length by omega] using result

private theorem reaches_cycle {w : List Bool} (g : Background w) (K m S : Nat)
    (present : S.testBit (state g K 0) = true) :
    (iterW K w m S).testBit (state g K 0) = true := by
  induction m generalizing S with
  | zero => exact present
  | succ m ih =>
    apply ih
    have reached := reaches g w K 0 S present (fun i hi => by simpa using g.wall i hi)
    simpa only [Nat.zero_add,state_round] using reached

private theorem take_read (w : List Bool) (i j : Nat) (inside : j<i) :
    (w.take i).getD j false = w.getD j false := by
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih i j (by omega)

private theorem present_phase {w : List Bool} (g : Background w) (K m i : Nat)
    (hi : i<w.length) :
    (applyWord K (w.take i) (iterW K w m (fullSet K))).testBit (state g K i) = true := by
  have full : (fullSet K).testBit (state g K 0) = true := by
    rw [fullSet,Nat.testBit_two_pow_sub_one,decide_eq_true (state_lt g K 0)]
  have size : (w.take i).length = i := by simp; omega
  have reads : ∀ j, j<(w.take i).length → g.bit (0+j) 0 = (w.take i).getD j false := by
    intro j hj
    rw [size] at hj
    rw [Nat.zero_add,g.wall j (by omega)]
    exact (take_read w i j hj).symm
  have reached := reaches g (w.take i) K 0 (iterW K w m (fullSet K)) (reaches_cycle g K m _ full) reads
  simpa only [size,Nat.zero_add] using reached

/-- The strip certificate has no valid width or warmup when two right
backgrounds disagree beside one white phase of their common wall. -/
theorem two_backgrounds_obstruct {w : List Bool} (g h : Background w)
    (i : Nat) (inside : i<w.length) (white : w.getD i false = false)
    (different : g.bit i 1 ≠ h.bit i 1) (K m : Nat) (positive : 0<K) :
    stripCert w K m = false := by
  cases test : stripCert w K m with
  | false => rfl
  | true =>
    unfold stripCert at test
    have gate := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2) i (List.mem_range.mpr inside)
    simp only [white,Bool.false_or,Bool.or_eq_true] at gate
    have agree : ∀ b, colConst K (applyWord K (w.take i) (iterW K w m (fullSet K))) b = true →
        g.bit i 1 = h.bit i 1 := by
      intro b same
      have lo := colConst_testBit same (state_lt g K i) (present_phase g K m i inside)
      have hi := colConst_testBit same (state_lt h K i) (present_phase h K m i inside)
      rw [state_bit g K i 0 positive] at lo
      rw [state_bit h K i 0 positive] at hi
      exact lo.trans hi.symm
    exact False.elim (different (gate.elim (agree false) (agree true)))


/-- Concatenation of a word with itself a specified number of times. -/
def repeatWord (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ repeatWord w n

private theorem get_before (v w : List Bool) (i : Nat) (hi : i<v.length) :
    (v++w).getD i false = v.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]

private theorem get_after (v w : List Bool) (i : Nat) (hi : v.length≤i) :
    (v++w).getD i false = w.getD (i-v.length) false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,show ¬i<v.length by omega]

private theorem repeated_period {w : List Bool} (g : Background w) (n t i : Nat) :
    g.bit (t+(repeatWord w n).length) i = g.bit t i := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [repeatWord,List.length_append,←Nat.add_assoc,ih,g.period]

private theorem repeated_wall {w : List Bool} (g : Background w) (n t : Nat)
    (ht : t<(repeatWord w n).length) : g.bit t 0 = (repeatWord w n).getD t false := by
  induction n generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero t ht)
  | succ n ih =>
    rw [repeatWord,List.length_append] at ht
    rw [repeatWord]
    by_cases first : t<w.length
    · rw [get_before w _ t first]
      exact g.wall t first
    · have before : w.length≤t := by omega
      rw [get_after w _ t before]
      have wrap := g.period (t-w.length) 0
      rw [show t-w.length+w.length=t by omega] at wrap
      exact wrap.trans (ih (t-w.length) (by omega))

private def repeat_background {w : List Bool} (g : Background w) (n : Nat) :
    Background (repeatWord w n) where
  bit := g.bit
  step := g.step
  period := repeated_period g n
  wall := repeated_wall g n

/-- Testing a positive multiple of the apparent period cannot remove
the obstruction supplied by two incompatible periodic backgrounds. -/
theorem two_backgrounds_all_powers {w : List Bool} (g h : Background w)
    (i : Nat) (inside : i<w.length) (white : w.getD i false=false)
    (different : g.bit i 1 ≠ h.bit i 1) (n K m : Nat) (positive : 0<K) :
    stripCert (repeatWord w (n+1)) K m = false := by
  apply two_backgrounds_obstruct (repeat_background g (n+1)) (repeat_background h (n+1))
    i (by simp only [repeatWord,List.length_append]; omega) ?_ different K m positive
  rw [repeatWord,get_before w _ i inside,white]

#print axioms two_backgrounds_obstruct
#print axioms two_backgrounds_all_powers
end W51.SponsorStripTorus
