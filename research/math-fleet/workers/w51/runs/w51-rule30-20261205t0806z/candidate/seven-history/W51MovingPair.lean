import W51BlackPairDelay
import W51PairPotential

/-! A finite weighted transition certificate transfers to genuine Rule 30
pair resets. The sampled row has twenty-nine cells, which contains the
causal cone of the next eighteen-cell potential after at most nine ticks. -/

namespace W51.MovingPair
open W51.SevenHistory W51.BlackPairDelay W51.PairPotential

def sample (s : Nat → Int → Bool) (A : Nat) (c : Int) : Nat :=
  pack (fun j => s A (c+((j+1 : Nat) : Int))) 29 0

def reset (word : Nat) : Nat := east 511 word (delay word) >>> 2

def FiniteLaw : Prop :=
  ∀ word, word<2^29 → 3*delay word+potential (reset word)≤26+potential word

private theorem same_mod (a b width : Nat)
    (bits : ∀ j, j<width → a.testBit j=b.testBit j) : a%2^width=b%2^width := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases inside : j<width
  · simp only [decide_eq_true inside,Bool.true_and]
    exact bits j inside
  · simp only [decide_eq_false inside,Bool.false_and]

private theorem packed_prefix (f : Nat → Bool) (m n : Nat) (inside : m≤n) :
    pack f n 0%2^m=pack f m 0 := by
  have equal := same_mod (pack f n 0) (pack f m 0) m (fun j hj =>
    (packed_value f n 0 j (by omega)).trans (packed_value f m 0 j hj).symm)
  exact equal.trans (Nat.mod_eq_of_lt (packed_bound f m 0))

private theorem delay_prefix (f : Nat → Bool) (n : Nat) (inside : 7≤n) :
    delay (pack f n 0)=delay (pack f 7 0) := by
  rw [delay_mod (pack f n 0)]
  exact congrArg delay (packed_prefix f 7 n inside)

private theorem sample_delay (s : Nat → Int → Bool) (A : Nat) (c : Int) :
    delay (sample s A c)=delay (initialWord s A c) := by
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  exact (delay_prefix f 29 (by decide)).trans (delay_prefix f 11 (by decide)).symm

private theorem driver_prefix (left right initial time : Nat)
    (same : ∀ h, h<time → left.testBit h=right.testBit h) :
    east left initial time=east right initial time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change ((2*east left initial time+(left.testBit time).toNat) ^^^
      (east left initial time ||| (east left initial time >>> 1)))=
      ((2*east right initial time+(right.testBit time).toNat) ^^^
      (east right initial time ||| (east right initial time >>> 1)))
    rw [ih (fun h hh => same h (by omega)),same time (by omega)]

private theorem black_word : ∀ h : Fin 9, (511 : Nat).testBit h.val=true := by decide +kernel

theorem first_pair (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    s (A+delay (sample s A c)) (c+1)=false ∧
      s (A+delay (sample s A c)) (c+2)=true := by
  apply (physical_classification s update A c black _ (delay_le _)).mpr
  rw [←sample_delay s A c] <;> exact Nat.le_refl _

/-- The eastward readout after a pair forms needs eleven more initial
cells than the number of retained output bits. -/
def snapshot (retained : Nat) (s : Nat → Int → Bool) (A : Nat) (c : Int) : Nat :=
  pack (fun j => s A (c+((j+1 : Nat) : Int))) (retained+11) 0

theorem snapshot_delay (w : Nat) (s : Nat → Int → Bool) (A : Nat) (c : Int) :
    delay (snapshot w s A c)=delay (sample s A c) := by
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  exact (delay_prefix f (w+11) (by omega)).trans (delay_prefix f 29 (by decide)).symm

theorem next_prefix (w : Nat) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (black : ∀ h, h<9 → s (A+h) c=true) :
    snapshot w s (A+delay (sample s A c)) (c+2)%2^w=
      reset (snapshot w s A c)%2^w := by
  let word := snapshot w s A c
  let ticks := delay (sample s A c)
  let clock := pack (fun h => s (A+h) c) (w+10) 0
  let following := snapshot w s (A+ticks) (c+2)
  have tick_bound : ticks≤9 := delay_le _
  have wall (h : Nat) (hh : h<w+10) : clock.testBit h=s (A+h) c := by
    simpa only [Nat.zero_add] using packed_value (fun h => s (A+h) c) (w+10) 0 h hh
  have seed (j : Nat) (hj : j≤w+10) :
      word.testBit j=s A (c+((j+1 : Nat) : Int)) := by
    simpa only [word,snapshot,Nat.zero_add] using
      packed_value (fun j => s A (c+((j+1 : Nat) : Int))) (w+11) 0 j (by omega)
  have same : east clock word ticks=east 511 word ticks :=
    driver_prefix clock 511 word ticks (fun h hh =>
      (wall h (by omega)).trans ((black h (by omega)).trans (black_word ⟨h,by omega⟩).symm))
  apply same_mod
  intro j hj
  have oldReading := transfer s update A c (w+10) clock word wall seed ticks (j+2) (by omega)
  have newReading : following.testBit j=s (A+ticks) ((c+2)+((j+1 : Nat) : Int)) := by
    simpa only [following,snapshot,Nat.zero_add] using
      packed_value (fun j => s (A+ticks) ((c+2)+((j+1 : Nat) : Int))) (w+11) 0 j (by omega)
  have delay_eq : delay word=ticks := snapshot_delay w s A c
  change following.testBit j=(east 511 word (delay word) >>> 2).testBit j
  rw [delay_eq,Nat.testBit_shiftRight,show 2+j=j+2 by omega,←same,oldReading,newReading]
  congr 1 <;> omega

theorem next_potential (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    potential (sample s (A+delay (sample s A c)) (c+2))=potential (reset (sample s A c)) := by
  let following := sample s (A+delay (sample s A c)) (c+2)
  have eq : following%2^18=reset (sample s A c)%2^18 := next_prefix 18 s update A c black
  change potential following=potential (reset (sample s A c))
  exact (potential_mod following).trans ((congrArg potential eq).trans
    (potential_mod (reset (sample s A c))).symm)

theorem physical_weighted (certificate : FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    3*delay (sample s A c)+potential (sample s (A+delay (sample s A c)) (c+2))≤
      26+potential (sample s A c) := by
  rw [next_potential s update A c black]
  exact certificate (sample s A c)
    (packed_bound (fun j => s A (c+((j+1 : Nat) : Int))) 29 0)

#print axioms sample
#print axioms reset
#print axioms FiniteLaw
#print axioms first_pair
#print axioms snapshot
#print axioms snapshot_delay
#print axioms next_prefix
#print axioms next_potential
#print axioms physical_weighted
end W51.MovingPair
