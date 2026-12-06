import PrefixCatalogue
import TruthSelections

namespace FourTermInterval.Population22Partition
open FourTermInterval.Extrema

def runMask (word step : Nat) : Nat :=
  ((word &&& (word >>> step)) &&& (word >>> (2*step))) &&& (word >>> (3*step))

def goodWord (word : Nat) : Bool :=
  decide (word < 2^45 ∧ count word.testBit 0 45 = 22) &&
    (List.range 15).all (fun offset => decide (runMask word (offset+1) = 0))

theorem goodWord_sound {word : Nat} (checked : goodWord word = true) :
    Free word.testBit 45 ∧ count word.testBit 0 45 = 22 ∧ mask word.testBit 0 45 = word := by
  change (decide (word < 2^45 ∧ count word.testBit 0 45 = 22) &&
    (List.range 15).all (fun offset => decide (runMask word (offset+1) = 0))) = true at checked
  obtain ⟨card, clear⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨range, size⟩ := of_decide_eq_true card
  refine ⟨?_, size, ?_⟩
  · intro a d positive within p0 p1 p2 p3
    have packed := of_decide_eq_true (List.all_eq_true.mp clear (d-1) (List.mem_range.mpr (by omega)))
    rw [show d-1+1 = d by omega] at packed
    have impossible := congrArg (fun n : Nat => n.testBit a) packed
    change (runMask word d).testBit a = (0 : Nat).testBit a at impossible
    simp only [runMask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at impossible
    have bad : true = false := by
      simpa only [show d+a = a+d by omega, show 2*d+a = a+2*d by omega,
        show 3*d+a = a+3*d by omega, p0, p1, p2, p3, Bool.true_and] using impossible
    exact Bool.noConfusion bad
  · apply Nat.eq_of_testBit_eq
    intro point
    by_cases inside : point < 45
    · simpa only [Nat.zero_add] using mask_testBit word.testBit 0 45 point inside
    · have power : 2^45 ≤ 2^point := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have left := Erdos142Interval90.TruthColumns.mask_bounded word.testBit 0 45
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le left power)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le range power)).symm

/-- All free selections with the given ten-bit initial value lie in these words. -/
def Cover (lower upper : Nat) (words : List Nat) : Prop :=
  ∀ selection : Nat → Bool, Free selection 45 → count selection 0 45 = 22 →
    lower ≤ mask selection 0 10 → mask selection 0 10 < upper →
    mask selection 0 45 ∈ words

theorem singleton {key : Nat} {words : List Nat}
    (proof : ∀ selection : Nat → Bool, Free selection 45 → mask selection 0 10 = key →
      count selection 0 45 = 22 → mask selection 0 45 ∈ words) : Cover key (key+1) words := by
  intro selection free size lo hi
  exact proof selection free (by omega) size

theorem obstructed (key start step : Nat) (positive : 0 < step)
    (inside : start+3*step < 10)
    (bits : key.testBit start = true ∧ key.testBit (start+step) = true ∧
      key.testBit (start+2*step) = true ∧ key.testBit (start+3*step) = true) :
    Cover key (key+1) [] := by
  apply singleton
  intro selection free initial _
  have site (i : Nat) (within : i < 10) (bit : key.testBit i = true) : selection i = true := by
    have actual := mask_testBit selection 0 10 i within
    rw [initial, Nat.zero_add] at actual
    exact actual.symm.trans bit
  exact False.elim (free start step positive (by omega) (site _ (by omega) bits.1)
    (site _ (by omega) bits.2.1) (site _ (by omega) bits.2.2.1) (site _ inside bits.2.2.2))

theorem combine {lower middle upper : Nat} {left right : List Nat}
    (first : Cover lower middle left) (second : Cover middle upper right) :
    Cover lower upper (left ++ right) := by
  intro selection free size lo hi
  by_cases before : mask selection 0 10 < middle
  · exact List.mem_append.mpr (Or.inl (first selection free size lo before))
  · exact List.mem_append.mpr (Or.inr (second selection free size (by omega) hi))

structure Slice (lower upper size : Nat) where
  words : List Nat
  cover : Cover lower upper words
  valid : words.all goodWord = true
  length_eq : words.length = size

def Slice.append {lower middle upper leftSize rightSize : Nat}
    (left : Slice lower middle leftSize) (right : Slice middle upper rightSize) :
    Slice lower upper (leftSize+rightSize) where
  words := left.words ++ right.words
  cover := combine left.cover right.cover
  valid := by
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨left.valid, right.valid⟩
  length_eq := by rw [List.length_append, left.length_eq, right.length_eq]

theorem complete {words : List Nat} (proof : Cover 0 1024 words)
    (selection : Nat → Bool) (free : Free selection 45) (size : count selection 0 45 = 22) :
    mask selection 0 45 ∈ words :=
  proof selection free size (Nat.zero_le _)
    (Erdos142Interval90.TruthColumns.mask_bounded selection 0 10)

end FourTermInterval.Population22Partition
