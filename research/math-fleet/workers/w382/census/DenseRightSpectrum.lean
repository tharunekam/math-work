import DensePopulation

namespace Erdos142Interval90.DenseRightSpectrum

open FourTermInterval FourTermInterval.Extrema
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90

/-- Enumerate exact right populations while retaining the original left
selection. The catalogue entries use local right indices zero through 44. -/
def rightCensus (score : Nat → Nat → Nat → Nat)
    (rules : Nat → List (ForwardCapped.Rule 90)) (left k : Nat) (answers : List Nat) :=
  classify score (fun code => answers.contains (code / 2^45)) rules 45 45 left
    (PrefixCatalogue.bans rules left 45) 0 k

theorem right_census_sound {s : Nat → Bool} (free : Free s 90) (left k : Nat)
    (origin : mask s 0 45 = left) (number : count s 45 45 = k)
    (answers : List Nat) {score : Nat → Nat → Nat → Nat} (valid : ValidScore 90 score)
    (rules : Nat → List (ForwardCapped.Rule 90)) (passed : rightCensus score rules left k answers = true) :
    mask s 45 45 ∈ answers := by
  have short : left < 2^45 := origin ▸ TruthColumns.mask_bounded s 0 45
  have fixed (i : Nat) (on : left.testBit i = true) : s i = true := by
    by_cases within : i < 45
    · have actual := mask_testBit s 0 45 i within
      rw [origin, Nat.zero_add] at actual
      exact actual.symm.trans on
    · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le short
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 45 ≤ i)))
      exact False.elim (Bool.noConfusion (on.symm.trans off))
  have accepted := AvailabilityCatalogue.complete rules free (valid s free) 45 45 left
    (PrefixCatalogue.bans rules left 45) 0 k (by decide) fixed
    (PrefixCatalogue.bans_sound rules free fixed 45) number.symm passed
  change answers.contains ((0 + 2^45 * mask s 45 45) / 2^45) = true at accepted
  have quotient (value : Nat) : (0 + 2^45 * value) / 2^45 = value := by
    rw [Nat.zero_add, Nat.mul_comm]
    exact Nat.mul_div_cancel value (by decide)
  rw [quotient] at accepted
  exact List.contains_iff_mem.mp accepted

theorem at_most {s : Nat → Bool} (free : Free s 90) (left b : Nat)
    (origin : mask s 0 45 = left) {score : Nat → Nat → Nat → Nat} (valid : ValidScore 90 score)
    (rules : Nat → List (ForwardCapped.Rule 90)) (passed : rightCensus score rules left (b+1) [] = true) :
    count s 45 45 ≤ b := by
  apply Nat.le_of_not_lt
  intro high
  obtain ⟨t, size, sub⟩ := thin s 45 45 (b+1) (by omega)
  let u := fun i => if i < 45 then s i else t i
  have retained {i : Nat} (chosen : u i = true) : s i = true := by
    by_cases early : i < 45
    · simpa only [u,if_pos early] using chosen
    · exact sub i (by simpa only [u,if_neg early] using chosen)
  have safe : Free u 90 := by
    intro a d positive room a0 a1 a2 a3
    exact free a d positive room (retained a0) (retained a1) (retained a2) (retained a3)
  have rightSize : count u 45 45 = b+1 := by
    rw [←size]
    apply FourTermInterval.GroupedMask.count_agree
    intro i lo _
    simp only [u, if_neg (by omega : ¬ i < 45)]
  have sameMask (i n : Nat) (h : i+n ≤ 45) : mask u i n = mask s i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [mask,u,if_pos (by omega : i < 45),ih (i+1) (by omega)]
  have empty := right_census_sound safe left (b+1) ((sameMask 0 45 (by decide)).trans origin)
    rightSize [] valid rules passed
  exact List.not_mem_nil empty

structure Entry where
  left : Nat
  maximum : Nat
  witness : Nat
  contacts : List Nat

def whole (left right : Nat) := left + 2^45*right

def realized (left right k : Nat) : Bool :=
  let board := whole left right
  PackedFree.check 90 board && decide (mask board.testBit 0 45 = left ∧
    mask board.testBit 45 45 = right ∧ count board.testBit 45 45 = k)

theorem realization {left right k : Nat} (ok : realized left right k = true) :
    ∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = left ∧ mask s 45 45 = right ∧ count s 45 45 = k := by
  have both := Bool.and_eq_true_iff.mp ok
  exact ⟨(whole left right).testBit, PackedFree.sound _ _ both.1, of_decide_eq_true both.2⟩

def Entry.check (score : Nat → Nat → Nat → Nat) (rules : Nat → List (ForwardCapped.Rule 90))
    (r : Entry) : Bool :=
  rightCensus score rules r.left (r.maximum+1) [] &&
  realized r.left r.witness r.maximum &&
  (if r.maximum < 17 then r.contacts.isEmpty else rightCensus score rules r.left 17 r.contacts) &&
  r.contacts.all (fun w => realized r.left w 17)

def Exact (r : Entry) : Prop :=
  (∀ s : Nat → Bool, Free s 90 → mask s 0 45 = r.left → count s 45 45 ≤ r.maximum) ∧
  (∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = r.left ∧
    mask s 45 45 = r.witness ∧ count s 45 45 = r.maximum) ∧
  (∀ w : Nat, w ∈ r.contacts ↔ ∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = r.left ∧
    mask s 45 45 = w ∧ count s 45 45 = 17)

theorem entry_sound {r : Entry} {score : Nat → Nat → Nat → Nat} (valid : ValidScore 90 score)
    (rules : Nat → List (ForwardCapped.Rule 90)) (good : r.check score rules = true) : Exact r := by
  simp only [Entry.check,Bool.and_eq_true] at good
  have bound (s : Nat → Bool) (free : Free s 90) (fixed : mask s 0 45 = r.left) :=
    at_most free r.left r.maximum fixed valid rules good.1.1.1
  refine ⟨bound,realization good.1.1.2,?_⟩
  intro w
  constructor
  · intro mem
    exact realization (List.all_eq_true.mp good.2 w mem)
  · rintro ⟨s,free,fixed,word,size⟩
    by_cases small : r.maximum < 17
    · have upper := bound s free fixed
      omega
    · have census : rightCensus score rules r.left 17 r.contacts = true := by
        simpa only [if_neg small] using good.1.2
      rw [←word]
      exact right_census_sound free r.left 17 fixed size r.contacts valid rules census

def Accurate (rows : List Entry) : Prop := ∀ r ∈ rows, Exact r

theorem checked {rows : List Entry} {score : Nat → Nat → Nat → Nat} (valid : ValidScore 90 score)
    (rules : Nat → List (ForwardCapped.Rule 90)) (good : rows.all (Entry.check score rules) = true) :
    Accurate rows := fun _ mem => entry_sound valid rules (List.all_eq_true.mp good _ mem)

theorem combine {xs ys : List Entry} (a : Accurate xs) (b : Accurate ys) : Accurate (xs++ys) := by
  intro r mem
  rcases List.mem_append.mp mem with inl | inr
  · exact a r inl
  · exact b r inr

end Erdos142Interval90.DenseRightSpectrum
