import PrefixCatalogue
import TruthSelections

namespace FourTermInterval.RangedCatalogue
open FourTermInterval.Extrema

def Cover (width depth population lower upper : Nat) (words : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s width → count s 0 width = population →
    lower ≤ mask s 0 depth → mask s 0 depth < upper → mask s 0 width ∈ words

theorem single {width depth population key : Nat} {words : List Nat}
    (h : ∀ s : Nat → Bool, Free s width → mask s 0 depth = key →
      count s 0 width = population → mask s 0 width ∈ words) :
    Cover width depth population key (key+1) words := by
  intro s free size lower upper
  exact h s free (by omega) size

theorem obstructed {width depth population key a d : Nat} (valid : depth ≤ width)
    (positive : 0 < d) (fits : a+3*d < depth)
    (bits : key.testBit a = true ∧ key.testBit (a+d) = true ∧
      key.testBit (a+2*d) = true ∧ key.testBit (a+3*d) = true) :
    Cover width depth population key (key+1) [] := by
  apply single
  intro s free origin _
  have selected (i : Nat) (within : i < depth) (bit : key.testBit i = true) : s i = true := by
    have actual := mask_testBit s 0 depth i within
    rw [origin,Nat.zero_add] at actual
    exact actual.symm.trans bit
  exact False.elim (free a d positive (by omega) (selected _ (by omega) bits.1)
    (selected _ (by omega) bits.2.1) (selected _ (by omega) bits.2.2.1)
    (selected _ fits bits.2.2.2))

theorem append {width depth population lower middle upper : Nat} {xs ys : List Nat}
    (l : Cover width depth population lower middle xs) (r : Cover width depth population middle upper ys) :
    Cover width depth population lower upper (xs++ys) := by
  intro s free size lo hi
  by_cases left : mask s 0 depth < middle
  · exact List.mem_append.mpr (Or.inl (l s free size lo left))
  · exact List.mem_append.mpr (Or.inr (r s free size (by omega) hi))

theorem complete {width depth population : Nat} {words : List Nat}
    (all : Cover width depth population 0 (2^depth) words) (s : Nat → Bool)
    (free : Free s width) (size : count s 0 width = population) : mask s 0 width ∈ words :=
  all s free size (Nat.zero_le _) (Erdos142Interval90.TruthColumns.mask_bounded s 0 depth)

end FourTermInterval.RangedCatalogue
