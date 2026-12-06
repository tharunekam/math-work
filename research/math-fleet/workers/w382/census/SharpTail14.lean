import DensePopulation
import PositiveRight
import TwoBlockCensus
import PackedFree

namespace Erdos142Interval90.SharpTail14
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue

/-- The largest possible population of the right half for a fixed 23-site tail. -/
def Ceiling (tail limit : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  mask s 22 23 = tail → count s 45 45 ≤ limit

def Attained (tail population : Nat) : Prop := ∃ s : Nat → Bool,
  Free s 90 ∧ mask s 22 23 = tail ∧ count s 45 45 = population

theorem ceiling_of_check {tail limit : Nat} (bounded : (tail <<< 22) < 2^45) (small : limit ≤ 40)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rows : Nat → List (ForwardCapped.Rule 90))
    (checked : SuffixSearch.rightCheck weight rows (40-limit) (tail <<< 22) = true) :
    Ceiling tail limit := by
  intro s legal actual
  have included (i : Nat) (hi : i < 45) (bit : (tail <<< 22).testBit i = true) : s i = true := by
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
    have source := mask_testBit s 22 23 (i-22) (by omega)
    rw [actual, show 22+(i-22) = i by omega] at source
    exact source.symm.trans bit.2
  have result := SuffixSearch.suffix_of_contained legal bounded included valid rows checked
  omega

end Erdos142Interval90.SharpTail14
