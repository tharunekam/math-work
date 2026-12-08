import CappedAxisMaskProofs
import CappedAxisCoverage
import CappedAxisWitnessArchive

namespace Erdos132.CappedAxisWords

open Erdos132.CappedSparseRows (Shape Certificate verify)
open Erdos132.CappedAxisMasks (pair parallel)

def ParallelWord (c : Shape) (w : Nat) : Prop :=
  ∀ a b, a < length c → b < length c → same c w a = true →
    (same c w b = true ↔
      parallel c (pair c a).1 (pair c a).2 (pair c b).1 (pair c b).2)

theorem mirrors_of_parallelWord (c : Shape) (w : Nat) (valid : ParallelWord c w) :
    Mirrors c w := by
  intro a b ha hb repeated
  have eqv := valid a b ha hb repeated
  apply Bool.eq_iff_iff.mpr
  cases c with
  | hex => exact eqv.trans (CappedAxisMasks.hex_parallel ⟨a,ha⟩ ⟨b,hb⟩)
  | hept => exact eqv.trans (CappedAxisMasks.hept_parallel ⟨a,ha⟩ ⟨b,hb⟩)

/-- An active word compatible with every symbolic chord determinant has a
verified integral obstruction for a representative with exactly these digits
after one of the original chart actions. -/
theorem certified_parallel_word (c : Shape) (w : Nat) (bound : w < radix c ^ 7)
    (activeWord : active c w = true) (valid : ParallelWord c w) :
    ∃ index group, ∃ cert : Certificate,
      index < (representatives c).size ∧ group < (actions c).size ∧
      (∀ j, j < 7 → digit c w j = digit c (representative c index) (relabel c group j)) ∧
      cert.chart = c ∧ cert.observer = representative c index ∧ verify cert = true := by
  obtain ⟨i,g,hit⟩ := covers c w bound activeWord (mirrors_of_parallelWord c w valid)
  obtain ⟨hi,hg,labels⟩ := matches_spec c w i g hit
  obtain ⟨cert,shape,word,verified⟩ := representative_witness c i hi
  exact ⟨i,g,cert,hi,hg,labels,shape,word,verified⟩

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.mirrors_of_parallelWord
#print axioms Erdos132.CappedAxisWords.certified_parallel_word
