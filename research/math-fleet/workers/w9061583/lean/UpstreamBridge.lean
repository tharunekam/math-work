import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import RepresentationCount

namespace Erdos28.Rectangle

/-- The first-summand count is the upstream ordered convolution count. -/
theorem repCount_eq_sumRep (A : Set ℕ) (s : ℕ) :
    repCount A s = AdditiveCombinatorics.sumRep A s := by
  classical
  have nd : (leftSummands A s).Nodup :=
    (List.nodup_range (n := s + 1)).filter _
  rw [repCount, ← List.toFinset_card_of_nodup nd,
    AdditiveCombinatorics.sumRep_def, Finset.Nat.antidiagonal_eq_map,
    Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  ext x
  simp [mem_leftSummands, Nat.lt_succ_iff, Function.comp_def]

/-- The rectangle cap can be stated directly in the canonical problem's `sumRep`. -/
theorem bounded_iff_sumRep (A : Set ℕ) (M : ℕ) :
    Bounded A M ↔ ∀ s, AdditiveCombinatorics.sumRep A s ≤ M := by
  simpa only [repCount_eq_sumRep] using bounded_iff_repCount A M

#print axioms repCount_eq_sumRep
#print axioms bounded_iff_sumRep

end Erdos28.Rectangle
