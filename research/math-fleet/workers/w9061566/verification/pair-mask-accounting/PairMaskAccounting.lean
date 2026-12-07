import PairMaskRows
import H4FinalNative

/-! Match the finite pair-mask inequalities to the registered representation functions. -/

open Finset AdditiveCombinatorics

namespace Erdos28.PairMask

theorem sumRep_rows (T : Finset ℕ) (N s : ℕ) (contained : ∀ a ∈ T, a ≤ N)
    (lower upper : Pair → Bool) :
    (∑ p ∈ sumSites N s, sumWeight p * lowerTerm T lower p) ≤ (sumRep (T : Set ℕ) s : ℤ) ∧
    (sumRep (T : Set ℕ) s : ℤ) ≤ ∑ p ∈ sumSites N s, sumWeight p * upperTerm T upper p := by
  rw [FinsetCollision.sumRep_pair_card]
  exact sum_rows T N s contained lower upper

theorem differenceRep_rows (T : Finset ℕ) (N h : ℕ) (contained : ∀ a ∈ T, a ≤ N)
    (lower upper : Pair → Bool) :
    (∑ p ∈ diffSites N h, lowerTerm T lower p) ≤ (FinsetCollision.differenceRep T (h : ℤ) : ℤ) ∧
    (FinsetCollision.differenceRep T (h : ℤ) : ℤ) ≤ ∑ p ∈ diffSites N h, upperTerm T upper p := by
  classical
  have eqn : (diffFiber T h).card = FinsetCollision.differenceRep T (h : ℤ) := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a,b⟩
    change (a,b) ∈ diffFiber T h ↔
      (b,a) ∈ (T ×ˢ T).filter (fun p : Pair => (p.1 : ℤ) - (p.2 : ℤ) = (h : ℤ))
    simp only [diffFiber, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha,hb⟩,hab⟩
      exact ⟨⟨hb,ha⟩, by omega⟩
    · rintro ⟨⟨hb,ha⟩,hab⟩
      exact ⟨⟨ha,hb⟩, by omega⟩
  rw [← eqn]
  exact difference_rows T N h contained lower upper

end Erdos28.PairMask

#print axioms Erdos28.PairMask.sumRep_rows
#print axioms Erdos28.PairMask.differenceRep_rows
